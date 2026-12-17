"""Shared P43 Kaggle runner. prepare.py bundles the P27 metric functions below."""
import base64
from collections import Counter, defaultdict
import gzip
import json
import os
from pathlib import Path
import random
import re
import statistics
import time

import numpy as np

MODEL = "Qwen/Qwen3-Embedding-0.6B"
INSTRUCTION = "Given a description of a mathematical or physics statement, retrieve the Lean 4 definitions needed to state it."
MAX_LENGTH = 256
START = time.monotonic()


def log(message):
    print(f"[{time.monotonic() - START:.1f}s] {message}", flush=True)


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def closure(query, ranking, edges, k):
    # P27 closure.py: one hop from physical seeds, already filtered in prepare.py.
    name = query["name"]
    seeds = set(ranking[:k])
    extra = {dst for seed in seeds for dst in edges.get(seed, ())} - seeds - {name}
    size = k + len(extra)
    same_size = set([n for n in ranking if n != name][:size])
    return size, seeds, seeds | extra, same_size


def closure_summary(rows):
    by_module = defaultdict(list)
    for module, size, seed, graph, same, all_graph, all_same in rows:
        by_module[module].append(graph - same)
    modules = sorted(by_module)
    # Same resampling and order statistics as P27 closure.py.
    totals = {m: sum(by_module[m]) for m in modules}
    sizes = {m: len(by_module[m]) for m in modules}
    rng = random.Random(0)
    boot = []
    for _ in range(2000):
        sample = rng.choices(modules, k=len(modules))
        boot.append(sum(totals[m] for m in sample) / sum(sizes[m] for m in sample))
    boot.sort()

    def pct(values):
        return round(100 * statistics.mean(values), 1)

    cols = list(zip(*rows))
    return dict(tasks=len(rows), modules=len(modules), median_size=statistics.median(cols[1]),
                recall_k=pct(cols[2]), plus_graph=pct(cols[3]), recall_same_size=pct(cols[4]),
                diff_ci95=[round(100 * boot[i], 1) for i in (50, 1949)],
                all_found_graph=pct(cols[5]), all_found_same_size=pct(cols[6]))


def assess(queries, rankings, edges, cohort_counts, metrics, counts_class, cuts):
    groups, graph = defaultdict(list), defaultdict(list)
    details = []
    for query, ranking in zip(queries, rankings, strict=True):
        cohort, module = query["cohort"], query["module"]
        row = {"cohort": cohort, "name": query["name"], "module": module}
        for target, names in query["gold"].items():
            gold = set(names)
            key = f"{cohort}/definitions/masked/{target}"
            groups[key].append((module, gold, ranking))
            row[target] = dict(gold=len(gold), hits=[len(gold.intersection(ranking[:k])) for k in cuts])
        gold = set(query["gold"]["physical"])
        row["lean"] = {}
        if gold:
            for k in cuts[:-1]:
                size, *sets = closure(query, ranking, edges, k)
                hits = [len(gold & candidates) for candidates in sets]
                graph[cohort, k].append((module, size, *(n / len(gold) for n in hits),
                                         hits[1] == len(gold), hits[2] == len(gold)))
                row["lean"][k] = [size, *hits]
        details.append(row)

    summary = {}
    for key, records in groups.items():
        cohort = key.split("/")[0]
        summary[key] = metrics(records, counts_class(cohort_counts[cohort]["discarded"]))
    return summary, {f"{c}/{k}": closure_summary(rows) for (c, k), rows in graph.items()}, details


def rank(doc_vectors, query_vectors, documents, queries, limit):
    names = [doc[0] for doc in documents]  # alphabetically sorted by prepare.py
    excluded = {name: i for i, name in enumerate(names)}
    rankings = []
    for start in range(0, len(queries), 64):
        scores = query_vectors[start:start + 64] @ doc_vectors.T
        for query, values in zip(queries[start:start + 64], scores, strict=True):
            own = excluded.get(query["name"])
            if own is not None:
                values[own] = -np.inf
            n = min(limit, len(names) - (own is not None))
            if not n:
                rankings.append([])
                continue
            cutoff = np.partition(values, -n)[-n]
            above = np.flatnonzero(values > cutoff)
            ties = np.flatnonzero(values == cutoff)[:n - len(above)]
            ids = np.concatenate((above, ties))
            rankings.append([names[i] for i in ids[np.lexsort((ids, -values[ids]))]])
        if start % 512 == 0 or len(rankings) == len(queries):
            log(f"ranked {len(rankings)}/{len(queries)}")
    return rankings


def load_encoder(lock, probe):
    import torch
    import transformers
    from transformers import AutoModel, AutoTokenizer
    if not torch.cuda.is_available():
        raise RuntimeError("Select a Kaggle GPU accelerator")
    if not lock and probe:
        from huggingface_hub import HfApi
        lock = HfApi().model_info(MODEL, token=False).sha
    if not re.fullmatch(r"[0-9a-f]{40}", lock or ""):
        raise ValueError("Expected an exact Hugging Face commit SHA from the probe")
    tokenizer = AutoTokenizer.from_pretrained(MODEL, revision=lock, padding_side="left", token=False)
    model = AutoModel.from_pretrained(MODEL, revision=lock, torch_dtype=torch.float16, token=False).cuda().eval()
    log(f"{MODEL}@{lock}, torch {torch.__version__}, transformers {transformers.__version__}, {torch.cuda.get_device_name(0)}")

    @torch.inference_mode()
    def encode(texts, label):
        vectors = np.empty((len(texts), model.config.hidden_size), dtype=np.float32)
        order = sorted(range(len(texts)), key=lambda i: len(texts[i]))
        batch = 64
        for start in range(0, len(order), batch):
            ids = order[start:start + batch]
            tokens = tokenizer([texts[i] for i in ids], padding=True, truncation=True,
                               max_length=MAX_LENGTH, return_tensors="pt").to("cuda")
            hidden = model(**tokens, use_cache=False).last_hidden_state[:, -1]
            vectors[ids] = torch.nn.functional.normalize(hidden.float(), dim=-1).cpu().numpy()
            if start % 2048 == 0 or start + len(ids) == len(order):
                log(f"embedded {label} {start + len(ids)}/{len(order)}")
        return vectors

    return encode, lock


def run(data, out, encode, revision, metrics, counts_class, cuts):
    docs, queries = data["documents"], data["queries"]
    log(json.dumps(data["counts"], ensure_ascii=False))
    out.mkdir(parents=True, exist_ok=True)
    (out / "revision.txt").write_text(revision + "\n", encoding="utf-8")
    np.save(out / "documents.npy", encode(["\n".join(doc) for doc in docs], "documents"))
    np.save(out / "queries.npy", encode([f"Instruct: {INSTRUCTION}\nQuery: {q['text']}" for q in queries], "queries"))
    write_json(out / "vectors.json", dict(model=MODEL, revision=revision, max_length=MAX_LENGTH,
                                         instruction=INSTRUCTION, corpus=data["corpus"], mode=data["mode"],
                                         documents=[d[0] for d in docs],
                                         queries=[[q["cohort"], q["name"]] for q in queries]))
    log("vectors saved; computing metrics")
    dense = rank(np.load(out / "documents.npy", mmap_mode="r"), np.load(out / "queries.npy", mmap_mode="r"),
                 docs, queries, cuts[-1])
    result = dict(mode=data["mode"], corpus=data["corpus"], counts=data["counts"],
                  model=MODEL, revision=revision, cuts=cuts)
    per_method = {}
    for label, rankings in (("bm25", [q["bm25"] for q in queries]), ("qwen", dense)):
        summary, lean, per_method[label] = assess(queries, rankings, data["edges"], data["counts"]["cohorts"],
                                                 metrics, counts_class, cuts)
        for key, value in summary.items():
            result.setdefault("retrieval", {}).setdefault(key, {})[label] = value
        for key, value in lean.items():
            result.setdefault("lean", {}).setdefault(key, {})[label] = value
    write_json(out / "results.json", result)
    with (out / "per_query.jsonl").open("w", encoding="utf-8") as stream:
        for bm25, qwen in zip(per_method["bm25"], per_method["qwen"], strict=True):
            shared = {key: bm25.pop(key) for key in ("cohort", "name", "module")}
            for key in shared:
                del qwen[key]
            stream.write(json.dumps(dict(**shared, bm25=bm25, qwen=qwen), ensure_ascii=False) + "\n")
    log("done")


def main(payload, metrics, counts_class, cuts):
    probe = payload is not None
    revision = os.environ.get("P43_REVISION", "").strip()
    if probe:
        data = json.loads(gzip.decompress(base64.b85decode(payload)))
    else:
        location = os.environ.get("P43_INPUT")
        sources = [Path(location)] if location else sorted(Path("/kaggle/input").rglob("p43-input.json.gz"))
        if len(sources) != 1:
            raise ValueError("Attach the P43 dataset or set P43_INPUT to p43-input.json.gz")
        with gzip.open(sources[0], "rt", encoding="utf-8") as stream:
            data = json.load(stream)
        revision_file = sources[0].with_name("revision.txt")
        if revision_file.is_file():
            locked = revision_file.read_text(encoding="utf-8").strip()
            if revision and revision != locked:
                raise ValueError("P43_REVISION disagrees with the dataset lock")
            revision = locked
    encode, revision = load_encoder(revision, probe)
    run(data, Path(os.environ.get("P43_OUT", "/kaggle/working")), encode, revision, metrics, counts_class, cuts)

CUTS = (10, 20, 50, 200)

class Counts(Counter):
    def result(self):
        return {"received": self.total(), "accepted": self["accepted"],
                "discarded": {k: v for k, v in self.items() if k != "accepted"}}


def metrics(records, counts):
    # Each nonempty gold set contributes one vector. Resample entire modules.
    groups = defaultdict(list)
    for module, gold, ranking in records:
        if not gold:
            counts["empty_gold"] += 1
            continue
        counts["accepted"] += 1
        hits = [len(set(ranking[:k]) & gold) for k in CUTS]
        groups[module].append([h / len(gold) for h in hits] + [h == len(gold) for h in hits])
    result = {**counts.result(), "modules": len(groups)}
    if groups:
        clusters = [groups[m] for m in sorted(groups)]
        totals = np.array([np.sum(group, axis=0) for group in clusters])
        sizes = np.array([len(group) for group in clusters])
        rng = np.random.default_rng(0)
        sample = rng.integers(len(clusters), size=(2000, len(clusters)))
        boot = totals[sample].sum(axis=1) / sizes[sample].sum(axis=1)[:, None]
        bands = np.percentile(boot, [2.5, 97.5], axis=0).T
        points = totals.sum(axis=0) / sizes.sum()
        for label, point, (lo, hi) in zip(
            [f"{metric}@{k}" for metric in ("recall", "all") for k in CUTS], points, bands
        ):
            result[label] = [float(point), float(lo), float(hi)]
    return result


PAYLOAD = (
    'ABzY8000000{`v3dvhFDb|?5%uDLtW1qM(}Qliu?Z|@icNf8!6QULT?f<`8)vVat;GK-m20MRrjT2x!pvj3QAd)qy0ThSA?Z12u&'
    '#E$Hhdu;Fgqxo|p*q=f81pWwnUiaqB%$u(QAho(XqMIsY-n{R7?m6do9#1b#;$d*<HFas4#QVXeWp!x~C)0TfkDgvi5B+P`U%|Jd'
    '{lOp@y)qi@UkzRg0{@k(!L^qM-+lF!SFc~Yw*T_})ob4!efNt0-S7IZ3|<WeFMa3bmtP(D!~M~9-+v{z{#~wkG6`o`+bh>zx;on5'
    '_g{JS%E*7|rR%}SA6@&-^}$QmULB0CU;WNt=wJVC@bVS>YU0lZhe5hG^}_^vHB08fGpcPK&A6LZkCR{!gh#;;{&?x-SFXJL9VqET'
    '*Qc}mvtgJH{A5TEpFYF-!e|&gDb{iQrB|<9&sTBn%9Y~xm!f#Km->_GSU$Rb<@z)3<6)dgCx^jNvG!|M@>O4NsQ4<^Iz2o|!$E1h'
    '-}&x$u6L{N+IL>Xxd<lH*~#889;CA*j1J(%D_5^vd-jYPgU9npz%%{e!KKx;we6F17EEwyc21_WV|ES$HG|(O9;v~hpBx0KnvUnG'
    'n!yV{iYNZ~L=F6C5RAwEEQ}*Hh@)YMztaA0v>UBQYT`#Hibv*;RT|7@&=sm74XonIPXaXz5*)J{#R*gmb&ryGLX92x^8@%diRV*j'
    'c!<w-qfwAd;M;JZl3<!ZebLP4wiWdJ1gZ?74Xz^z{pesEsN2Cw1YJ_Y&_780NxDqc!5EZ3PGhwXW8I(mVH6B^qj?HlRkVLrpuso^'
    'X3$og&|LU~8T2-VCo6-opQbn#nCJN*H~QIOn5t1Y4wlt1%%%S*py5Dg=VP3R+zh19)^t8oLx1MKrpC|-KUr3f=l(G9v1RJ%d_NrQ'
    'Mu+hvJ_w>9hQ+|yN>v<D&FR!1(0U~_6)@$paL}Vm50{m-()~Lzt+sifPCxo%mH*4$2|T)aLe=}Quv3_>*>Mm+%g1r{AxyucrM~Q!'
    '+ett*KK;eNRWE+7Udz6FMlJs0-(qQeC4X(l<CK2C_&NR7-LczG<MCWp-qo~BL8oTdWWU3or_X=-;Pi)o_7HopmQ{tF;6=*y<tP};'
    'V2{v3q}ItPcTJC`ddl_TGviaUxYglvw$-1-Z^CBM&EizJ=D|!j{I<&%tE8<6f8x7d8jMGFZA(<coot(~VQGcMigQTy;FslI!?@G+'
    'XfUQG^4(o3cK7u8j~|4?ht}HZ212L-&N9ppOr?kAJ$ME)>1~7&{aJ2#7MtHV2Q}wJzb@2Z_d!;4Ri*rWwkeijp9F(&6av-TKcS_K'
    '=9B#(soOYGwLQ$@yV6e5<Qs_0XdW?<V$$f{4kMg2ZrA=E_I!C}UPl_dN)@>GuDV*>y}l;g^c7MnzdREP2<0#sA?3wR`URQ}U+qRX'
    'Jypj`&4ErQ>i94m9OjNl00cC<V#4Ui$Gc!wria$Z`qbgdL*n`brm!^W)TQwW(s?}>beZ8-brZ|Yufu&(*@e=9%XfuO2R-96X9lzy'
    '!5pMBq#No0Zd<-KJbLc|37Jge2qv8`lRU-usJ_}Q(T7z#Tc5Y`%MN?c8i3<)7q`jC+H5fIaxL1srtWBM5Iye;UFaYAW5;N?kfE1S'
    'xNvbe_5e3p)uu&pTnC#=<+q<zu23fuB}2TSYU!h6Fj(kWk=z%CR@H#jW$s?C$5<ra->i_-HXLro(V9Q&`@{F+F#6wuB*wS!BshqZ'
    'lO1HbPWrczV8QA^@$Fy|9wbv`zSPq^k}|kasV<ywUq!)umH-nJj00qLmG^yU!oyn>ND$S9d&Tr-d%n+y^YJ{Mh48_x$Mf*$-ssk2'
    'nz<LB!ORhjo9|uaNqc~Y3FmV-<kR-zvxoHJDcsfkTvrOO_?uLH58e?=^O-vR+y4p=PCx!o|3O1q9}!QL%BQLFHa+71yt^LVVy}Bd'
    '&XBl`mvM`SiPD|cluqr3?+1J=vmw3}g|oCjnU6Pu5tEm#%0b<YBP{NZ;m2y4#si#w6eZLa4^r2sw)pH89%A*I$mmY_03eq=L>A=;'
    '&qX-P`1>(*MuDU{oFi2S(hU!jd|}rZw!(wMU!FlE*qgSa7#{@tiH|2P4dDh3XLM`y>~Szb>}_X{t}W$;wg!UtmNgQ3zIWArvn_9='
    'Js6!lxu3*Dsow!I?<42o&v0nombc<dS#R6JTlq0|ab-k(+>Jumd@uf~H-(=3;ZGkx!(518uM9&tW+@9E@evH3%X%oJfP^)M*?|(U'
    'ou|Bww>*-Rc2G=$|D|J`Lb$Yt;RvKVJh6IqccTYzYYiTyIKjBBg<T+q_hIjFHk+oeef!&7ra$p#hy4L?&6EAm?+3&Aw`cyrx365e'
    'zp=Eu8!?lRz~KoK?94V%gnhahcp!3L(+H%Gt0*6)0o;|2wd+HF_xRI2xI_Kv9^6Xd#6Jl3P>37{vpDi-l97wy!D91p!O&$Jt3&??'
    '*Grlog}{rEXs2hEIwUJ&33L1)9K0UHlVAqK@{XUbj*yMQ1rCzgiG!eS#>o^qG0{a-xti_4Ay7=(De-)EALQMMqZGHagSXJERH?no'
    'yi&K+ef1{o9G~Z!g=qLcyd;JRH>7u;ii~5_9r(<Y%&0Y%+i8J(s&_X^sms7p!<j5iulFVr<C^Z`BJac?$%%*#yDT0-EwIEvLee{I'
    'Em#?>98Ou_Bb&M#UF}2FRh`_8uEFd3Y6JyF+~Ei|Hy)wWAN@eRwXEJ$y^%Wo(O>PUx8RT@esn-g3k?fS3lB{}52I9bk6bmKo)PcN'
    'ZQPWl3C1ny)oc_f_x^esZ-e}?6HnJP<JZ3p2M!<h2Y!;k*onNZ7Rl>wq}0=2d}xs-^H`PX)9S<QrLxG>b}-urVZx!Jd=XvfTK)=M'
    'qfO!{4W0RyPyYBXp!Devf5P0$ht@T)_Y%B$J@JRZkotpV<(ejjl#4!{@b~-|uFH?8q+;Rb^rIic|9XzIg0n@-KR&_ggW)#vnfLbJ'
    'hj0G2X9>X@SSb8Hv8w&mW1zcK|7d9mc&Yn9iw*;SB%f28FhOcH$KxQA%W@kwt5#1x_%C}SqF)}a=<na`jg~xHm;$lVdkmHRje6><'
    '-&g*Zpa12Tpa1)Bk4``Mj7IqQnFmLv4}2+b(L?C|Zsa`%?t)3R3Wot~YhWfkt0~-vwhD@iCctGKfoLV)4B`kiY0QPgw#WUCo0^EZ'
    'Fl0b{eOv$!SRInv;QS!b3*ZDmzeA6B8yL$$0-OAb;p0%}#bX<WN8ykO2AqP4w=z3a)A%?@b|X13PzyceYeTC6d`}D9`aOQ64;eSO'
    '0`=v_Y1qh-2iM3rM6nfS=CQuT0#tA+uX3Vyqsv6{BA%jUlysqAsPn{n<iz#;bRA!Nzb)mhE>wSFZL|E>v^Wh-^{J5gM6YDkSNeS&'
    'ec>CV4_C)5^v6JH;44%_4`xh&iLSh>-oxdu_*le7JfiPf6{+`xGkObNyw|^n)RCXugkN}Ye*6~w3IBflsT%c#Wa6WIJ=ljW=~aQa'
    '!v5!iFds0pd|8O#fXZpuD?@4xiF1LgtDS{ex6$W2Opj#9M$IC9o}wajzR%ZS<q+C-b<>~r=?d-MQ}|SR>Ug9%f*lZVboYQ?O0_tn'
    '@9dBc;z=guu-+(}^K7h*L)sEuIP`)f)H-gb_9fqStjjYBc2xc{MShp*@Oz%>dGD&zPyd~I&s&lMZ-zF|ybi38Jpsg*0?$i=-#O3B'
    'jRd%2-gNpFx5fjvtofri@t@FZ6gKn@^W=L^dVc65fP)k{jAn3Y0CkwBLHZi8LrA^{z<~H9fJQ#hab!qD2M1j>S|uQ6<1k~lKxzWo'
    'dHTU0JXuyJryqPo5&}+!zANy$_nyF&;GLiX7sk918lD(&8LSAw$T@IotP8L|$8TAN)}OPiPh6VaYhTo(@IA0ZwiYbXLY>uf(P~P^'
    'C%WUf<odRF;$he6MCN)N<w{McSJ)zyMA35sQ!<7trsu;pix2Pu!tJ#U(kK<Bi&P=c91lXDL`=cgmS9jX@u1vG02{=$3fAP|c<wB#'
    'H|&M5)Dd@RDv1H}-ta6fuelLq&-C}Rz4vsZB&9#yEV7X5fv5?k0=1zwnOEDOe>eGGk}B-Y5~dck#vPKTv%%xoUE2XVy-q?yI-gGC'
    'WR_{;v#pO(3T=OLsOHgd48$c2CVmu!e#8%Gpf|Eny)3ubEgX`4>Ru6HzPFEW_z&R3V_0g$N|_0S&-Rxd=A?eRJn+WIWV7nYE^8Os'
    '15swS2T~tyCtz?tu}j*g{$=VF35;~k;ZP58%MFqMMIU5aq6jWNeOR-TA&OO2wu<mdOF+NXKFthBQQ_<m#L3-=YDBJW82Xbq8p5Q$'
    '1=I`CiFiDYkCB#K2F^@ts$WyZX;v_w-&3bQ`#%p(fA)WQib<z;kSn<v;LWaXfn*gNgdnsfyhn1Qz&-5f{%^PM0Pya`HnTnv(K;Yu'
    'D1s5s;S`rTc)OvCuKq1+99)fj9t1JZAf6(?5fC0N?E&xILk52tb@&g~Q&&%TOb<N+4j>6R{|VT<2~ufk{OdPVbhb&rMsOaAlaNke'
    '>mT9-5O{7)$r1}a%VtIjT{9CRWUlqZG4_8qMkUfAsRLNuLoyJYsL_0k6GOv5HEl|wRuDWvV*-?8m;{^%h0mQPhB0;{eV&MLkL2cq'
    ')(`L^;g@IwfdmcC+jyuh!?kr8HC*~g2Tu?-p=pkjV8W^<6dw|Qtm{wdydu<3%hXrvtoT^QT0lzl;94UzZ67wn(>#5<{7gM46SJLo'
    'rhmh7FFnMGeSoSEpyGE)q$?7%CqSljiFMo#_jxynh|IL?iPUr(r%E;_)DK_2O%o=MurxoeTS_V-qpKkFylsCa2>mJ?n@I>e6L}8D'
    'am(0*X6nxRSP{ije*$~NY-V4KhQ>hnhbPMHc3^j8r%FHI7wlDJYUUH(s{4U;aFNa9L;V`O+l>z9egcAMV9JEElVxNArhO?F!8Tvk'
    'a(#Y?gfknhiWJ%R;Ub#Gz}YUN2@qT=)s)-A?s%1i%~Eb>S7oU0)k9dzgG1#NHy|s^4Z8t-CRO+VW*BBeQ^;&MyHUlG6;@0xU*))a'
    'd7rOsgD8m#EJ7k~Wjp(&r7A=Pk1T1_Zpn7kRp<v=+*?&^r+@U(3gIq9@*>vY0L@HPVidk9^ei1A<re%o2AY;+mMy@R{@_oa!2i|n'
    'scR(N)8Bvek-Dt#F`QXTee}fZs{$d;YJ%HhPDW<oWJ;PGlBH<-_zXrI#>dF<04>1I?qOH=CiC$g@~0kbOW;$?)a4cIa7>~9&{8mX'
    'Bq#l(Phi!(Bv{j3plMz+(=3x*s7n9Ye|iLT_nBHN&g(!56y}b>C}_?aGAW@?aGOMA@<t~MjRt3Y(tINTkSqc7kp!@X@80OE)#xN^'
    'iLQm|d_3MKKqlTl3YpDl?7}i4C@`V)Y7cIny?C@|YRc3}g-N)#kE%PP*#`3MCqocy#<#;UoP}WcI^A4A>WL_4bDD<&+f8k4+iH!8'
    '{EL60`nVVUr^nA^^==~*^5UPMi(A3LeC#Lr<swrYvmSzRKuyI)JTfPQgHD9jd+|@+iZ*k=%QmLsAP_VAL(tucJf#oT1X`glM>0uJ'
    '=Qx~%R6=Ty6(eBNyN~nVBXR{Km^Mtxnur081lHGRc!`0LRz&lyykl>LRAVev5p=VQ)E9ak=1VLykaowfUdR;We8%bg=``?@lujb+'
    'W;N_blcSrr=Z93y1K`Ed5dV~o3;VLa<UX+XMnET6Ef1X0I2?qt)#M=k*SKc4fK{SJyf>vu=^@1M-+ziofzgm;MqB!G<tGPhV9QtK'
    '5UF`$j8q8o@@6Nf;EoRh0*dKaF<Bo5Pvkz@jo=cPky-$$^?|w!qrI$E1f~(XY2eoJ(RdVBB|HG46%6}oD}cKIrV5By6c7-F&5|uD'
    'u5-D=6*TSM5i(y4QLN6N7;SDad=Dxf`mU2lTv?aH$B0gEwOn2sfvkP``5%Az`JVzWiOn1>ExFFDF5GjBL9H&8o>!G$i_K*^TuqYr'
    'xY*DM4IQd1_KG(KbN;|lguF-JpTksm@)4YR>W(`7>rYirx+eADBa2~!8c{aV6Rt&rG(cJcR6te^*sECBFSrF^SD~z-En~d$V07=P'
    'Iqm@L$9*(G#{EV*vSa@Qj~$Sh<3Nq^V9{f(1D{85RU~PUgYog>VVDFtzRFgB9tYpzTR|+QqXV<)$fOC`i=rX=;4luw<ZlKnUpf~3'
    '>-c2F81;#yVt7@yxLN`BDjdb*A#`#ZVJ2THgB~QvDk2jk_a8rpHs)mgF%oO<0~{a?j~Ua{7)&5p(Z*+}7u6i@et<M}8V()>!+dv?'
    '>5d*VvU#{eHUlUTLI3-A{A7Zb?f23_h~~X<(qBiK=Z_8dkQOH><N~%yxfTr%r8*Ux`tpXSq}t)nr*X<xHR%?SkY?|Wfad{Habn;u'
    '?{^*qPi813&tT$V=a44%C>#c?^nNna<{<Eu8V8e!Po45gqapmAgm;wcr6^wj1iZ_PqZ-mN&`cN3+VK#$;^Kf(#k)5*6y#OR$2AKA'
    '0zsO_k)=p~`fiQMQAw12SNLPM46EO+2{*=X<Z16+#!|#4_micXr-g@lYuxAFX9`i)=T2e61}iKzWLCl6NTIr>P!$k{z$dF2vV6c&'
    'Q}vi+6(B%r5+ebcPsp-|c8!^L#7CFWFv4fCN_oBMvU<EkT4U-03od5%WfFE^>%@Al`d|EK;14Eyr+@g<)8{{Vu=jB9i+`rkC4M-D'
    'lXf3Cgdn*Yq=Q5cdQW&;=)#^co}fC704Vd|5PV^Pw?sXB+Y>{efBEDme}UWd#!1fEg9VGs>`UDV$G{BC^r*;BfPsHFY?1I8yzRVO'
    'ibtewd(6$5Cl9c>hwyw^SQ)|c8Q~ege}>9ARbGdQ{LL)3oW&==utZ2g{qfBJr-Vqrtu7=$i^%*+AO7e1c@KZ%k6TO5zmZPZqQvWD'
    'ylo#_M8*#E=}XWAL)cPpOYA6Exh{T3@OenLai%bsk~~LTXBd$e7A;L?*dh0ro(kk@(Qt?ldS9u$e6xEA`x9oW2eiH=6%L5RLArYh'
    'nqmJXkS_#uN&S<|{ENSyz*h`k53mOjd56(wytNM0>Bs+3U9qG`=o3h>`yt*s{TF}otv>9lCnva4w=|@UEC%e6pQsygJf<J!N#V!G'
    'AF5J?Vo7iFG{zSSreOCHHAr0k?j>ZsDmx^{qg2A<EuYoH0v+&f^8pDpnHa>AWenl9?i_b9%JK9u`?7gBBHSkTH^LG9*bWaSKK{6c'
    '&Vn8*)V=Nb#AB8DF;tD(6veiz`C3zv&1ijPZ{$lXWiW*e6%$w&i-}TB)g?M~!jn;?TQQo#>>YDcz;mjeh>I3pM-#S33-hl$6^#A;'
    'nB>X+lHME9LGoL`*+--Bpg*H6L9A5n1)Vh98TjV5sN*b=j=4Y7=1oL;f-;Bx5i#D!Ak)Iwra0Va5F)|~@-odIltS&MH=xFVSc!iA'
    'K*ph!P^6E-^BoGsrP&_F^z}H7AF1ispQChpBCHE?WbXvr2VWfqb9PSDM|Oh1HnlpZ-Fl$qY+<Xg{@uuX@tN$$7k|eF=9dfYTt+e)'
    'Cv0&Q7l?{KMk#xCIC%|wv!d4R&SP!+F&knTmTWmQWhgYHdfxhI<fXZHgi1N;CG(5SW>^a)cJ(-M<vCkX+lct4B<vg?MkADRXbxd2'
    ')b|uf?x)W`Q2l-%fBXkCIq>R0?dw<j_^OZH@<yK4U}xtOWfWwld0YtLAF$$hLWC<~;vA{+>{oS~CxDg7DR5qB!)95~d1!kkRqgXn'
    'cV$%#V{fb4zK1OzhiS0v=&);75*eE(G|R+5u#gDz0O$J%*Nb#r===+N$T|RoZh5F}`5xSUpCX<ZqH;%Xx2!0fBa-V<_GXLV1N`rV'
    'r+It6Pseu(kM(chTzhG(NM81}J2H+S<pQZuzaWsow9Jg=m<;B57)Sufpa8{kAq*Pcb00X;LQkeX4L2hx_|a~JXPchS#At{mCp1jg'
    'I0evLAUVFAA0RywKY5fxGNx#*9Uw>mL)*PH3ZDc+xQ0R*kw|Dmt8pAT58F^S*ZR|y6u>bPu1_x|ev^%rR$~wZ!_?S2!}XsAh4$cp'
    '1dnl`9?A32Y4{j5Q`TP@6Bf-7VYxA%OmBe1(2qwYNveoiTwQ9*kr{hrw{#}OihWSGSOHIf(LOxP79flq#uA#34fDR@>Nv*bqfbr*'
    '!eQKXH$qlNU@Yb1t|LN+Toh?(fL6(sAY?zgNm=p_Gi)ao70FHXu_pz8e?8p@j>5I@D4h8)xF|4Qon^+>*5p;rq-Fh0)0yXVKgpF+'
    '>ggS~^?2U;y9AWpDVcuv)}h>HJPgL~z`U)+NrZ40HK^_^6-%p}&CyHG%I}qBG+t_c^P%el{mILyxIFaHf=GH>`GNlAI_|r4Q*=UV'
    'U0tjBM1S-Og1&D1Bix1RiTd9Es&?2QfIG6Tp48N;lw*UyH@8$TUyGcn8j}h5>MDF!-wVX*(XHjC<u7C%H4EL+-QwU7+%Hk5<qaN`'
    'x3ejpeOZ@`u8pWJsw{_it}b83oxj3cA5Wv~{mYk;Sh4>IVi53XWrTK)Y&`-*dq%uBolm&M`*}l;KzD`Jkl0V^lw1?YCjvP<42Q!Y'
    'V#X}Ay_hWdrF>Y&zm`X}w^>A?e{)nX{PeXY1#&`-%G`aX>P{;mW3JQc^){E)!IJk{<}L?J{o^_8gQ=D~K=7UuEr{Th8s?v^k;LD7'
    '6b9oVVq?HCpTu+ZD2k8i+lsD=@_v~LBSKF0AMSh7(|%yt75fBvu1z1#{*x+G>#ICzm!&X_7)!HPh)Pc;LOJ*`&QIje=7~||Ae)Gs'
    '6o#*%WrGnXIUP1x#avY^yEDr@T5%RfzQKqjSM?}vhVk@JD+zCYuUSEuvOXDDMU>4m6LzY|N6Q&oxoj!wQ@e<6p7b+)VZ!MTeHXCz'
    '^>&=hEbHN^dJGTIb6Rc<evX{}V|Ji2yg%x34EJyOSc4EUM0VPqM3IY_h1U=fvgJlP$lK(b-p>bP^z4a<)B=;bC3;F4KxDg@oqqJ!'
    'J>DvPLSp>!y#%;qS|+jbB2i{3Q|{+$SCL);^ISq7Xp3?V?||rzN~9mk-$y+h4h$sq18AT}+@yu5E$PAB#>2DCC=rVr{ddB_BXN)*'
    '#Ym|{E(8YZO?*Cs8f}tN-oJeECqEILr13V!XLbu-AtVSE)-LX1PfzLxx}S5EP`~a?G1QQ$OY}qRns#8RjZmib9>k-yWHo|s)Gt07'
    'pt+d!=eHi7KL7LEY?kH0-y-wk8&8JEHdRRMreeO($1V!9p92|ZWfKtGhUFSyP{8t&O?r^5uw_orFL&3^ch@g;*EikuO?Q#pf-HT;'
    'F1u@K+wFX>3!OH7hAw9{6Wf)kc@P&QC0FO3x2RHvLDu29k${jW%1{v8h9H4U7&3+z_v4g)wwr^iaL(+%ujMD@C7KkTnSS&52(cyI'
    '1GKnL$HthH*jVX)e1x`ynrF2;sTCAj(T{qK#5!zp&J3ptBns&vhVYngLt}$OqhRkLKAOE3P^0`oKi+>|y}LyJK^pxo{=y3QwYDeK'
    'Iz92N5nCrO-$?)I{Fw(balk4#1aA)l^2=hj!P3{WdnnR!nORiZ$z5yAE6}4#Ta?Qx%9inT@5%d1!=NC*dn3k9fA$aRJ@V4=3f;@d'
    'Ym(0HB_P)HH+-~XJwS<^9t1<CuB8GQCvn7l#8|&Ts|)^ABp9+qK#pQR9%tA9fdHo;f9mRm1_nR+<3@OOm0VJdSEPnMMp)Sj^}{wC'
    '4s*&WQ5M;gDS#6+58c$jo~82QqeZ@Ov-xz)UblJIEap3Wx$}}hs1nL?32=$X6lI@gwlk#~1WL(12V#Ie%TP((l>MjXDT`D99NduD'
    '2#PaNIahYcg=b5TA+7B;22E?zbLJ?}k?cGNff%KD!}ACj39Re##~-%puZ7DscGD_*ezSe&?%iA3_@#fB5X*O<1N|+;?}8!zCL;NI'
    'rM{Axyw@LUHkNt2*Ij?+Ws8KHpzBGjKo3DoG4_-)Y+({Pn9#DII2n+p)t2KhW&R$+w33Yu9utABbj-{MBcnVf<*$iTLHMjU`@Olk'
    'tPbG+v)@~pQy<t-i?t$XTs@1;a8}g~HTN=tjCMdN8PB7GcJ3mNbo`bf^9<P>8`^d!o&-#!`XHnbzSm&5Q&J(kn+xWI(HPz>#&A0Q'
    '=*JYl>Gb(u;O|`creNk2Dj1PEG~GkrnsS%tll!5TfQI)&+AdZspzCs@?qrX|(S*z=w+X@CvG>QT`3=^if2CZNSIR0(zBrKd93RkY'
    'J$fjB@AaGB_I%P0qp?btme5|d*P|&eyiU|?$(Yd^ixRRFk(NYFkol?1vR;ar3E2_Y^Qn0w%S5F&D>vXR(dl)(+VPfhCXJpJO!JH4'
    'u@8xtty^Y=Pz-)a3;4FI)>1Kg7%J#C<0uY?>TOZd6y16LOuwm#%4$ce;J}(X{-NGt>pB`{AE*<2cW*wM&S$#H?Cm=38f?z>3{8zU'
    'mA2DdI}8SoYy&+Va5EE@^Khs>5mZu#?+DS>GENbY+==0=c}RG*Q=RU8dN(F0J@lhK)CfoHhM$In;P>7r_)?hJR!8~yz8M~c*gx`A'
    'd83E|<<zBb+iy|JnO~JR@&#TZ4Pn;B>^+z7Q)g8VrT?m-tdsROd<e$|{^eDHrL}5h&v1zoL?KXUwh>WW7G#+0CW!Ikh*D^Toc6N~'
    'O*ZD1-NbF`fQQ<ynr?Zy8p!7=LGyGuZsL6HNhB<4bC0drdsIn39<fUvlNTJMX999%mZPLpVml@eHbS4(mD$m%?c>+K72G?3XSn-<'
    'lGj7!ikiF9I1UhxFUy%7n{D)rIN^yjK3-O|Iej^7&d2wFv(^#i@|0<-2+yQCmL74+*n;jINFnTnC92HC1h!&$<z_Gp9zlO4u$=Db'
    'hCfF^{C+$>iQ-A<kNX^ory<B+F{WRs8VT!%sKX7A3{QXfsV1NjTZp4G@MmbAroUr93DPxlupg@mk2T9A@@+lX`R$$45B~X!e|#vu'
    'H|5H-xy48ZWr7w={3qdLKG9ws5`{owe8C2wcnp8|*BGdYn)@DFyXhGV;0)Xv`}_SJ3`H^MBinixSfyZ!>x3bvv<6ZN=tm-vzwIaM'
    '9H>*?^M9DSFIBzZk2e?lnBwltBOW}9Y@R=(=vbop@g+)-hgjNSOr`{EfGq6gSO$?|c-UZInSfD!z*j;EkDS<XiSQ5MD21Ul6)dX+'
    'y8?F?)t}kLAD&E6(L)3qJ2eXV?xIFwwl#-k`Ac?mQgWFELos?Afpn5;pF0!0Z9tLSEfWqZSL&yC*~|K6MJ6Jm$WJ0#V=^+EQSh&+'
    'XS&RL70qiBw0I@a2fNr~LkuyqWm8z%K)jHBXd>G>cTT3M2ZKS}l!yxUG#HW(Q52gARNC6Z*vA-~7|}To{VB%VaPCyS89nW6Zn?P}'
    'hvOk8Imm5w=_!UV(UBD?L}#`W<EaEJ?5!q=e*!Erh>pmCu42>^Xd26=TXa{!9s55$c<5qj#&IfsjI`D$u`r+_E5TwE@P%w-bO(Q+'
    't{p8R$F_N#2}@vX*3e^zERD<vaPDsF{esFSKSBi-?6@KO;E=gw%qAT;&3F8aOrZRO&Z@LVH?SX>tz^+L;zX?5HvHq!e4H<Au2-IC'
    'n2!E7EM=c(3a;**WKM+GdTPyFPyFN1Uv5b(Dw#Xw5C<`x0pCU+5Ru|Q1eUU9H)4taTmZDAc?xj_AspR!n95S1NgehrV-Pk%t@-aK'
    'e)Om+wCctJp;e)3da+UD2C_Ecve9pa?c;mb@f@!n^YrwGKf#`EU<|np^e`?43}W^mLaqx~1ag7N{B`O6LsM@yfoDf0F$mnSg0u=^'
    'l2WW!W;|G~*ML_r8ij*UyDn<Sr7YoveLYery&(=kJrNVY>?K~8!ZHTxGA;x;E=q4m3rB8b=oA;R?mvs)4o@&FpVb|0S&456waS{Z'
    '7ha~;c;LDhp8{BJxXl`>tqv--N6{LhyiaT_zjn*yLH~;VQ!;{ZZl}y>A;-pU+HYSev9VkE0<UI6kpd<j(*rZvwEmkFTYl5I<#REe'
    'G($-{{|WE>oQf)c4sZkM*t~q#9w*qA-b5a5HSCk8H#SxZyXSJkTjDasF|OEU9rrwK%4h{Qq`9ZeCafktbQ_oG&u{kMSG@mhlDjD+'
    'x13U-V*4#hiiyMBWO8{yG?^o#eerV&jn<MZZ(bx>#>oE|Q}PC?>~F`(1PHVQSj>PYG*)j^?uYVSF8dHV&QO8`?RU0$`uu}sbp!s@'
    '^L_gKIX!r8R?k`{5e-V&e5f9)2Co7m$T~pjm@-PB$Gx834ae4vR2F9IZlr3H)eaOPcM9vsLh(R4DTC2>RUht`s}FZ?LuXck{>sU`'
    '6(LdGT&g*)jfcAxpXIo8tW&w4Ka@HOqq%VSOpo!aUwnkrsd6MjPxQtx3T%+s40xJKeIUifbcJD1wFtHfUSYrZNMg_1!6dOszRjT6'
    'ioVf!C!%ct;^N2=!^da7=3szTSDfD1(%0YY=?mSmjpwBxJA6%>+3;JX{Q-Mf?UyeY(pW+#w18)Qh+7d2bn(CPH5)bPy=ZUe46G5K'
    'S7QXiI+82|gSJ-n_HpzSho;ooz2Nbl-TWSOP+v$lS#@U)LX1kj@At(`cr9lAc7I}G#P#wijry8lK>uEC0=Ug4fZP$w{13UpA3o=Q'
    '`s;{7&yFd^8U|GERkgjnacvD6?axrpqZ&#X@J&oly%#^H$mM@2*p{*K@c!kKpZy<u3Wq~|-`?n5TgHwpk+sV}SC5|8*<U!x6Q6vV'
    'P_?N;bqpjkk{v>qva{(*t0wsCo8C5)+hS@zg#Rr%wZLrVXBQrv*95c4>MXty$LTC*w>m7^t>(V4^mW4}3kWyU_qGHL!Pgizsh#2L'
    'kPTn;3|inW%vY9jCu>}q6C2nP{<|A_<ql~&*|t0El#Q^Yu|*^EbmSOG1TC6Y)b$alo+!pNMD446oP6!UuOm{)I&E%mZ(^3j)hv<b'
    '{U8C(GFqGO2b!CyC{=Q+(WVr}CPc?>8)~29>DZ4bG)JV<NT9Usy?6TjLz%Z5^m9xOm}p#<1Y;Anl)>k8o{X%}9`!@mj>pAOm}F#U'
    '>^j{!CW)qdAd=AGi~~U$!|B2@lpeLl68i@O%N#`P1UZE-Fi0RpSL4X>#km!&CkJWE8*(DTL2Z%dzo}yzrsyJ@M8^@rT(rai=*cNf'
    '^wzS%LC_d*2so@XoaH7{m=0YjJmW;Fg|gUK`(bUfuYRkIgBIwV29)Rb7(KeiV^X4%bPT;QweDeRCrlo)XP$}>m`gH*u}+=l#uAj^'
    'eNWQ^y$`Kui8U*k_Wi*CPX`X7lus24InseT)2f;Zal&_!5ax~r?U3)q?UTu*uENYa1^%&wT@zDShjVDz_)dI#9_ckJw22o*hsTnw'
    'w3H~vPQZEQ5%|%`y(qY8;OH!^E9SUfp`d4sCD&wpAd@h@pUhWQ!K|^_;W*sK{S8b>e|vTUj5uyjY_Omb@o3x5JVJ|7iTIkpHA1*m'
    '4zrp^jGeFvGnxmi&nV?pnr&8!6oH?@F$D_6*`>t-TRU(pi_xPv{a8?p(T8wTLxmTm<~^)@F?xXa?<1c6RumrfhZw9w|3%|Wg4yik'
    'e!_Eb(~9Lmzp;q*kVi1Z(y6RqLioD{wsQB3DY@~JHv!|&P*RMhG5T*r=7-*N+BYF3NQBWb6EWne;7=oeoCf9b3DUU+#UE|Y4`8#h'
    'nP`~ak~;XZFhM5G4+hnA43eAJ%?WN!9ZG~^>gm{x7^O2c2`>z!W?LWXV4+sb68@^%I*a$IXJXFmK@EEbE-ZNJ>p;io_h9<y=*_o)'
    'i_04M7H=gT6dCV?Av7l|Mjlt$q$%gzZiM@ZpPXz3#DRSiX0~D=!iG}5rOi2Ko}Hsi9vlT@ad;yqxHo%Z+9VOjzb{WQf2#W8KmX4!'
    'KKtUIB`{{smv^hfVe!>OUO`*MS7S9%;;zO|HqdIKNB_Rr%NMSB<sKlkck8jjPGje=7t|alV-h3>tCQjr=pOfHRoyV@$Hq`BG4##$'
    'Yh<662`AWL<~k(-fYy}@_KAB+XRF?~>AyET^Jx+v8y&kh#v5lMEE(AlM4qu|VqF{1h4G0f)9G97TRA|ZNOWC0@JXNLjgjlrl|^2~'
    'F4%@06!ZhQ5a<`qiq2`L|65^E<C%{<bTvu>5lJlaY@zKE5z542r8F`gIVn-_C5}-<^PR%3Mge7HT`r!#aur?%cstN#5KENC7;~$k'
    'vayGOYnP}9Ryv61nlkIKWRHj^GX2D`+cRnW^rL^T3SFaE@QJ?54fKyHJW3y{^WZQUnf!JpC326`8A#VN%UW)R*$AxAy-6^Ue04l5'
    'PU^HqlL;L|-(i}Gl%~SlU-3P=q`qT$US;;i0q6DPz{M%qtD_UCOp2HkQ5Y994>;GzGytItDwZjmi;%7#il@Dj%>W1RF>%r=ZlxXZ'
    '`V9K3$-!1YRzm&#fXHTxqOK!eSx%E%%=?w_b3Q6M_zz5sF;t;Uu`oq*JIbHVDo}B5vX<{>Up9`$DqBCCVnKU6rLMZhM8-E<(uhwK'
    'Tj<z7X&lm)MBsx-?N69*Z&S8@NQ)F?yB_i`q#F@E>M?6@R>Dh3;AV|fPS-0A`(g=q90RS{3I?1K(${&-5)Q*O;f%{xQb`j$Xc;*Y'
    'ez*q@i6Ij%EZ1BdHE$I*fv0${=Hak*cFnJw7-+k8+N@A=cYVnqw+3fAqu6NimnPaWk%a_1Ph}#{OuV2tSytTVjA571c{5B)up6<8'
    '-16rZ3t|3B`24~IlJL79aHa_k6rW)9<}nBQML+J~iH|DBWwx)_xYZx)$c3-p>L0-GWBFWpJ-c#5vtE3*gy6xzr)UZkGt7i^$GV_^'
    'XR_b1b+BJv_kJT0OR`PKrf3dfiEi~$5BvQ-hNETswOKG8r#kk$j;uY4IqaT4V>z+JGopi`?ukh?ft>OzGtoBl>(6H~#@3{$;LDhA'
    'XC_vE#-$1o8oUo?fxfD#()1*n`A=wB)}7~N8cWc7>%1J3-J!%FpZN#YrHF?_stU7k@;Y}bTbrYs0NO1s>wq;`BzxL9$m~Fm&G0GC'
    'cEAMtjt)eKXEYZN+?&OFIyE}_><(5?O^PY7VTaMx2eXVOksR6(QKif<(%!83$&?L*Yz`-o(Z__xYer~gIi&_L{aATp>@Cq%8%7)='
    '!qmp0_oCRjO<_Ls2C#_izJ{y7d2rFu4i6L_Fm<(D#WII}#E_{6haBI}n)7rw>TzT|bV2GPYe{-)Z;4GiYbdAYQUgB~b4!U<$L{Rb'
    '5*88`utEbmz7i)Zm;sT}#{>iNQds5`Sz3uE%R^yUX0cVJJqB*M7xWMMz#;nMM-rGqI<LibO8COr7Jx>OgEiikjg){IMaJhQv<Y|2'
    'MN;(g4`YAahBtbuo)wIiu^z;q@V_8N{pb%I7srl8YH~9x_X(?K2J<8(@q`$v-28h8VQ(jc{vH|T?u9VB@c>mO9BWnT(Ud2UAbsNH'
    '3g<PX!whnFpJRRM3Jt_-cZyc~Kx~Apimb5lbeCWqI|noN4MkyrSZWTOVD8B*Gn7QVW4^*a0%AeCPME78Itr6Gl0%6-<SCbXD+wZ)'
    'V3zxIZnjJ*ZFe%3Te@oBP2yoVIzg?%k)Pm>BguWDtsAt*-ZKsFNB(egZT3V>#O^$^T<=+x7*&P*%@Xw_llDr@s>u=6G{SHPLtl%2'
    'o>fHbBe|fM+;bZFED}GRx{)U_Tz3j7=hb9L^>A#K;IU@AtTJ4pufL|K-E^Y_PYRVxFdv58H5o%ZIzrw+BEHbqD9+dwNDGQM6Li|Z'
    'PxQK1x3_Fe@X7iTw*l>)W%1HjGQP`L9d&L$$PY6g4oI5i?2E3J%~Y_Xke+vAoR9<~Vjc{=g)KPY<)T1V%Suz*L*$vFw0;j-nY9<%'
    'emPxP#fIZHD)w5o3uX*^n~~%<-EM@tj@FNYW(24j8L7Z4&$<^#Xx+-m!~6qhn?0rlH((~R8MNl5OycvtB3tx%O8D)ZHkFJyjI3Fy'
    '5Jr;G7=BsqSw*!DagVm+P$0=l%KH67IW+8h|3v*8^(1q-|2LlItViSE3ET@9fMG29{8^TI!$iMe7MKMJ^O0oc050;tjxUoDa_@H@'
    'VBv>3a+!;WX8ELl%Zg}H%u<MNkH`Q(0D95^ZkY>)B6-11BX!(BqZ(Qhh*#Ja4IbymDCR7;S8pQ80=UQ^9?vIHxl~S3hx*8Y7zGg~'
    'P~}+?Rc6mCd6r0g7!}FiK&QhYZl7C^^)t(lvA20-{}qu=a!G9&O9??LkPuax_R%H4pL#2L{@4n(*(Ok{Wvza^t1##?$7r?}!F%`1'
    '&;RoDv;R*hAUc7CF7x5M-+I11!PKC;D=IW5TduX(qgwaE)PhO5<r^mob)$2J6iOD=A|dErlO={IdA&{Yzr>{6`z#T)n4tPzPW<T}'
    '_U82YbLePkcg5rFSqxub&BfjIQh9g1oZnr=&14KE9lI(sjx4&*W`>aWIT1YtVKHw_m?C>0Z_oE9>?JJbJ+vpbBuXSF6V$Ux(lH)4'
    'm71}_9n6Zqe2l^<3J%Dqo`E9N^zKFlF+mJGB<N$z)m%-<6Et<cDolDj%HNqL7x~kuXrn3+43jLuUncY))(gJ)jEta^MY3LeMp`rU'
    'llScy(L}^~MvUtug$*Gmct_f-Dm+QYv3duUiL9(ZRSP9x5<qGIt&@qukkcv5!}QP!qHnY_+-<hB%)+8&{)8B{J(Q1nCg}S85K$V-'
    'lV9V;VhV-f;tR6fvN}pLS^^(0X)Xz4Z)PLKSm-iI%XFWT!d)DtWveW6oK6h#fq_p$^*$`c-=Od=_FBd8^KgwOvCqas7#7UdsOkE%'
    'd$drgx?E~T!f?ZNLW-?r&AjR>%De38gqxEv9S1&gkGc3FIq8K%q%w?wj4&rdH+yw;IHV9HUj8v#ap*U>{SDXOuLV)Tq;_2?3PC65'
    'Pg3ADrBum6m)aRg(WLN-&<o;le(S+Q!`Mj8bdzF&Mu99#_3yxzaaW%YHOhfR`{<^fktpdzWOqX9R7akSQ)e94*+?bqmp!MryP<sW'
    'WDrbkMO)TcSUuz7^B4cn7*E!NLY}t45FV7BBT`yv+zdlbi(t}~qA*I`8_Y7)Z=ND)#G@xs@JO*(AVNb54u|T(K`<mD8>Z>pN));o'
    '_(&Wi-{UG!-4oba+ahIIGq3N5a@zA3pUGwh4&4e>EAC9bR7n^{sDqyv+eR@d)9J6n2}b)vLn2fQ0tbe4JWG)!+Tau&|50qt?9(is'
    '#frFAj6hBjSw6`ssgE&_Aw}Hd^bkj|2r1gfh#?Kn*=y2w(iX~~NU$E7JP=yD?;4S3!Q7teVIWHUfVk2CkJ1w7pP=}a8XTSH_}uRs'
    'b)^J>Kq<h_){JcVIF1V1_ru)L3hgBrCz4skcl-n|o!6|CAodDnp)oTle~8;RoO06SfDQp>N$#07JU%=zVZTu5;tbwd9#4`UX{&g-'
    '?dI`_#b;m3vK$G3qa`?cwi{Vp6GL$>m}co9>}W)N+9YC&_w>a-mV&I<Zata_+AQV0uL{Ld^3{=8GMn|$bTU5~agcfOkB&e}&|4_T'
    '&)N2zJXhc`KH3uVJS(^k$b>r3gdIkQ@)*<o$vl-lG%(j$pg*E4$ae52sGHcbq+Hvbr%Ei`tP~5oPFuxnW#+E=kV1B#9xvBbFFTh!'
    'BQOJ5d}Q%cpz_Kw&^|iLW-(v4ieZ;FE8`n()eY9+cy+DGQ}`uLE#UICDtDQ;joC1p`u4GXe~$>{L3h)9P&pI3qSd^dKL7KsQ*-V|'
    'sQdgtuP<(jOf)L7q%F;jYmZdTSM|1OdqmJruHX@Dr3=wvt;n!<R1sZ`-e$hr%Dd}HPAbORHz}0iU5>&5WsSUNStwf|KV?1ilSh02'
    'r<8?3a$uS?dUkQVJ?%;5h(x(ZARz2v%ZT?3C2E3XH?RuPxU6y{9X+9-Ioh9wGt?t3EVSSiR+*^ey%BFJT(}+1sDfp`Rdg4<R?Zjh'
    'a{g@a89f6DSx?c>co0tg@jAwc&ylC~^kz(U(Od0&I@eQctd`TWF{wm5_FO<fiS@t5$81&aD-ydT6OHY`srT#s^_$8cPAC<;4hWZ9'
    '1gNJj0M2G*0GxBWkHjsN=mvU$vTltFu`_2bzlE_k(I;zVXyqsoVMJJ^x6P^Lp!VJ)1QGJ%R*%%%o;YeqZVcjXb)|H2bVX2s)jr>W'
    ';~FASZjIbzt*iwzGUbpU>q#IX-k3@AF^Qs1b*F72fPxq{B(%bNVXUZt?T}Hu$b=|Nvue%lO(y+#`gI@nPbAqZBeB#Y?~3QFB8+q;'
    '+oZnCf|xLH=x6<2A>=Hx?-%PGsel(-dm9t`N>3;&niSDB(VS;#lrX5;mdT>17gvYQO(^>;(_d3Rt_?$(U;N*_($PfYqxlRGr)-sU'
    '##m+9HlYCWXRP_sMLjEL<5j&&P|dw;G-eWsjRX{E179{TAvHu%ITAFY2qdT+)I)yFR#>poX-0}bM0F<aC%>E=I}xrXmfaNGG7&QA'
    '&rKHxt2dSjC~oLpk&(|wl(g{@Aj}pvK(qIY58KS1eJK^ED+kCxbz3=GZHwDL)dN9;vs^e9N_WBWiwy)~;~pHv0d+2@3d2v}ea=(^'
    'E1)x$eN!>|cLLOQ1;gSjlp|}}`{i2mB;@8%PnvW4^q?e7+fvQ!ZFZcyV;NU*63ufxGZRl0C$nhyVrJ9vv2$9jHqi|{Mqk)-+FN=T'
    'IcG^T=EZlU%X4)~MM~z2csXA}jN&ux&{(+%#iq|o=aW5G-JUU>!5k{=0L{FwG-)WQ_-9Z84qOO4#JRB5y2`X^wn;mTG=kWh+-wVf'
    'vsDYjR?W7l7v{NFnqGsnrluH-#2$fXf8!M=(m5z}O)QP#dU+JDG>^hi)n9z*K$P{v%AIBOu#rbVEnbbYAUD3ukJ2lBPBC$3Ce8<P'
    'JVd|A%G*$=$f9L<<{Z_yrs=p$zVavTYoucfp3}M^spA$Wwu1DbL1uw`VWR0`lpw5@3&OTN&YkkQo}KNqJG)#y_ILeRKS3MVyPW&('
    't?5qea)*+@+Loxn`Nc_R8m$0ZzalwwG3E2_C44~j?p|6ldG*-Wk$e$NOnQ*wCBDCoj-GXlYwX-Jt1}C=94C|0=g(`i3vNIGa{eJh'
    'zFT5@L0O?^9BW`1-{`m#jOBXo{`a50$Ci->-}OX|`mQGi?b<(qqqJx3%p*zF{ewUK;^**BrWBR__M@!d<%Ff`0lF?o5>l*G@=)HA'
    'x%}jpZd9~#tfSv1Y$+9l>vwy5zrVM{7?%Uv`dxnz?}r+XqBxQ|O}k#<`?$H@Js1peiYSOFMQWxB?N>Pl$us4Eb&1ErR0qN!r`60N'
    '%0d^#ql)vJ_myJJ-f*rHVIIT@kctW0bW6NwN+^}Wao2WVC}(PwkT$i_D<JLYivTU>{M3*QtssQ<sYZR~1sdjT8?)GGmUBp(Chaf&'
    'u0-2=L545W$B4MS_`4;YswL>B@jSsKw;zAVf6t7?->P<>WAi%CuEvvK&-Bv-9;9dvRGsz!&YSw(_h*OX*M71UjK&+mXjVu-(=z?c'
    '6Lo@F#dHLoAJ0L+p>Rb<KHCXnLkdgTe;DIISp#Ewg6E{KUVimDZb3MFNfKQB?)9tCWy|IQY4a?eO3rZ~4jKyBFaBP8;L^&|O7k0-'
    '(jWb;g7@yhZz0M5r5HV8VetW8Ia*mA1q)0GYm)MF@Z#@j5(1hd&z=h_pFt=Dp(dR{(MGV8$G~uDR9iTKqof1n+UW)g*)z4<l9csE'
    '{q$sf6d)K$seV00CcYv1k5bxDj8(&GXZ%G<aZb>Z+EG4JqZs)_gKI!DP&a@+Hqd8*FQXN0d9fSW{mv$dZ|yDk2900Q<-y!^cHSGD'
    '9?XuBkJGw(f1St+ZV#dLOpzx30X&)yIWR}Y9AMw-+U}>Y6<NpfmMoPlldH6POZdWsl)RF&^)31rU6jPT<BIxURI;S1+w1RPX}Q<m'
    'V)J5p0bQq|@ybw0sqsmEG!$$;PHG2*b)?%mzCee8-Mx!X|Hofh<9aK@gs_X+JcRq1O?yp`mnHoJF+21b>&HGh{rIo1*x6=0ngb7Q'
    'HGLVTIG?ggQ`fqTdy{mj@&VZ^Bb;(VZb@W7JtR%AH&>@W_)CggKEhng?0}7fkQ9$NQ+w%TKE`-}TwOM`$3e0kkYNr^)LuN=!?Z2K'
    'V7Rw`viI)ZG(O%VcN3cCN0mYd<*HSW^f@=Rsz<z=a*vk&$6wKPU*DpU7id1GSb<8p1~y`4tuTGegiS|O1e$J_79*%J1=-Ox;rhHQ'
    ';s>{nzB*=Jl6c?8Sh%wjF_~e;=ziSWTdv`Z?#E%8GXJK(CzBpBDmRf^5R+CO3{aHM!qRvkps{d<;bZPau<BkWLEfJy!CP1Rl#O6@'
    'KP{(X?r{kfE#(3VY36Dt7t{$aka93D%q3<#lC<Ne^7kp$lTKCc1JOE=Z;g=i=G-5mm(+lR1eZc0KVCQ_@?%|dAtv&h#hA!%UQ|rv'
    'tOvQE$QWVMxEs0g-=bKq*Ww-IBu_-t-14jtS~HC>WlM!fLN7CN+gh@Oae6+H=N^W4d!J)@z_2ImW8uN;k3UtJ#%9Z(-3BJ2A4an*'
    '3e?j#D%cr5*pg97K2>jsNJH6&JX4Vb*`4Lm5%GxF(l_H?JoM-&-s@th3p|so5i=)V<VypdwwMK>lT#lXj@3~J&F%1NrmG|`V*%C7'
    'dVM9AhzK~maCjpgp7f1=$RF>`c;VKg5rw0;Y3$0xgflCOdHvX0Du~!%j8ZjAL_ZDA0*f-yVbEa?kVDTx@#wB>Z}zu0@5Zku{*f(~'
    'udc0aleD3aH9XJ~jit|shJG?cRwx+LUPi~%tvh!)(SZC-d10XXaHdzt3KeEG-v?^c=QDKQM4Ni^*4^MS2J6X(3CsngqNFY+Vxb9o'
    'Lx&LqsX0<R^Ral7`gx0O&5B{0%OU0Rq_7lVu4jU+S>!PvVh$?Hs(<m{x;OCRzcn?Hn_FojAH^=;N<OAtLlfPj!r3Fn^mK3dk;H$+'
    'It3NOH^ppe5+4flRt9`$5RHZJjisJtjI|H+Y^F_MCxI_+(?;;nVInY5=Fk2?o&Mpcduq=!PGDr%3|nSIERC_;C~5!?<0Q&5Hm13O'
    '`4JrFC@`69Q+8zFP&9JCZ%R<s`?>*Z{F3U9W=_5$+tu7Wpwk&jWz-Z}n+P-?+97gr(0=CNMge~shelH<Ilc&=Mo&TWFyDa6)!$<7'
    '$eW@xd2m6oF8~_q7_A9PBdlj46umgq6vQoolaF=Ehd1ZpcpOARhO#W5xHIPH`7xiu!@x&Z=-$q~oA=c3ydMYSB#h@voHCF-r8%aB'
    'S6WH*+!U7t7!FxF`DiorU@gvOX!KA$cqi~5-LjleMi0H*9tk6$!mD51M!8H4UcQhGqw98U99(C3dA|FHtE@YMRN}Vj&jRzxR%5xY'
    'X91N=<aXojc@)%)U^gmGS@Q^J2kSn|wx+NZ`WZ6q`4Qe>MGJBTI*pgRuxqT=DD|bDKTKwaWv7Zx&=NZO0X4<cv*$NKRa0{q_@jFx'
    'HjPO8AO@u2AU-62D-1*dvH+W~+_!WbbknUFh7;KEve{gIbC|ecPmhTC=Wo_*le*t6fAxBTSp<Qt2nLTtEq9{Ua`twly()Z0V^Y6M'
    'W}EQpSyj@8(;xjn^-vACwzOQV<Bp#q#i6Rg(TVE)Zl5HRcb785zA1cDlj<Q?efE9-om<Ewrj%xKd~zccj^9x)qlWn<Qd`VhY?jxm'
    'aLxB94#1KsXAw$ig3xC<Gb#%$6BhdmvihLl2CN||*5+;Uz+j}|Qgt<Ezfn>~U`eNkeGTevk~0i4_cMM|vM0L!EX$rNxJe#}wyIUV'
    'UP#5ryzy=56;}7U<nqfBMnI=$!051s&i1r^@sA+dOy`_za^D|3k_ddj*x+hdEkViM=mZ5U?I0s4^~4$x^5;-iBD-??s89l-0=p3E'
    '^oaiOeGreMS<zR8Gg4FNpCF6sn3pq9u-*wL0jW=gRGt3td4KAY_)5tVE6QkL6n;KbrjSm@Wxs@fG68|bV%|**BYF3YOM~cbFlnsp'
    '8tuoXL$7)F@!}VU=Y2m#HGUjsI@oOye>Ra)_Fwns2LTz<t`|j>gK@kM*YW|DkeK@-s_81!rjek~jg2(ExJHlX@hr5$5qayLR^(88'
    '1r9bOA(yOxQ3a%#z&pHe-E}vOr$39g-?~N%R8<5Q;j$xN0czj;<fNQOB6GnvM%`8}0B`%P-nAvpW}hVqK<fvqP0!u&JK@1W`ZfnL'
    'vR5H*5vxm8*q~|=<JNpI4u>F5$aiR-Vhm!h^^E~6Z6GQ#gV&1o2|TA(#4OXe3DW+;v6w#84+N$kwaGN-TVs~U-6fgK)NM;mVz^^G'
    'CCgR<1??azzRB~M9VFYB9T>}8nNyfIl$@81q9hGa(zZSzl+cDXa)`n<ap&KHd;CTSeC&Lj-QXpE&7Kt2?tz6r@oHJhT{2t%wc?p7'
    'E+ti*@tihGzi%~<z%U61K-n<XwVfcA#z{G7@mcPx;+Wpq4j$LqAm9}a6ZUu>NMc!x;1-T~AA0b$XE9$C5RI9&F}YQU#Ot5vU}Ai)'
    'VW4GoY}d@u^5lEH#pl@_N!O=7X{hoKqoa6y6bOOQaM+A=v-8Nf%t;l?mPLld)jJVMKyKP`98a_Oeg=@zj#HAHOGZp_%z=hrN@n2`'
    'Jv1HmbQjZdtT}r?A%<o;h;y#v%+YF>_9+`k;!FY`^(erc1{gYCjs5SR@Z_3!+XGB+JVYl>^unIRl#B`864}kyZg}d?-~~s9%7#w0'
    'aqL1eFi*&inUxo)kwlH*%yu9#qZCIvYgfUzE=((&QuSw04u?@$Hyn{}I5P;{p6}Bo*w;4@iOly#9E03ty`UL(zDBf<@KfkBGCNWo'
    'Jm=D>`ktDJueLh<+y4p=(1Jn!(7{A0dW3w+X7NNB?$V{>z3y2-%Z0r$7pBC$fpafvB{MSOGWtjp*N3Fwdb(3GC4YLi#53}DYDe9*'
    '9YJz+!j64%Vy-i((55BVi!p)VHJU{-pS^pDD&T-#mkMs19=DO%$r*ns46HzWCEnxc#BqNEggE@M9Ue@4{6U`k;w0s5&vBW_EUwsZ'
    'u?Nv&W-gIK?{(uuDNLA0-|bPUe}#wM<TF@uPfO-kxl@YG(7Ri*6Ww7aGujy0><dI>#}TpZR|=C@8lr3=nN2nZ$iC1Kr6fUs<u=aq'
    'ZYUxjMWAhSmbvI-iEZ6s9XM#)F;tBn?kc9hmHApzi7rcwr|^~e5=+^gZoKK{<i&1ldyUF23w}bO$zeb%<bJ~T;`$wn8R=pRud_rD'
    '%?(z8v7gRj44T>}5slgUTTiAw@o4?;3v}?5T^?Rj)!&oP#WOo<e9K1IodR3A8_Z|u2&L~)Qeh5<5-@;meZ4De^kAI@TsrZ|pyk5='
    '7qng&3`P@|9pF0S<USkG2<i!2?ZMu|y}e4T7zM=@EjU`*d#Wo#soCkd?7n3u>NRfBaBZ0ISDGdouPnR0Vk?wn@kA1RjjeE(NQ=3!'
    '#boJ(oD>RxKj3ZR+d;&sUT8EwOO(V8m?{3NPaWEcZ@|_1D46ZQ*Tfi7d|+O0cytT4+NRPkIozHOg@q0C$1H`z63rg!7>NM}zL`-R'
    '5FIir7rvXmF#Ri7ZuRfR6jC<yBl??2Sndj3Y6z8Kuy-t<Y0k5H1=H61FVFD`-p$rO@f4*P^t{U00t-(n_5B_N3Y_@U^)wcHwfERM'
    'O{=t2Z=?>;B8^~|_joKLxS%;QY_GaXD0TYrAE=rF2TRsfZbiv}cPQ7}?RvQsB-%lakz(9*9@Pq+KmF@Z75^r?jo^goAqTg}e7B8x'
    '>&_gHM1N=VN`HGcnbk7-tBOlQ2M32pH+L@?IUTMOSep0e6!!{G9Z_B22SXy;lNdQFQq05Bk~(!6e{lv7quz*h48^IT8gOACK*vU+'
    'u(WHKYr!p9X)a4X$?r1FY*Ad6BA<2o(T|D8`ttKn@pq2J3TA16m5Q=cJ?Ex!fh4S+&o;GP6znIoL@b%ODVf>Jmthv?bmHLYkj#0~'
    '%a@q|3u*Okc(2g|5_M3aW6AQ~K8)@L-k<6+R&jYZqRSRjsUm?KPC^M5PF2I@YJH62SB!QAI+~0+{lWiEnJj~4^(Y+2^7Hfuf3w6H'
    '3wNW-+DzfH@+SU)As^H^Y=J!+jj`4W8Lb&ZF*?mG0+L<kRImyRFO3msC=GEy{qUJ>U^w41IjlHRO<&!M2uQ-|6>UsN;e(<RHi}}<'
    'A4a^r4rgcW^=%%<Z%YO&%U+P|D^SPl&EjpgC`(9iMphwVp<is@^dgI%MUp)Vxu)d;271SzXKdX7*2h_T4d{aeV6Cl9^_;JN@k2G>'
    'Fm&}_4|Ha{u^5Dq^#{e&@ss2vv)mTnO1dU+C)Eyh92|vfA(}>D_0A&vAN5-gsz=|SPnXpNzJ93Li4ExP3insv?%s>fzx@0^eEIpG'
    'fBE^Je);*&#1}*B&vX_~E-XGZ@X6^1|K*E+{NnGv_<NusSH0RP!u$2b=P!$9*TLfy+bVZb*N--McwiB9(a{!eW=`|8&u*7J<KC$B'
    '{Aa_Z+eKesvPXWS7!cu&VuTT`z`ku>mAaI@yJ_`Zy}_Gt$Q5g`jrq3~Q9Ae%h@RWXx&M<Sq9=pQ*sK|v*53}|*`@CVQM<kPOpIMQ'
    'Jes%zm^PLrEE({&zWVm*^FLE_ugH&RI3MGIlJ?NfKR{VzXCVbDrf?kWaKaW{G7dx)QBvSgR`z^(qG~}E8D%mGzmICCnX>JDhVguV'
    'eDZ4%`;UjZP(V?`f1F1cK+Q!3q-Ed8(Lz!zy=;Q-y}V?5IN`C+RP*+M*FevU&-b2&?>`zpBfuoPs$bU2O()?3h`^!klTc3su63mW'
    'VkfCBSwSE_KxX4iWPpC^NqL`~u0X0}Q@~Gi9(rPm+0r>{92^AEFbSYC^h2g;o!V*g9^6JnXAd2<?k5DAENORJYWMQ#^B>r4Zb*f?'
    'RTB%@n3WJ%jHf^>{_NA8U9_y8$-}qL%Fe$!AVVoaLr=h61aAw|;@F5}11(FD@dPBYzNWlluhfAtZbfrx@&xrT>k!gL?;t~#;dAlO'
    '$V6e${anfE4l@5@3DSb3Z#Q})0qzjwSxg~0hTcj$I{zMttr&_UL}#_I4;49_VweFWqJmDeg*wrF@c(^qpu%PK{=+O<4Ehv)kB;=v'
    '%cYpBJjJKaKTxNC^#7=EZ&*Cd-VlwiIeQz?bi&5rqbuqvebXDRTwQvWV=|^}KL19LM8TN%`Eyyw;(tFWn%qC4kJz4;4j(CYG#Nt<'
    'y^g&rzc;*H`Blc6o&US;{2U1%d1j6v%ppweOI{^kr$cvH$RVBwx;a)vlQQxgJ5;$g=qR^A;hHb+Q1ZQ!vV3Sp<%8lnCsivb+-C*r'
    'd6xOpZHoT_az*vd3*SVhDs#>_eg4za5B^|pdGGXtj~bjblugk$!ob{KI*3tE4;+cirZTl}EpI^W>aMq>3Jw`M+IHFT!p~*evRcaz'
    ';q(W8x(EM1eg533YyD+%xt0$9=-++$5C0M7+u2`_U#lm}Y9t;Nkv0LKj0doNu(N99*>{NUKWB=u5@tXZ6c|?g8)?Vc{NWLW^_s>K'
    'lwrhixx(4EbO@qlb}h{g<W80q(X@(H>zrM?k;&DiIO?*_$%84)B(vMH!n9dRkGA(@N%c;aXw2$FI2QZe;cM{X^hZBZ>5@#$rH3%5'
    'mmbea<A3Qj_24N;sfREQ_<d;@kZuBF(&C@R+Z<it@GzkJ85;pe2o@-N|L`Qm%qE!OB%qXRX+L9t35y^J1f$bp`3m;p$dAJGkTDgc'
    'GSh&R)kIofBg?GgIE(kp6qhwhWJ;}y$_vTyBN^a@&7uR1ojHidL+H%YOTfS5TwJnZYn2!*oVO{A5>>ZUxLo2H6xp9#yY7Bnr4Vtc'
    'hg=dwWkBur5JA(8?qG7)Vv4<ljz1KO61Kke(HhEB0}b0(f|zZL<!+-*4#|T34LEvp{{Ukkh;T^bEbFFSU~)|qh1%<|O<MXE3Y~&Y'
    '>%Gxkp+kM0kYP1BNdGkzMOuj4X)^%1HNqov$4`Le4+r<sK{y^0PPmSssz1(>bP+JuDhx$V{3(O^ZE~5NN7~>nNqHUFZd)iCU7K`0'
    '-Kf~6IbSe`izxdKp;KlQj<+O)=6aeTP#BCa4Q4kqOez~X9K0Tg6X*5-s343+Jj9?bT7tHQxRn(O&xCyo^x={-UTsE4g($B?e=7vy'
    '97QmOO+rpH`cVhOZUiu9#1r*;A-8ci#t4Uq)}d9kp4&3_XJ(tMT~^I1Xw@7cIKL(N75g(H8$7Gz*$d~X?+@RP!$^D03HCGJpJ@`K'
    'A;VfXM5AA!e)QwfR-9SZcS<MO-mGy!aG$-@bP}*`{^pz8<mlI5jbacYDLOBlziA&g^{vM^Q`>wO-3(*chO%BazgJwX{vD?O-BRw#'
    'UhMB@d$NO<b0_D?4S$XV!49usJae-Xd;>XhkkcowruVa^YjZsS7j2^ZZn0e-t!@*3?C=nTs<c~+4$fPc;WfA<9&OJL(C?lMFhkrS'
    'baSvpnLDx!ELXs)qZ}++iI?WmA60Fd^$1-#VZ-PXR$ow;stEr=>OSIAMxtcxzXM~H`Eb*{JAS%4LfKEdI5~+KKcEhlVjpLF0Z2H|'
    '^KAWqz|`CB)xRaG$f*L68kxwg5~c)AC^?!z|HYqt%fS>?L`2Uvn;t>Y^ma|I4j19xJN?6-o<9Ex5^vtvEecCX(-9J2wuCJ!?9L7J'
    'uu5QE392vcP1s(uo8f45V?LR}^@yRz*U?K%+BGI2rHl!#TLPoe*OH*h6z+>UpA}k?GlJ4;AW>7C!l;9h6Rn(eH@oHT7T#BVIzabe'
    'ptgyu6%MXG%&j91TSEfTh5gei(_31+eMWt=Jz75YuwUK>B8tQUt#7ott$#a-C-|_Ba$YDmUaL5_>)H)ZcFn!{3{I#P8me8MZMr(2'
    '+z&OwF}xqr>$`VN`Tku}+`a>MabKhk{7sxm(ZadH@VUXQmPrn9=zU}*p^+5W2smRq$vm*QFSmNCD487Lu?)yBZFT;nkJjH9rY9J_'
    '2Xj5N=`nAC?6Asx)?b4ei*Vlqa|Dl=St&=ms<M1(j!{&Vc5@9VRZ>Brwt*Z0X#mNee%0~r>nJ3<re+@vq4kXedumPMmER7>l)XpH'
    'Jmd2Is|pBQ>&4P3&}mh&$f|sAE*!YpK}Do2=8<RdjW|wcHlyqegyP71*1|NQnNzL280c1B2U1?1e;rM?4i9yaqyLnVBj@YW=RdA3'
    '@$rY*>#AsGW-L}1icLQ{0bVyZnN9hLt0E=Vr01#6P*V)eLH9;gq|>$d33B6EYG2Wsp`<q72GMYEXqs&jWP!%pQ5aj4)?~`c)?6JR'
    'zbcHZ?DD=4vbFeag7W(lBNP`(l-_5fFDK=z%&?`Gc7wca`rGKA(@ziM<AU&Goen$L$xbZwR7D5Kgg0Q>)B4j>(FSd=Hi5h<g0Yw?'
    'tuQcIw<v}R{E1IXxMlf6S4<gG8T0ixmpIt|5g+a15wjz{Wc^6t3uFjN5-;)qni$o~J4~gVVxYqWx<1BW3s2RyiFNX$8CZiK4zb}B'
    '6Rv8R(SBy6v{n(<^E(Z?iBf)P)4_A|8w<GB&nn_tD*UXkD~H0e+~qP>JzO)X<7?233N6k+B$#{AUO}O=XBMLjdk}#dAh+zO_C^f*'
    '+zo+<xq+2YlN=~?>R$4AG`_472`Un&jC?XK#E$}{lz;4>WQi~-r-*io%{&?r5>u+j<eg1;75dk()?>*Hj#yfZH8V-1NdmI85k3lF'
    '?r3w|;&74t)1NuXrNf_^w>jFoi0VmKg48Y^-4__3mXqr2^KI)$JGd)r`!sSv1Tk`lnUy&Yr;HVS?VZkJQ(YXhi@JxF0)C?;UCCc`'
    'WpGRUND~iR#TB?X<pnjkdF@)AZn09!-Jq^6GTfcDh}AGz9dFY~McYkxR3+?H@BK>XpaTe(1B0p{)@Bj&Y$^;Fj#-79G$=CKLQF12'
    'X-PF*)<xFfNN0dE7ZzMv%8)JbxlSlhvo`yjw2)3*wodu%vOK6z$y@r#DlJW&X0}EVU!gjx);zdjjWV8Cp*C-EiB|H)PP2y#(Xr=|'
    'Jq>|&!`Ld&sA`;}C|NdWe=CH`7XG@OfXX^at(!uujsC5R!9gc|h7+JVyMDomGn^5ys)fh9I2u<f%PTPDwxVYjTcZX@!D++M3a4o!'
    '^0$Ha%F37qD527Ns&&p8r&2Iy1XQV->R{s0!6eA3Ev~lT=nnLC*W}uI+FE_wnJ|F{9H#~H(bkNkjrOS}NaY5A8?79gj0(Hhg*og;'
    '7Dh-bw3`bmnd{WCwW`o&qly|ht*cc>ot0V}1IJE=XYGtZYE>UifMy5dq3$+64)dHghN=#W!5kjhpmVRn$V)(wOE22mfVdV3c7e2&'
    '8F<Q8x6P1TNw;5Ttkn#+Eok1UP1xLe|5kc#7ckZh(^>#^Z-u|OQBSv#i3^lzVajZon7ARFb3tqz_9?CGv}^EDm-T!t%+uC9qlGE*'
    '!p1X=Mhf+2KJBbvz6rQZ8()Bu{a9OktOhJ@!01Zm^DRsqDvb~tu&G8tWsgGI?O}eZL`zR)RLZH5n*hHWv*u1eyk8Q6Y>Y}fi<*d0'
    'RjH!U<0*_d*h}6!uL4kNBaUg^ieYANO2!)?wfo~>Rq_WoAP6KZ!O%qbmiw1Lr4l~V+?70l(n{xWqmqfOQ%ILJUJG0yb@#2&I@QvX'
    '2Kl;5S?{(F>So_mG>B<O+0LYZcgP*?3$_*4&}w71yX8A+21{&L2c=Gx`nMLm>ZCBwAua6@NEZv%T~Uw&<SLZmPMup9#bG!9g){32'
    'TMGlVB3O;Kvj*&`2IX37F518xEj1Ts($%=&k_P=vqspVk0!*OQ7I=jNkgHJ@bkN{cD{$M1^c^%C6##8Bc-9WtD+82u8ju>yJ1@bX'
    'P0!xU$v2BIwYvIR`KACDU$m`jGb~g_nroF4Eg=>+)KCEqHfY|vXeb?6VbMmW8xGdiqQ<4P>82Rzj@CBosoe^Pvv`nnvi+&RLS2?T'
    'ZhZM}rB_U&1&u>-QH{ZtjFeiKlsM$;Cex<2mJW5Gej6QV9>?w!BcQBw?P|8%4i78aF6EK1Dn0B4A^$GN+6EgghtZr9)@;_tR%k#g'
    'tevV%(z?0=He;lfkmq?|6?r{uE!NirLsVLhENC8BfwZ*?aM1x1Sq$r1z<au=jyr=b*y4EK!bW8E1~GM}R&`!RE%bv`pi65jzUH7Q'
    'E#ToAooK;yXkm-C1)Nzb;M)qYwbop=(qC#ZT;u}5kUFENT2$oBUM!X7*bca}%7D7Pk4bwIlA35A=Lgy}+BkeeaFb5(eT8j7y?t?8'
    'oTbU(smcnp470dx9U1@>SLiYfyT<>l$Klzcm)*nUqZL6ui=pK($QyFbDSV>S8FEy|-AMJ-TUL-lD;z0j(}@n0TIRrcx;~7d2h!D)'
    'a+>LM9ugOB|3s<Ez-BOYeHpm?g;iRAY8C#4L_TY&$g9yfRw!-VV%-HX@ih{(LmI4zwCIrI-BBevNL6?1!1Fw<YtV&sQz^JKQFS`X'
    '2JyA6E~LdJT_;+!@$qPYTIx*{N*b>k&7+IOx6M&oNJ2SqqmEr|R@OOWki4wl#ss2GYTSa(Y+(gdvnILOrm#aOj3%{Yo%*>t(%G4?'
    'ONU0XN*SEfa+iVTE=Is-LV2uE2Ay=J8oFK}{9&tLhi>h0Ed<(1%~2ct<9s|5x<?VKkcm2IC>K`qx{$3455dyO3c;y-bt&H}y%t+L'
    ';#Dakb9i|prgR>f-{ydJT>$O|47E{p(b59tY;ka^Q0!_=z9T-{f^cf*xOx?6M?0vrg9%b&sMvZ#k9KZ0MKhmT#M5b3w5T?!&N#}U'
    '?YL+JwH^&EVIyw4qz+19H*#8K|KnCwcUKXg5mPVWXYCD$DvdE5P}CXp)|IG9Q8(TMHk?tX+zcXhx1Orit}X^LeD!Mn2EU9NC3v%`'
    'P6tD~l967uze07$vvSO-Hg<_MkfRe8YXcrsLW^A@Kh#^cyMX|wU0`=Ft;$$h-6EG&0fg<0R~L;kau&V*+3gQ2VSp}L=z2x*S=7xA'
    '{Hk4Kvr6T3``~654hFR_A*+RiTHB6Z1g6u)-s<f5&o>0SSqP3<2pp+Ca;SQ7BO|=t#V>74WJ~A5RX!)$)v3{OIWcybub5u)TgEde'
    'lOkqJr#EiwB8w)*zl6uDJNETN#q9#JKwSl&kme&<DeE`uIqTHAi#zW-lsX;L4b-dmI)r{`R-;wAD7223Q_XZ&slygyZd)pgyJekl'
    '#fUmT6R1|+Z{;<qIyDy+qrM)T?kw0e10stgE$9@zyq)r9ak;d;8qTR@Ypdt4QG#_)aF>xYmyn(Vq})N3yI^_sm`x>^*#_pSkK%W}'
    '&K5ZouxyiFMx8sWP>R4vC7@M<ljk5P2Q=47#oW@Wph`7!q0uGU0Jk+>R9(Od7iilZ;cNw>l=X0}agI6^tx`&Dr|^=#oU3VrLlfK;'
    'a;VWMHG3!+)~HI%c3Zx<jBn~RidFbkjU`T#6-P<6zp$>a!YZIrqg#WIo(W%U3$8hEO$+iUBS#kvEmYY7)B@5a0lJfWhg$~kig7gR'
    'u$!!$ntkxxTE#^YE4menCADt7$xw~vvN;+?n~-(wKsmQ<RHcn}3EQZF)|%DYE|qRAEZEjwY*D1p<?OexYg<cIX4eo;mi<m+OlKQ0'
    's7AP3n0T4wjqO3@t_CU#<2+|qY`4KZ+_-49?zodu+-+%c4)K2~EC>o}awpo}0piM8uGGVBtu*qr$>H2#I=bOci}``LW3>K~Bs+0n'
    'eQv1EZ4S^mgw|Q&FJBOJupp{d6Q8sV$oebeOVVVpQ2|(3rsxiv_y!x0mfjz3<N6}(!Rr0ghCT{gFrL7k3EYUso40o~L$&5dgJ8_G'
    '+?~f|pqX8PGbpvoR7nG=LWMk|A)<idWGtj3bE6(^8d?r%=s1eiIe@Aitt(O@)osGM3`-q0sB`lbQ_7eNk&fYf%y)p!69bnojx-#W'
    'QJr7oY0RTj7pm*374K?<@{5*#8+6~U0I*%uj}5x>mKh=(a#fAixtnTx!PL2D*5fZKaGlKxye(F-us$lMyl!oOa3*}HG9i0Ai>+$r'
    'qYK6BuFEbuIkeDFRB0m5J2|;SuiFZPtB%~<MOWXXJZ&cswNGeM6ard8CT+m28kEPOIH^-k)IkHK3}k0WGt>&<Xs^;}p(t@jZK{CH'
    'nv4{hqwZA084ZRSP5RUpVZJiQp|bm9qj`(Vy5X#Okh;d<Izzmg^GKiJjG5Uo-%J^IsDNy%GJ1E13+qiW%2-DZo^GqStyWT2VnAm#'
    'pKl!u<*Zt=I+cHg*wQXOmJ0%`N`}!2AgVPDX!a7UNRQEo@zg+&?M&odP(}sFTBl;HHR8A+L#OjlYg)ig12SG^SyyEhS8cc8$k%q^'
    '%GGw5-GVCE9MtEqSJ6mFt%UAY-?{<(g+l<HOH%W%2BPU?y}p>Tx)zD7um@^w%i;nmD@|Bx5zKBDoNW??pMzU$mBq<7#%bW(HUC{q'
    'AQp7aau{*d873|o+RusqHCjt7o=)#q1?}jB-<GW88cjH=yg!^Mb2&xA!s$@X0aLCAd=_)jSlG&<CbC#Z<f)Ajz=fexw1<hu5tZfn'
    '<5R5OQz?9vg3QEG%cx0(y09*wRQWj9o^_jdJ2#A^3L5_^h({5vDzOJ`VX0sDi7ZcC-ovVO(4p3jnr#%*Wkr80$)N%c$YBWQo!ru)'
    '+^!J6^SZ=3T|}!8vgho|&@Qce{mw1MuI+~GH9>bS5ugUPJDd5jO)c6g@av(^GicG9JcimR*;_@#aw1%9pr}d(dkwhR3Bzg7(_b{K'
    '-3<eFpxmvr`BiC3JD|X4i(X!*+wTr+*PvD14Ia)PTBxy-XpEBoO@|U{@xL?S3>9G}7xmRF0bAWLxQl}(>Mg$;QM7XnuhjtpsSLhy'
    '4v0q+(B36qR-3HQZE*W0l=Z8CW4<Qbr30+~jfQAkfPY78^eT_MOsQ6DZ}&A~J&WQx3nDmY!Dbr3my(5OS2V_9dh@FV&@@H<xJdk_'
    ')`;z_;Lc(|PP2*2xkEh;Bdha3e=4m2e*+7B4X{v~>?L0Xa+F~ijW(ud2bsz-cYgyvb%3ARnuoTv!up!vEJym>-{4&5j&ofshJ_f^'
    '8R4trSOE($Ck{vXNuXdy_+u4vE*+3nf@FMxap&Z!%F0|Mi1kfHSuO~Q`o>O2T?oGpd`B}Y-bn_mW;rS-Yvn2KXtz+II6sTgeFp~Z'
    'j6uTP(nYgROv~%Cmj7=pUNr08t7&_^F0^z_*DBE4SRXe6Yt2YnP90mN-|7M?)TugK<BKIlZUYsp)lk>#CToS&uOiv7EyA@nAZ#>g'
    'ZH`Io&@9%e@LYabZs4IYW2gnfw?ZS&62ti%Q=(R@O{z@jJAsxiq@<fGX(!b}NtNc(HFQF-@}abfC{+i2elxm%q2AJUs;zd06fLp5'
    'Mlr2yoYF?7t}twI;LL5Xrw+h?TYOyHhNfPFSuZm>_1I<kw3TGJfS2|eGH<zbGgVk_2mMwzD70GFa|Y9pR#rpj?8Vgv+g}8ptOWhP'
    'GBC1z=-+chC-Y`$XF?)tBN@0c%4++q3QV#-zHe)Qu*Np!j1~)3KJ{%J`s*#onv9^n!5HNQ!I70VRT`&sW0JKnqszpqUE;iRMkX&1'
    'X>`GZ-3+iQb91$@{_PM`wuPxvC(p6-#uP8wF3|x<es!4Pg5X|DbJ|}T^zLHf7}r97MI*XKATMX)?!@lCA+TIqfUGlu)eKlw+xlGy'
    '4z-Z`Qwy8LI+MpU0!&&1g?bi|2>qG02hQj+#h)vsVj%1ApD<M;zQXEJrMAkloTylh%CxDj0Af^tq^`YGR)n5;=hhLg#bf$bii<6*'
    '3W|C!cXVC1uF;`rI&azgj8?&JrAUQ9@6=i>#>Uj~?=AIHE@tRrb8@tn$eK|amr!54DQo1{3)1}8NRp1w9CfIM7D~>;-KQ>#PFZW%'
    'k|paRVRh0ocT%fYYZ=ZK%Wx6hye-l-Nbhc_^z6z8ms+Jx-`%8ys*jb{PTgON+qT9GYxR<Cw1DkY`;E>%bt;>$LBPxN`e)GzRf5B9'
    '^^i5laJ7QSt^ZvxA8&=W?d-k}t_)AzvKcv5OWlEov%3GCpCL&biyIw~(6&Kn2LH}4reKvY)-EJ+MY5Notl6w3IuEPxvn1ba<w4#I'
    '4HV5=>H)g;Mz9@hxI4jl=Lb@K1+IAYsna_c{51OXE#lzUh?cbg#i~Lkw95(J7UF6bZecM?nH;>eushtsK?JMNmjxsIeci$Q7Kqq)'
    'e(qssM_kU!?BU#eyE><gISVRtc5kk8cgJ!Vu>I<~Qq?5MSqv#@8%@6jqOusu(P$?88-Jr3v+-6iNtIVntyOb(xWj@qe(Akr?8}?3'
    '!SzVk(QXiiRZm((GD4|x5U6;R5A(+EGxUt6L;2j5E{-$j8-=VO{I|5NUWiM&uxv#xy>>2x(N-`mU;_)}F#65BH-w9;8rwNoyR?ok'
    '*N!i(5KXGgzT3ENRIZHcvTDD`#U*qItF=nLCPB`1bZRxP^`g%CrjBVTyB9#9wgKB}Z=?lOC}*{{uCa`*^<HWrio4Fc3r}-qhPJXu'
    '<b>)j%8n|t$TnbBEoxSS_%&oQz7ROj1#LPY?FEJIW;I49DDA?t!8OZp3*>QeYWW)Q@g~%(4l(Pdfp%*=OfIpK`A4IdP`gyR=WH~-'
    'h(OtpK%zM+O_h40N)ukA)Ni5OK3}swr@2Kn2-XZCRNzw0U`jVNivwUh9|QQd&_@@1%jwWo5i7Au5#%spXo}ogg@|{A_*|9`4YnTV'
    'rE+Y9?pi0IENUiOs|71;u{t?ow9zWHQW|v+BUEn_w@3)iPWC2F3%VNky}}x8QCRC-@TfE8dus(6E#PKUpZ2LX=JDdddXv>g74B1q'
    'lb4On77uk(wh(K9E|pEPo4jw@Vn1D>o{H3lMT4!c+JmMRnrQ>URJ*N|fso&Xjw`|>jT-opxkCvGskeVv96vd)cya|pi?7bIx6(4B'
    '5##CR+H$50tSyYKzA0eRMPNk>hnTAclPUtxoqxQ!uh@O38s}<{WL<<e4`La?5VsowNtxF8HTB?ONg<KPIv&>EQ8l<o(KLf~hYu^I'
    'ur5`dG0fRwNXNtSXzHe_NGm!8c`FX^p&Qw#sq<@@qN=1z4t>v=rsHc^?_w8fmVPbU(GTl->U1!BScL}GG+4%ss%O`(@?kSl)vluY'
    '&OEF`u`XZ>UlfLVe!Iyb+PF4D$36Y9U9skESH*|qzHBqjiZXIAEZj&xSx|be{=A^&(FI$>JncWQN>_uSQlLR!E2T=LRGv2g=k8K<'
    'W!x~Zlxcy<wkoM%-rOe2n1V)8x1kXW{B2zlF_8N1Waa@)=hJ!bxeN+wD|%RGSJ3#S=4oXDihM18uZujaVsho%8b%kZaen%+8N#Ul'
    'wxF=cFU{A+15^XXGFP_YMfsL)uO&6roqgk#tXs}jOPB52Xn3H9S!qtvR6uZI>`8Sc537+jXZ@AXXMHo(tvu{t3n4vnLYnffor<om'
    'u%%s+Aj>)3=ff5XU8%mL$CT$K+YxzQi?dhtrCOOQwK^nSeDmzt{}0Zyz=wJZ0ss'
)

if __name__ == "__main__":
    main(PAYLOAD, metrics, Counts, CUTS)
