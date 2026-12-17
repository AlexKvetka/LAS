#!/usr/bin/env python3
"""LAS-036: leakage-free theorem retrieval from docstring queries.

The candidate index contains only declaration names and Lean types. The source
JSONL is screened by module before any docstring is used. No index is persisted.

  python3 tools/las_search2.py evaluate [--backend auto|model|tfidf] [--n-per-library 1000]
  python3 tools/las_search2.py search 'natural-language statement' [--backend tfidf]
"""
import argparse
import collections
import gzip
import json
import math
import random
import re
from pathlib import Path

ROOT = Path('/home/[user]/claude_2course_magistry')
DATASET = ROOT / 'thesis/agent_formalized_tasks/las_v2/dataset/pairs_docstring.jsonl.gz'
MODEL_NAME = 'paraphrase-multilingual-MiniLM-L12-v2'  # tools/thesis_search.py
LEANDOJO_MODEL_NAME = 'kaiyuy/leandojo-lean4-retriever-byt5-small'  # ByT5 encoder,
# chosen by the ReProver/LeanDojo authors (arXiv:2306.15626) specifically because a
# normal pretrained tokenizer chokes on Lean's Unicode math symbols — exactly the gap
# that made the generic MiniLM backend lose to plain BM25 on this corpus (LAS-049).
LEANDOJO_LOCAL_DIR = Path.home() / '.cache/leandojo_local_model'  # huggingface_hub's own
# resumable downloader hung indefinitely on this network (LAS-049, 2026-11-20) — files
# were fetched manually via plain `curl -C -` and placed here; prefer this local copy.
EXCLUDED = ('twohdm', 'anomaly', 'quantuminfo', 'resourcetheory',
            'elliptic', 'hohmann', 'standardmodel')
SEED = 36

_leandojo_cache = {}


def encode_leandojo(texts, batch_size=32, device=None):
    """Mean-pooled, L2-normalized ByT5 encoder embeddings — same recipe as the
    ReProver README (AutoModelForTextEncoding + attention-mask mean pooling)."""
    import torch
    if 'model' not in _leandojo_cache:
        from transformers import AutoTokenizer, AutoModelForTextEncoding
        dev = device or ('cuda' if torch.cuda.is_available() else 'cpu')
        source = str(LEANDOJO_LOCAL_DIR) if (LEANDOJO_LOCAL_DIR / 'model.safetensors').exists() \
            else LEANDOJO_MODEL_NAME
        tok = AutoTokenizer.from_pretrained(source)
        model = AutoModelForTextEncoding.from_pretrained(source).to(dev).eval()
        _leandojo_cache['tok'], _leandojo_cache['model'], _leandojo_cache['device'] = tok, model, dev
    tok, model, dev = _leandojo_cache['tok'], _leandojo_cache['model'], _leandojo_cache['device']
    import numpy as np
    out = []
    with torch.no_grad():
        for start in range(0, len(texts), batch_size):
            batch = texts[start:start + batch_size]
            enc = tok(batch, padding=True, truncation=True, max_length=512, return_tensors='pt').to(dev)
            hidden = model(**enc).last_hidden_state  # (B, T, H)
            mask = enc['attention_mask'].unsqueeze(-1).float()
            pooled = (hidden * mask).sum(1) / mask.sum(1).clamp(min=1e-9)
            pooled = torch.nn.functional.normalize(pooled, dim=-1)
            out.append(pooled.cpu().numpy())
    return np.concatenate(out, axis=0)


def allowed_module(module):
    m = (module or '').lower()
    return bool(m) and not any(x in m for x in EXCLUDED) and 'sealed_' not in m


def tokenize(value):
    value = re.sub(r'([a-z0-9])([A-Z])', r'\1 \2', value or '')
    return [t for t in re.split(r'[^A-Za-z0-9Ͱ-Ͽ∀-⋿]+', value.lower()) if len(t) > 1 or t in ('φ', 'ψ')]


def load_pairs(path=DATASET):
    rows = []
    with gzip.open(path, 'rt', encoding='utf-8') as stream:
        for line in stream:
            row = json.loads(line)
            if not allowed_module(row.get('module')):  # before touching query text
                continue
            if row.get('kind') != 'theorem' or row.get('library') not in ('Mathlib', 'PhysLib'):
                continue
            if not row.get('name') or not row.get('nl') or not row.get('lean_type'):
                continue
            rows.append({k: row[k] for k in ('name', 'nl', 'lean_type', 'module', 'library')})
    names = [r['name'] for r in rows]
    if len(names) != len(set(names)):
        raise ValueError('Ambiguous target names in candidate corpus')
    return rows


class BM25:
    """Same name(3)+type(1) token weights and BM25 constants as las_search.py."""
    def __init__(self, rows):
        self.postings = collections.defaultdict(list)
        self.lengths = []
        self.size = len(rows)
        for i, row in enumerate(rows):
            counts = collections.Counter(tokenize(row['name']))
            counts = collections.Counter({t: n * 3 for t, n in counts.items()})
            counts.update(tokenize(row['lean_type']))
            self.lengths.append(sum(counts.values()))
            for token, count in counts.items():
                self.postings[token].append((i, count))
        self.avg = sum(self.lengths) / max(self.size, 1)

    def rank(self, query, k=100):
        scores = collections.defaultdict(float)
        for token in set(tokenize(query)):
            posting = self.postings.get(token, ())
            if not posting:
                continue
            idf = math.log(1 + (self.size - len(posting) + .5) / (len(posting) + .5))
            for i, count in posting:
                scores[i] += idf * count * 2.5 / (count + 1.5 * (.25 + .75 * self.lengths[i] / self.avg))
        return sorted(scores, key=lambda i: (-scores[i], i))[:k]


def candidate_text(row):
    return row['name'].replace('.', ' ') + ' ' + row['lean_type']


class Semantic:
    def __init__(self, rows, backend='auto', precomputed_matrix=None):
        """precomputed_matrix: reuse an already-computed corpus embedding matrix (e.g. the
        one las_concepts.py built on Kaggle) instead of re-encoding all `rows` locally on
        CPU — this is the exact re-encoding cost that used to make every call heat the CPU."""
        import numpy as np
        self.np = np
        self.texts = [candidate_text(row) for row in rows]
        self.backend = backend
        if backend == 'auto':
            cache = Path.home() / '.cache/huggingface/hub' / ('models--sentence-transformers--' + MODEL_NAME)
            backend = 'model' if cache.is_dir() else 'tfidf'
        self.backend = backend
        if backend in ('model', 'leandojo'):
            if backend == 'leandojo':
                self.model = None  # loaded lazily in encode_leandojo() — heavy, only needed for queries
            else:
                from sentence_transformers import SentenceTransformer
                self.model = SentenceTransformer(MODEL_NAME, device='cpu', local_files_only=True)
            if precomputed_matrix is not None:
                if len(precomputed_matrix) != len(rows):
                    raise ValueError(
                        f'precomputed_matrix has {len(precomputed_matrix)} rows, expected {len(rows)} '
                        '— corpus must match exactly, or re-encoding would silently misalign')
                self.matrix = precomputed_matrix
            elif backend == 'leandojo':
                self.matrix = encode_leandojo(self.texts)
            else:
                self.matrix = self.model.encode(self.texts, batch_size=64,
                    show_progress_bar=False, normalize_embeddings=True, convert_to_numpy=True)
        elif backend == 'tfidf':
            from sklearn.feature_extraction.text import TfidfVectorizer
            self.vectorizer = TfidfVectorizer(tokenizer=tokenize, token_pattern=None,
                                              lowercase=False, sublinear_tf=True, norm='l2')
            self.matrix = self.vectorizer.fit_transform(self.texts)
        else:
            raise ValueError(f'Unknown backend: {backend}')

    def rank_many(self, queries, k=100, batch_size=64):
        import numpy as np
        for start in range(0, len(queries), batch_size):
            batch = queries[start:start + batch_size]
            if self.backend == 'leandojo':
                q = encode_leandojo(batch)
                scores = q @ self.matrix.T
            elif self.backend == 'model':
                q = self.model.encode(batch, batch_size=batch_size,
                    show_progress_bar=False, normalize_embeddings=True, convert_to_numpy=True)
                scores = q @ self.matrix.T
            else:
                q = self.vectorizer.transform(batch)
                scores = (q @ self.matrix.T).toarray()
            for vector in scores:
                if not np.any(vector):
                    yield []
                    continue
                candidates = np.argpartition(-vector, min(k, len(vector)) - 1)[:k]
                yield sorted((int(i) for i in candidates), key=lambda i: (-vector[i], i))


def fuse(*rankings, k=20, rrf_k=60):
    scores = collections.defaultdict(float)
    for ranking in rankings:
        for rank, i in enumerate(ranking, 1):
            scores[i] += 1 / (rrf_k + rank)
    return sorted(scores, key=lambda i: (-scores[i], i))[:k]


def metrics(ranks):
    n = len(ranks)
    return {f'recall@{k}': round(sum(r is not None and r <= k for r in ranks) / n, 4)
            for k in (1, 5, 20)} | {
        'MRR@20': round(sum(1 / r for r in ranks if r is not None and r <= 20) / n, 4)}


def evaluate(rows, backend='auto', n_per_library=1000, seed=SEED, with_concepts=False):
    if n_per_library < 1:
        raise ValueError('n_per_library must be positive')
    rng = random.Random(seed)
    selected = []
    for library in ('Mathlib', 'PhysLib'):
        ids = [i for i, row in enumerate(rows) if row['library'] == library]
        if len(ids) < n_per_library:
            raise ValueError(f'{library}: only {len(ids)} queries available')
        selected.extend(rng.sample(ids, n_per_library))
    bm25 = BM25(rows)
    concepts = qvecs = precomputed_matrix = None
    if with_concepts:
        # The concept index's matrix was built on Kaggle by las_concepts.py via this exact
        # Semantic class — reuse it here too, so `evaluate --with-concepts --backend model`
        # NEVER re-encodes the 33k+ corpus locally (that re-encoding was the original CPU-
        # heating bug). Only requirement: the concept index's backend must match --backend,
        # checked below, otherwise the two vector spaces wouldn't be comparable.
        from las_concepts import load_index, load_matrix, load_meta
        meta = load_meta()
        resolved_backend = backend
        if resolved_backend == 'auto':
            cache = Path.home() / '.cache/huggingface/hub' / ('models--sentence-transformers--' + MODEL_NAME)
            resolved_backend = 'model' if cache.is_dir() else 'tfidf'
        if meta['backend'] != resolved_backend:
            raise ValueError(
                f"concept index backend ({meta['backend']!r}) != --backend ({resolved_backend!r}, "
                f'resolved from {backend!r}) — rebuild `las_concepts.py build --backend <same>` '
                'first, comparison would be invalid')
        concepts = load_index()
        precomputed_matrix = load_matrix()
    semantic = Semantic(rows, backend, precomputed_matrix)
    methods = ['bm25', 'hybrid'] + (['hybrid+concepts'] if with_concepts else [])
    ranks = {library: {method: [] for method in methods} for library in ('Mathlib', 'PhysLib')}
    queries = [rows[i]['nl'] for i in selected]

    if with_concepts:
        if semantic.backend == 'model':
            qvecs = semantic.model.encode(queries, batch_size=64, show_progress_bar=False,
                normalize_embeddings=True, convert_to_numpy=True)
        else:
            qvecs = semantic.vectorizer.transform(queries).toarray()

    from las_concepts import expand_query
    for pos, (target, sem) in enumerate(zip(selected, semantic.rank_many(queries, k=100))):
        bm = bm25.rank(rows[target]['nl'], k=100)
        results = {'bm25': bm[:20], 'hybrid': fuse(bm, sem, k=20)}
        if with_concepts:
            concept_cands = expand_query(qvecs[pos], rows, concepts, semantic.matrix,
                                          concept_k=5, decl_k=100)
            results['hybrid+concepts'] = fuse(bm, sem, concept_cands, k=20)
        library = rows[target]['library']
        for method, result in results.items():
            ranks[library][method].append(result.index(target) + 1 if target in result else None)
    combined = {method: ranks['Mathlib'][method] + ranks['PhysLib'][method] for method in methods}
    return {'seed': seed, 'corpus_theorems': len(rows), 'n_per_library': n_per_library,
            'semantic_backend': semantic.backend, 'with_concepts': with_concepts,
            'metrics': {library: {method: metrics(values) for method, values in result.items()}
                        for library, result in {**ranks, 'all': combined}.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    ev = sub.add_parser('evaluate')
    ev.add_argument('--dataset', type=Path, default=DATASET)
    ev.add_argument('--backend', choices=('auto', 'model', 'tfidf', 'leandojo'), default='auto')
    ev.add_argument('--n-per-library', type=int, default=1000)
    ev.add_argument('--seed', type=int, default=SEED)
    ev.add_argument('--with-concepts', action='store_true',
                     help='add a CRAMF-style concept-expansion channel (needs las_concepts.py build first)')
    search = sub.add_parser('search')
    search.add_argument('query')
    search.add_argument('--dataset', type=Path, default=DATASET)
    search.add_argument('--backend', choices=('auto', 'model', 'tfidf', 'leandojo'), default='auto')
    search.add_argument('--k', type=int, default=8)
    args = parser.parse_args()
    rows = load_pairs(args.dataset)
    if args.command == 'evaluate':
        print(json.dumps(evaluate(rows, args.backend, args.n_per_library, args.seed,
                                   args.with_concepts),
                         ensure_ascii=False, indent=2))
    else:
        bm = BM25(rows).rank(args.query, 100)
        sem = next(Semantic(rows, args.backend).rank_many([args.query], 100))
        print(json.dumps([{'name': rows[i]['name'], 'module': rows[i]['module'],
                           'lean_type': rows[i]['lean_type']}
                          for i in fuse(bm, sem, args.k)], ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
