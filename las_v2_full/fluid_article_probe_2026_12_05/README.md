# Independent fluid-article coverage and retrieval probe

## Question

Does full-corpus ranking recover PhysLib declarations needed to formalize four
claims from [Alemi Ardakani, *An alternative view on the Bateman–Luke variational
principle*](https://arxiv.org/html/1904.08174)? The claims concern potential flow,
moving-frame Bernoulli, free-surface boundary conditions, and the action principle.

## Method

- `claims.json` and its SHA-256 seal were written before declaration inspection or
  ranking. The arXiv ID was checked against local project data. This is a
  development article selected for a domain contrast, not a random sample or
  sealed test article.
- PhysLib source files were inspected to adjudicate partial anchors and missing
  roles. `adjudication.json` was sealed before running `eval.py`.
- `eval.py` applies the existing `RichBM25` to all 12,693 nonconstructor PhysLib
  declarations at commit `89365c8` and records ranks of the premarked anchors.
  Unscored declarations are appended to make the ranking exhaustive. Run with
  `python3 eval.py` from this directory.

## Results

| Article claim | PhysLib coverage judgment | Ranks of partial anchors |
|---|---|---|
| Potential flow field | Partial: continuity and incompressibility, but no identified velocity potential or harmonic-potential equation | 2, 5 |
| Body-frame Bernoulli | Partial: generic Bernoulli and Euler definitions, but no identified moving-frame pressure equation | 42, 1042 |
| Free-surface conditions | No matching formalization found in source search, provisional | — |
| Bateman–Luke variation | No matching formalization found in source search, provisional | — |

**This is not a 0/4 retrieval recall result.** None of the four full claims has
confirmed complete coverage, so there is no positive full-claim denominator here.
The two partial claims show that retrieval can locate some relevant pieces. For
Bernoulli, top ranks mostly go to rotating-frame mechanics while the generic
fluid Bernoulli definition is rank 42; the two concepts occur separately in the
corpus. The labelled anchors are incomplete relevance judgments, so these data
also do not support NDCG or a general recall estimate.

## Interpretation and next experiment

Full-corpus search ensures recall 1 only for *included known declarations*, not
for claims absent from the formalized library. Separate a source-audited
**coverage gate** from ranking quality. Next, choose articles and claims before
looking at PhysLib, stratify by domain, adjudicate every required semantic role
against source declarations, and freeze the qrels before measuring recall@k.
Start with claims confirmed fully covered. For the Bernoulli failure, test a
role-aware ranking or coverage assembly method against whole-query BM25 on a
development split; do not optimize on the sealed test.

## Sources and limits

- [Article text](https://arxiv.org/html/1904.08174), especially sections 2–3.
- PhysLib source: `external/physkg_v3/physlib/Physlib/FluidDynamics/FluidFlow/`
  and `external/physkg_v3/physlib/Physlib/FluidDynamics/ThermodynamicCauchyFlow/Bernoulli.lean`.
- [BEIR qrels format](https://github.com/beir-cellar/beir/wiki/Load-your-custom-dataset)
  separates corpus, queries, and relevance judgments; the same separation is
  used here without a new package dependency.
- [TREC 2024 overview](https://trec.nist.gov/pubs/trec33/papers/overview_33.pdf)
  discusses pooling and incomplete judgments. A missing source match here is a
  provisional negative, not a proof of nonexistence.

TODO: extend source audit to all aliases and imported Mathlib declarations if
the scope expands beyond PhysLib. Open question: which article domains have
enough confirmed complete claims to benchmark end-to-end formalization?
