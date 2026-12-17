# Preliminary issue comparison: CODECHECK v1

**Status:** descriptive feasibility pilot, 6 December 2026. This is not a controlled performance result or a topical LAS/physics evaluation.

**Frozen source:** 16-page manuscript-only PDF, SHA-256 `5d1ff5234c8be822bea57658fd964a014f217467bbb42b3ec424620f9917922a`. The full publisher PDF contains human reviews after page 16 and was excluded from clean A/B input. Human comparison uses Sarah Gibson's and Nicolas P. Rougier's public reports to **v1** only. The earlier B probe on the full PDF is excluded.

**A:** prototype specialized reviewer: study-design reviewer plus independent reproducibility specialist, synthesized in `system_clean_blind_review.md` (8 issues). **B:** standalone Codex, `codex_clean_blind_review.md` (8 issues). **C:** two actual human reviewers, coded independently in `human_issue_codes_preliminary.md` and `human_issue_codes_second.md` before the model outputs were exposed to the main coder. The second coder found one additional Rougier unit, `R-adoption`, which is a forecast already acknowledged by the manuscript, not a demonstrated defect. A and B use related model technology and had unequal workflow and unrecorded comparable budgets.

## Human-to-model issue crosswalk

`Same` means the same substantive concern appears explicitly; `adjacent` means related but narrower/different; `absent` means no clear counterpart. These labels are preliminary coding decisions, **not** an expert validity judgment. Codes refer to `human_issue_codes_second.md` and the clean model reviews.

| Human unit | A | B | Preliminary reading |
| --- | --- | --- | --- |
| G-impact | S01 adjacent | CC-01 adjacent | Models question causal improvement; Gibson asks for observed downstream transparency/reuse and feedback. |
| R-ACM | absent | absent | Neither compares the named ACM artifact review/badging procedure. |
| R-incentive | S07 adjacent | CC-04 adjacent | A notes adoption evidence; B questions labour estimate. Neither directly tests recruiting enough qualified reviewers. |
| R-hardware | absent | absent | Neither asks for an advance hardware requirement inventory or checker matching. |
| R-failure | S08 same; S02 adjacent | CC-06 same; CC-01 adjacent | Both ask how unresolved checks are handled; denominator concerns are related but different. |
| R-cost | S06 adjacent | CC-04 adjacent | Models discuss resource/time measurement, not who pays for compute and licences. |
| R-environment | S05 adjacent | CC-07 adjacent | Both request exact version/environment linkage; Rougier specifically asks whether full runtime dependencies survive. |
| R-editorial | S08 adjacent | CC-06 adjacent | Failure handling is raised, but neither specifies editorial accept/reject/delay policy after failed checking. |
| R-JOSS | absent | absent | Neither asks whether the JOSS process shaped the proposed procedure. |
| R-revalidation | S05 adjacent | CC-07 adjacent | Models ask when a changed manuscript invalidates a certificate; human asks for later on-demand reruns against newer platforms. |
| R-enforcement | absent | absent | Neither proposes how editors would enforce a journal policy. |
| R-time | S05 adjacent; S08 adjacent | CC-07 adjacent; CC-08 adjacent | Model provenance/badge concerns overlap, but neither explicitly requests a timestamp **on the badge**. |
| R-base-environment | absent | absent | Shared domain environment is a proposed extension, not an error. |
| R-adoption | S07 adjacent | absent | Forecast of journal uptake, already identified by the paper as uncertain. |

## Model findings without a clear human counterpart

Both model branches identify the pooled 25 heterogeneous checks (S03/CC-02), inconsistent success threshold (S04/CC-03), and the gap between feasibility and an improvement claim (S01/CC-01). Their overlap is descriptive; it does not validate either finding. A also isolates the missing denominator (S02), while B includes it in CC-01. The authors' responses and supplementary certificates were outside the frozen input; no claim is made that those materials fail to address a concern.

**Interpretation:** The pilot demonstrates that the proposed three-way comparison can preserve version and blinding, and that issue-level matching is stricter than counting broad topics. It does **not** estimate precision, recall, superiority, or validity of the models. A proper LAS evaluation still needs a frozen LAS manuscript, recorded comparable budgets, actual subject-matter human reviewers, independent issue adjudication, and verification of external artefacts when relevant. Public older reviews also carry an unmeasurable training-data exposure risk.

Source: [CODECHECK v1 with open peer reviews](https://f1000research.com/articles/10-253/v1).
