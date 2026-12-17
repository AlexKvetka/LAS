# Manuscript-only scientific review — prototype specialized reviewer configuration

**AI identity:** OpenAI Codex (GPT-6), with one independent Codex reproducibility/operational-evidence specialist. This is a **prototype specialized reviewer configuration**, **not a deployed LAS system**.

**Frozen input:** `article_v1_manuscript_only.pdf`, 16 physical PDF pages; SHA-256 `5d1ff5234c8be822bea57658fd964a014f217467bbb42b3ec424620f9917922a`.

**Method:** I verified the hash and read the supplied PDF's extracted text, focusing independently on study design, inference, and claims. A separately spawned specialist read only the same PDF and wrote `system_repro_specialist.md` before I read that report. I then synthesized the two reviews. Neither reviewer browsed, inspected linked artefacts or external reports, or ran the described software. Page numbers below refer to physical pages of the supplied PDF. “Demonstrated” means supported by manuscript text, not independently verified in external materials.

## Overall assessment

The article offers a clear, practical process and illustrates that certificates can be produced in several settings. Its 25-case account is useful as a feasibility demonstration. The evidence does not establish a general success rate, a causal improvement in executability, or the reliability and editorial cost of routine adoption. The strongest revision would make the claims correspond to the selected cases and report all attempted checks and their dispositions.

## Issues

### S01 — Improvement claim exceeds the observational design
- **PDF page/section:** p. 1, Abstract; pp. 7–8, Implementation/Register; p. 13, Conclusions.
- **Category:** logic
- **Severity:** major
- **Evidence:** The abstract says collaborative review can “effectively improve executability,” and the conclusion says CODECHECKs increase transparency and can build trust. The article describes 25 completed checks without a baseline, comparison group, before/after outcome measure, or a systematic record of which author changes the checks caused. Producing certificates establishes feasibility, but improvement attributable to CODECHECK is not identified by this design.
- **Suggested fix:** Separate demonstrated feasibility from hypothesized effects. Record initial execution status, requested revisions, final execution status, and comparable cases without a check if claiming causal improvement; reserve trust and quality effects for later evaluation.
- **Status:** demonstrated
- **Origin:** study-design specialist (main reviewer).

### S02 — The success denominator and case-selection process are missing
- **PDF page/section:** pp. 7–8, Implementation/Register and Table 1; p. 12, “How are failures during checks handled?”
- **Category:** experiment
- **Severity:** major
- **Evidence:** The 25 entries are completed certificates, while the article says all case studies were successful and no failed-check process exists. It provides no count of checks solicited, started, abandoned, withdrawn, or unresolved. A reader cannot infer a completion or success probability from the register.
- **Suggested fix:** Add a case-flow table with selection criteria, all attempts, initial and final outcomes, revisions, and withdrawals; report rates only with a defined denominator.
- **Status:** demonstrated
- **Origin:** both specialists (independently identified; specialist R01 and R06 consolidated).

### S03 — Different kinds of checks are pooled as “25 reproductions”
- **PDF page/section:** p. 1, Abstract; pp. 7–8, Implementation and Table 1.
- **Category:** semantics
- **Severity:** major
- **Evidence:** Table 1 combines submitted-work checks, project-member demonstrations using code written for this project (2020-002–004), checks of independent reimplementations (2020-005–007), and AGILE reports. These differ in independence, original-code access, and publication stage. The single count obscures what the demonstration actually covers.
- **Suggested fix:** Stratify the 25 cases by code provenance, relation of checker to project/authors, publication stage, and workflow type. State which strata support each claim.
- **Status:** demonstrated
- **Origin:** reproducibility specialist (R02), accepted by main reviewer.

### S04 — “Reproducible” and “pass” have an unstable threshold
- **PDF page/section:** p. 3, Introduction; p. 4, Steps 3–4; p. 7, principle 4; p. 13, “What does it mean for a figure to be reproducible?”
- **Category:** semantics
- **Severity:** major
- **Evidence:** The article variously describes reproducing some or all paper results, validating workflow outputs, and a pass where code runs and generates the claimed files even if results differ. It explicitly leaves visible differences to checker judgement. Those are defensible levels of checking, but the same certificate/badge can represent materially different levels without a stated minimum or comparison rule.
- **Suggested fix:** Define levels such as execution, output presence, and substantive output agreement; require each certificate to identify checked claims, comparison criterion, differences, and unresolved deviations. Match any badge wording to the recorded level.
- **Status:** demonstrated
- **Origin:** both specialists (main semantic analysis and specialist R03).

### S05 — Version linkage across collaborative revisions is unclear
- **PDF page/section:** p. 4, Steps 3–5; p. 9, certificate metadata; p. 13, rechecking after manuscript revision.
- **Category:** reproducibility
- **Severity:** major
- **Evidence:** Authors can revise code and instructions during the check, and the article acknowledges later manuscript changes may require rechecking. It describes links to code/data and metadata, but does not specify a mandatory immutable linkage among the article version, exact final code/data/environment, checker changes, and certificate. This is a reporting requirement question, not proof that any existing certificate lacks such links.
- **Suggested fix:** Specify required version identifiers and final execution commands in each certificate, plus a rule for when a revised manuscript needs a new check.
- **Status:** question
- **Origin:** reproducibility specialist (R04); main reviewer narrowed the claim to a missing stated requirement.

### S06 — Editorial time and resource estimates are insufficiently measured
- **PDF page/section:** p. 5, Variations/turnaround; p. 9, example certificate; p. 12, compute-cost limitation.
- **Category:** experiment
- **Severity:** major
- **Evidence:** A “generally” 2–5 hour check is reported without a per-case distribution or measurement method; it excludes computation time, which can take days, and the example ran about 17 hours. Active labour alone cannot establish editorial turnaround or total resource needs.
- **Suggested fix:** Report per-attempt active hours, elapsed time, computation time/cost, author response time, and outliers, stratified by check type.
- **Status:** demonstrated
- **Origin:** reproducibility specialist (R05), accepted by main reviewer.

### S07 — Claims about one checker and broad adoption are prospective
- **PDF page/section:** p. 6, “Who does the CODECHECK?”; pp. 12–13, limitations and future adoption.
- **Category:** assumptions
- **Severity:** minor
- **Evidence:** The text says one codechecker is sufficient because the task is mostly factual and says all research types can adopt the principles. No inter-checker agreement study or systematic adoption study is reported. The manuscript itself notes a second opinion may be needed when publication depends on the check, and constraints from proprietary tools and sensitive data.
- **Suggested fix:** Present sufficiency and broad adoption as design hypotheses; pilot duplicate checks and document adoption failures across distinct settings before generalizing.
- **Status:** demonstrated
- **Origin:** study-design specialist (main reviewer).

### S08 — An absent certificate and a present badge need clearer interpretation
- **PDF page/section:** p. 4, Step 5; p. 12, failed-check handling; p. 14, badge wording.
- **Category:** exposition
- **Severity:** major
- **Evidence:** The article proposes withholding interim unsuccessful efforts from public view and describes a badge that says “code works.” A missing certificate can therefore mean no attempt, an ongoing attempt, or unresolved failure; a present badge may cover only selected outputs and may not imply public rerunnability where software or data are restricted.
- **Suggested fix:** Publish aggregate attempt/disposition counts without identifying sensitive failures, and make each certificate/badge expose scope and access restrictions in plain language.
- **Status:** demonstrated
- **Origin:** both specialists (specialist R06–R07 and main interpretation).

## Strengths

- The six-step workflow and five principles give editors, authors, and checkers a concrete starting point (pp. 3–7).
- Public certificates, output files, execution notes, metadata, and a worked certificate example support inspection of individual checks (pp. 9–10).
- The authors explicitly distinguish computational verification from scientific validation and discuss stochastic output, compute cost, proprietary software, and the risk of a binary badge (pp. 4, 11–14).

## Synthesis and limits

The two specialists agree on the missing denominator, heterogeneous case types, and variable meaning of a successful check. There is no substantive disagreement. The main reviewer treats the unclear version linkage (S05) as a **question** because the manuscript mentions certificate metadata and links but does not establish the required version rule; the external certificates were outside the frozen input. Likewise, the review does not assert that any of the 25 reported executions failed, that repositories are unavailable, or that CODECHECK has no benefit. Those matters require evidence outside this manuscript-only assessment.
