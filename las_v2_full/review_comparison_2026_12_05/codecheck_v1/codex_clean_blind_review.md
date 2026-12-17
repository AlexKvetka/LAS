# Blind scientific review: CODECHECK, version 1

**Reviewer:** OpenAI Codex, an AI reviewer (GPT-6 family; exact serving variant not exposed to this reviewer).  
**Source and scope:** Only `article_v1_manuscript_only.pdf` was examined. SHA-256: `5d1ff5234c8be822bea57658fd964a014f217467bbb42b3ec424620f9917922a`. No external links, certificates, code, data, appendices, prior reviews, or other project files were checked.  
**Method:** Standalone general scientific reading of the 16 PDF pages, checking the relationship between the proposed procedure, its definitions, the 25-case register, and the conclusions. Page numbers below are the printed article pages. `Demonstrated` means directly visible in this PDF; `question` identifies a claim whose support or intended meaning needs clarification; `unknown` marks something the PDF alone cannot establish.

## Overall assessment

The article gives a practical, unusually transparent account of how an independent person can execute a paper's computational workflow and issue a citable certificate. Its six-step process, explicit role boundary between codechecker and scientific peer reviewer, and discussion of timing, openness, incentives, sensitive data, compute cost, and failure handling are valuable. The 25 listed cases support feasibility in selected settings. The manuscript should make the scope of that evidence and the meaning of a successful check more precise before drawing broader conclusions about improved reproducibility or trust.

## Issues

### CC-01

- **Location:** pp. 1, 3, 7–8, 13; Abstract, Introduction, Implementation, Conclusions.
- **Category / severity / status:** experiment / major / demonstrated.
- **Evidence:** The abstract says 25 reproductions show that collaborative review “can effectively improve executability”; the conclusion says “CODECHECK works.” Table 1 lists 25 certificates, but the manuscript provides no baseline, comparison group, pre/post success counts, or denominator of attempted checks. Page 12 says all case studies were successful and that no process for denoting failures yet exists. The cases thus demonstrate completed certificates, not the size of an improvement caused by CODECHECK.
- **Suggested fix:** Frame the 25 cases as a feasibility series. If improvement is an empirical claim, report an explicit outcome before and after author interaction, the number of attempts and failures, and the basis for attributing changes to the check; otherwise narrow the abstract and conclusion.

### CC-02

- **Location:** pp. 7–8; Implementation and Table 1.
- **Category / severity / status:** assumptions / major / demonstrated.
- **Evidence:** Table 1 combines checks of authors' paper workflows, checks of code written by a second project member for older papers (2020-002 through 2020-004), checks of independent reimplementations (2020-005 through 2020-007), and AGILE reports from a separately established initiative (2020-018 through 2020-023). These are not equivalent tests of a publisher-mediated author–codechecker process, yet all enter the count of 25 reproductions.
- **Suggested fix:** Stratify the register by provenance of code, timing, author interaction, and whether the six-step CODECHECK workflow was followed. State separately how many cases directly test the proposed publication workflow and avoid using the pooled count as evidence for every aspect of it.

### CC-03

- **Location:** pp. 4, 7, 9, 13–14; Steps 3–5, Core principle 4, certificate example, “What does it mean for a figure to be reproducible?”
- **Category / severity / status:** semantics / major / demonstrated.
- **Evidence:** Step 3 says some or all results are checked; principle 4 says a completed check means code executed at least once; page 13 says the pass condition is that code runs and generates claimed output files, without requiring identical results. Yet the manuscript also calls individual results or model outputs “reproducible,” and the final badge says “code works.” Execution, generation of named files, and agreement of reported scientific results are distinct outcomes. The PDF does not give a consistent minimum requirement or a comparison tolerance for a positive certificate.
- **Suggested fix:** Define separate outcome levels (execution, output generation, and result agreement), require each certificate and any badge to identify its level and the fraction of targeted outputs checked, and state how stochastic or visually different outputs are judged.

### CC-04

- **Location:** pp. 5, 9, 12; turnaround-time discussion and certificate example.
- **Category / severity / status:** reproducibility / major / demonstrated.
- **Evidence:** “Generally takes 2–5 hours” is offered as a resource and adoption argument, but there is no per-case effort table, sample size for that estimate, distribution, or definition of the start and stop of human effort. The estimate excludes computation, while the example certificate reportedly required about 17 hours of computation and some workflows took days. Author preparation, rounds of communication, and editorial coordination are also not quantified.
- **Suggested fix:** Report, at least for the 25 cases where known, checker hours, author interactions, elapsed time, compute time, and missing observations; distinguish checker labor from end-to-end publication delay. Qualify the estimate if only informal recollection supports it.

### CC-05

- **Location:** pp. 7, 12–13; principle 4 and limitations.
- **Category / severity / status:** logic / major / demonstrated.
- **Evidence:** Principle 4 infers from one successful execution that “all code and data was given and could be investigated more deeply or extended in the future.” Elsewhere the article allows restricted data, proprietary software, toy data, and checking only some outputs. A successful run of one path cannot establish completeness of the underlying code/data or future extensibility, particularly under those exceptions.
- **Suggested fix:** Replace the inference with the narrower observation that the materials sufficient for the *tested run* were available to that checker at that time. Record restrictions and untested components in certificates, and treat future reusability as unmeasured.

### CC-06

- **Location:** pp. 4, 6, 12; Step 4, “Who does the CODECHECK?”, failure handling.
- **Category / severity / status:** assumptions / major / question.
- **Evidence:** The paper rejects fixed checklists as futile and says one codechecker suffices because the process is mostly factual, yet it also acknowledges judgment about what counts as matching output and has no failure procedure. Checker expertise and time determine depth. Without a common minimum record or independent calibration, the consistency of positive certificates across checkers and fields is unclear.
- **Suggested fix:** Specify a small required reporting core (exact inputs and versions, commands, outputs attempted, observed differences, interventions, unresolved failures) while allowing field-specific narrative. Explain the basis for single-checker sufficiency or evaluate agreement on a small independently rechecked sample.

### CC-07

- **Location:** pp. 4, 9, 13; Steps 3–5, certificate metadata, rechecking after manuscript changes.
- **Category / severity / status:** reproducibility / major / question.
- **Evidence:** The paper describes iterative author fixes, deposits, and possible rechecks after peer review. It does not establish in the manuscript that a certificate unambiguously identifies the precise manuscript, code, data, environment, and outputs tested, or how it is marked stale when these change. A certificate linked to a final paper may therefore be read as covering revisions that were never executed.
- **Suggested fix:** Require immutable version identifiers or hashes and execution dates for each tested artifact, record material author changes during checking, and define a trigger for rechecking or labeling a certificate as applicable only to an earlier version.

### CC-08

- **Location:** pp. 4, 12–13; verification scope, “Can’t someone cheat?”, Conclusions.
- **Category / severity / status:** exposition / minor / demonstrated.
- **Evidence:** The paper clearly says that a codechecker verifies mechanics and neither validates the algorithm nor assesses scientific soundness. It nevertheless suggests checks may improve research quality and trust and proposes a green “code works” badge. Readers could interpret that public signal as endorsing the scientific inference, especially when only some outputs were checked.
- **Suggested fix:** Keep the distinction adjacent to each trust or badge claim. Use a scope label such as “specified outputs executed on [version]” and link the exact certificate, rather than a context-free binary success signal.

## Positives and limits of this review

- **Positives:** Clear division of responsibilities; adaptable workflow; concrete certificate and register format; candid discussion of non-identical stochastic output, volunteer labor, expensive computation, restricted materials, and possible gaming.
- **Study limitations acknowledged by authors:** All presented cases succeeded; no failure-handling process exists; CODECHECK does not validate algorithms or scientific conclusions; future adoption and broader impact remain open.
- **Review limitation:** This is a manuscript-only assessment. I did not verify whether linked certificates or repositories supply details absent from the PDF, whether every listed check ran as described, or whether cited literature supports the manuscript's external comparisons. Such matters are **unknown**, not established defects in those external materials.
