# Independent reproducibility and operational-evidence review

**Reviewer identity:** OpenAI Codex (GPT-6), configured here as a **prototype specialized reviewer configuration**, **not a deployed LAS system**.

**Method and scope:** I read only the supplied manuscript PDF, extracted text by PDF page, and checked its SHA-256. I did not inspect linked certificates, repositories, peer reviews, external sources, or execute the authors' software. Thus claims about external artefacts remain unverified. “PDF page” below means the physical page in this 16-page supplied file; its printed page number is the same.

**PDF SHA-256:** `5d1ff5234c8be822bea57658fd964a014f217467bbb42b3ec424620f9917922a`.

## Issues

### R01 — Case selection and success denominator
- **PDF page/section:** pp. 7–8, Implementation/Register; p. 12, “How are failures during checks handled?”
- **Category:** experiment
- **Severity:** major
- **Evidence:** The manuscript presents 25 completed certificates as feasibility evidence, while explicitly saying that all case studies were successful and no process yet exists to denote failed reproductions. It does not give the number of attempted, abandoned, or declined checks, nor criteria for inclusion in the register. The proportion of attempts that succeed and the amount of selection bias therefore cannot be inferred from 25 certificates.
- **Suggested fix:** Provide a recruitment and disposition table with all approaches/attempts, inclusion criteria, initial failures, author revisions, withdrawals, and final outcomes. Restrict any success inference to the observed selected cases until that denominator is available.
- **Status:** demonstrated
- **Origin:** specialist

### R02 — Heterogeneous “reproductions” grouped under one count
- **PDF page/section:** pp. 7–8, Implementation and Table 1
- **Category:** semantics
- **Severity:** major
- **Evidence:** The count of 25 combines code checks of contemporary submitted work, checks of code written for this project by a second project member (2020-002 to 004), checks of independent reimplementations (2020-005 to 007), and AGILE reproducibility reports. These have different independence, target artefacts, and publication stages, yet the abstract calls them “25 reproductions of diverse scientific publications.”
- **Suggested fix:** Stratify the register and reported results by check type, provenance of code, relation of checker to authors/project, and stage of publication; avoid using a single “reproduction” outcome as if the cases were interchangeable.
- **Status:** demonstrated
- **Origin:** specialist

### R03 — Outcome comparison rule is underspecified
- **PDF page/section:** p. 4, Steps 3–4; p. 9, Annotated certificate; p. 13, “What does it mean for a figure to be reproducible?”
- **Category:** reproducibility
- **Severity:** major
- **Evidence:** The article says a check may cover “some or all” results and certificates identify outputs, but later states a pass requires only that code runs and produces claimed output files; identical results are not required and visible differences are left to checker judgement. It provides no common minimum for selecting outputs, comparison tolerance, stochastic variability, or how a materially divergent figure is classified. Consequently, two checkers could apply different thresholds while issuing the same badge.
- **Suggested fix:** Define a minimum result-to-output mapping and require each certificate to state which claims were checked, comparison method/tolerance or qualitative criterion, observed differences, and whether each was accepted, partially reproduced, or unresolved. Keep the flexible judgement but make it auditable.
- **Status:** demonstrated
- **Origin:** specialist

### R04 — Author-assisted iteration needs versioned provenance
- **PDF page/section:** p. 4, Steps 3–5; p. 7, principles 1–2 and 4; p. 13, “Do workflows need to be codechecked multiple times?”
- **Category:** reproducibility
- **Severity:** major
- **Evidence:** The checker repeatedly asks the author to update instructions or code until execution succeeds, and the manuscript acknowledges that manuscript changes can require a new check. It does not establish a required immutable link between the manuscript version, exact code/data revisions used for the final run, checker modifications/helper scripts, and the deposited certificate. Without such a link, the certificate may attest to a different state than the cited article or repository later shows.
- **Suggested fix:** Require each certificate to record manuscript version/date, source commit or archive DOI, data revision/checksums, environment and command, checker changes, final output identifiers, and whether a later manuscript revision was rechecked.
- **Status:** question
- **Origin:** specialist

### R05 — Operational time claim lacks a measurable distribution
- **PDF page/section:** p. 5, Variations/turnaround; p. 9, Figure 4 discussion; p. 12, compute-cost limitation
- **Category:** experiment
- **Severity:** major
- **Evidence:** “Generally takes 2–5 hours” is presented without a per-case time table, sample size for that estimate, measurement rule, or distribution; actual computation time is excluded and can take days. The example certificate reportedly took about 17 hours to run. Thus the stated range cannot establish total turnaround or resource burden for an editorial workflow.
- **Suggested fix:** Report, for each attempted check or by strata, active checker hours, elapsed calendar time, compute wall time, author-response time, hardware/cost, and outliers; distinguish a typical active-labour estimate from end-to-end turnaround.
- **Status:** demonstrated
- **Origin:** specialist

### R06 — Failed checks and unpublished effort are invisible to audit
- **PDF page/section:** p. 12, “How are failures during checks handled?”; p. 4, Steps 4–6
- **Category:** assumptions
- **Severity:** major
- **Evidence:** The authors explicitly lack a failed-check process and recommend sharing interim unsuccessful efforts only with authors. This may protect participation, but a public register consisting of successful certificates will systematically omit unresolved executions and volunteer effort. A reader cannot interpret a missing certificate or estimate the process's failure rate.
- **Suggested fix:** Define privacy-preserving aggregate accounting for starts, inconclusive/failed/withdrawn outcomes and effort, plus an editorial disposition protocol. Clarify what a badge and an absent certificate mean.
- **Status:** demonstrated
- **Origin:** specialist

### R07 — Openness and later rerun depend on exceptions
- **PDF page/section:** p. 4, Step 5; p. 7, principle 5; p. 12, proprietary software/sensitive data; p. 11, longevity discussion
- **Category:** reproducibility
- **Severity:** minor
- **Evidence:** The manuscript allows exceptions to open deposit for sensitive, licensed, or large data and accepts proprietary software when a licensed machine is available. It also says the check is a snapshot, not a permanently runnable workflow. Therefore a third party's ability to inspect or repeat a certified run varies across cases; a certificate alone does not guarantee public rerunnability.
- **Suggested fix:** Include a standard access and dependency statement per certificate: which components are public, restricted, or proprietary; how qualified third parties may obtain access; and which outputs can be regenerated from a public substitute.
- **Status:** demonstrated
- **Origin:** specialist

## Positives

- The six-step workflow, checker/author/editor roles, and five core principles are concrete enough to guide a pilot (pp. 3–7).
- Certificates are designed to retain generated outputs, execution notes, links to code/data, and machine-readable metadata; the worked example shows how this can make an individual check inspectable (pp. 9–10).
- The authors openly delimit execution verification from scientific validation and acknowledge failures, proprietary dependencies, stochastic differences, compute cost, and the low bar of “code runs” (pp. 4, 11–13).

## Limits of this review

This is a manuscript-only review. I did not verify the 25 certificates, the archived register, codecheck package, DOI resolution, or actual execution outcomes. The suggested changes concern the evidence and reporting required to substantiate operational and reproducibility claims; they are not findings that any specific certificate is false.
