# Independent blind review of CODECHECK, version 1

## Review provenance and method

- **Reviewer identity:** Codex AI agent based on GPT-6; the exact backend variant was not exposed to this reviewer. This is an AI review, not a human peer review.
- **Task/prompt:** Act as one general scientific reviewer of the submitted version 1 article; identify structured issues in logic, semantics, assumptions, experiment, reproducibility, and exposition; include positives and limits; distinguish demonstrated flaws from questions.
- **Sole source:** `article_v1.pdf`, SHA-256 **`ae20f47f620a3641168a7681e10031e099a502fd05f3c6684ec9426b8d1361b9`**. The hash was verified before review.
- **Method:** Read the article text and its table of 25 certificates in the supplied PDF, compare methodological claims with the described procedure and evidence, and record page-specific concerns. No code, certificates, repositories, external links, later article versions, or other reviews were inspected. Page numbers below are the PDF's printed page numbers. The appended peer-review material was not used as evidence.

## Overall assessment

The article gives a useful, adaptable account of a human-mediated execution check and is unusually clear that rerunning code does not validate the model, statistics, or scientific claims. Its 25 certificates establish that checks can be performed in varied settings. The stronger claims about improved reproducibility, general applicability, and practical cost need narrower wording or more systematic evidence. I found no basis to label the approach fundamentally invalid; the concerns below chiefly affect interpretation and implementation.

## Issues

### CC-01

- **Location:** pp. 7–8, “Implementation” and Table 1; p. 13, “Conclusions and future work”
- **Category:** experiment
- **Severity:** major
- **Status:** demonstrated evidentiary gap
- **Evidence:** The 25 certificates are presented as evidence that “CODECHECK works.” Table 1 mixes checks during peer review, after acceptance, after publication, checks of preprints, and demonstrations by a second project member of code written for the project (2020-002 to 2020-004) or independent reimplementations (2020-005 to 2020-007). These are different interventions with different independence and author-interaction conditions. The paper gives no common outcome measure or denominator of attempts by setting.
- **Suggested fix:** Provide a case-level matrix of timing, checker independence, source of code, author contact, initial failures, final outcome, and evidence of changes. Limit the empirical conclusion to feasibility in these selected cases unless a comparative evaluation is added.

### CC-02

- **Location:** p. 12, “How are failures during checks handled?”; pp. 1 and 13, abstract and conclusions
- **Category:** experiment
- **Severity:** major
- **Status:** demonstrated selection limitation, not evidence that checks never fail
- **Evidence:** The authors explicitly state that they have no process for denoting failed reproductions because “our case-studies were all successful.” The article does not say how many candidate papers, abandoned checks, or unreproducible initial submissions led to those successful certificates. Thus certificate count cannot estimate the method's success rate or burden across submitted work.
- **Suggested fix:** Report the recruitment and disposition of all attempted checks, including uncompleted and initially failed attempts where ethically publishable; otherwise state clearly that the sample is a selected set of completed successes.

### CC-03

- **Location:** pp. 4 and 12, Steps 3–5 and “What does it mean for a figure to be reproducible?”; p. 13, badge discussion
- **Category:** semantics
- **Severity:** major
- **Status:** demonstrated ambiguity in what passing certifies
- **Evidence:** Step 3 permits checking “some or all” paper results. Page 12 says a pass requires only that code runs and generates claimed output files, with visible differences left to checker comment. Yet the logo denotes “successful reproduction” (p. 9), and the badge deliberately says “code works” (p. 13). These labels can be read as covering all reported results or their numerical agreement, which the stated criterion does not guarantee. The authors acknowledge badge simplification on p. 4, but the operational pass boundary remains unclear.
- **Suggested fix:** Define a minimum pass condition and require every certificate or badge link to expose the proportion and identity of checked outputs, comparison criterion, and material differences. Reserve “reproduced” for results meeting a stated comparison rule, and use a narrower term for execution alone.

### CC-04

- **Location:** p. 7, Principle 4 “Workflows must be auditable”; p. 8, Table 1; p. 12, compute and restricted-data discussion
- **Category:** logic
- **Severity:** major
- **Status:** demonstrated overgeneralization
- **Evidence:** Principle 4 says a completed check means “all code and data was given and could be investigated more deeply or extended.” Table 1 identifies checks on demonstration or subsampled data (for example 2020-018 and 2020-019), while the limitations section proposes toy examples and restricted-data arrangements. A successful reduced-data run does not establish that all original inputs were available or that the complete paper workflow was executed.
- **Suggested fix:** Separate full-workflow, representative-subset, toy-data, and restricted-data certificates. State explicitly which inputs and conclusions each certificate covers, and qualify the “all code and data” sentence.

### CC-05

- **Location:** p. 5, “When to do a CODECHECK”; p. 12, “Who’s got time for more peer review?”
- **Category:** reproducibility
- **Severity:** minor
- **Status:** unverified estimate in the article
- **Evidence:** The stated 2–5 hours per check excludes computation time and has unspecified measurement method, sample size, distribution, and treatment of failed attempts and communication with authors. The estimate is then used to argue that checks are comparable in effort to peer review and can fit publication turnaround.
- **Suggested fix:** Supply per-case human time, compute time, communication rounds, and waiting time, with summary statistics and outliers; or label 2–5 hours as an informal estimate from completed checks.

### CC-06

- **Location:** pp. 4 and 7, Step 4 and Principle 1; p. 9, certificate metadata
- **Category:** reproducibility
- **Severity:** minor
- **Status:** implementation question / currently unspecified, not a demonstrated failed check
- **Evidence:** The paper rejects fixed checklists and allows free-text certificates; it describes a YAML metadata file and output manifest, but specifies no mandatory fields for input versions, execution environment, commands, comparison criteria, or checker interventions in every certificate. A reader therefore cannot infer a consistent minimum audit trail from this article alone.
- **Suggested fix:** Set a small mandatory certificate core while keeping discipline-specific narrative flexible: input identifiers, code revision, environment, exact commands, checked outputs, comparison method, deviations, and unresolved issues.

### CC-07

- **Location:** pp. 4–6, Steps 2–3 and openness/“Who does the CODECHECK?”; p. 12, failures
- **Category:** assumptions
- **Severity:** minor
- **Status:** unresolved governance question, not proof of bias in the reported checks
- **Evidence:** The preferred process permits direct author–checker communication and commonly one checker; the checker may recommend changes and then rerun code. The paper discusses anonymity and a possible second opinion if publication depends on the result, but does not specify how conflicting interests, disagreements over output similarity, or disputes about an unsuccessful check are resolved in the normal process.
- **Suggested fix:** Document conflict disclosure, an escalation route to an editor or second checker, a stopping rule for revision cycles, and how substantive changes after the check affect certificate validity.

### CC-08

- **Location:** p. 9, “Related work”; p. 13, “Conclusions and future work”
- **Category:** assumptions
- **Severity:** minor
- **Status:** plausible claim lacking direct evaluation
- **Evidence:** The article argues that the shared name and badge will let researchers judge scrutiny and that checks increase transparency and may build trust. The paper documents certificates and infrastructure, but presents no reader study, editor adoption measure, or comparison of reader interpretation with and without certificates.
- **Suggested fix:** Present these as expected benefits rather than observed effects, and propose a user study of how readers interpret certificate scope and the badge.

## Positive aspects

- The paper specifies a concrete six-step process and discusses timing, openness, and staffing variations rather than assuming a single journal workflow (pp. 3–6).
- It explicitly distinguishes mechanical verification from validation of an algorithm or scientific conclusion (p. 4), and openly acknowledges stochastic output differences, cheating, restricted data, compute costs, and the lack of failed-case policy (pp. 11–12).
- Public certificates, persistent identifiers, a register, and machine-readable metadata provide a practical basis for auditing individual checks (pp. 7–9).

## Limits of this review

This is a PDF-only methodological review. It does not verify the 25 certificates, their underlying outputs, the cited literature, the repository's current state, or whether later versions resolved these issues. The absence of such verification is an unknown, not evidence that individual certificates are wrong.
