# SMOKE_report: real-Kaggle smoke test of tools/las_run.py (1 Kaggle run used of 2)

Data (dev only): 8 correct steps from rehearsal (P03,P15,P16,P17,P18,P21,P22,P23; proofs from /home/[user]/las_rehearsal/work/steps.py, since rehearsal/translations.json has no proofs), 2 wrong (P18_WRONG `l = 3*q`, P16_WRONG `u+d = 2*k+1`, original proofs), 1 typecheck (P08_T), 1 skipped entry (no statement). Header: rehearsal header, `--module-file LinearParameterization.lean --path-hint NoGrav/One`. Files: translations.json, header.lean, run1/.

## Checked
1. Chain build -> push --detach -> fetch on real Kaggle: works (after 2 fixes below). Kernel [kaggle-user-3]/las-runner.
2. `--expect 12` with 11 tasks: `REASON: task count 11 != --expect 12`; wrong `--input-hash`: REASON mismatch; repeated build byte-identical; second `push` while running: no-op ("already pushed (running)"); push/fetch with edited tasks.json: REASON stale.
3. errors/: P18_WRONG.txt, P16_WRONG.txt contain full Lean messages (linarith failed + goal state).
4. Results: 8/8 correct ok=true; axioms propext, Classical.choice, Quot.sound (P15: propext only); 2 wrong ok=false (axioms [sorryAx], errors recorded); P08_T typecheck ok. Matches expectation.
5. Time: kernel t_total 182 s (restore 149, lake build 7, tasks 25). Whole cycle push->results ~8-9 min wall (push.py polls status every 150 s + kernel queue/startup).

## Bugs found and fixed (tools/las_run.py, tests added; pytest tools/test_las_run.py: 12 passed)
- A. `kaggle kernels output` nests files as out/out/results.json -> fetch died "kernel produced no results.json". Fix: flatten_out().
- B. A prior `--dry-run` left state.json (status pushed) and fake out/ in DIR; a real push would be a no-op and fetch would read fake results. Fix: real push discards dry-run state and out/; always clears out/ before a real push.
- C. fetch did not check tasks.json against manifest hash (edited tasks.json + old state fetched fine). Fix: hash check in fetch.
- Not fixed: push.log is empty until push.py exits; state stays "running" after the detached push.py dies (fetch handles it, status shows pid_alive=false).

## Unconfirmed
- Failure paths on real Kaggle (kernel ERROR/CANCEL, `fail()` in kernel, module file not found, lake build failure).
- Rejection by "another kernel running" on real account (only code-read).
- `--wait` with long polls (fetch --wait 540 got backgrounded by tool timeout; behaviour itself OK).
- Neg mode (`mode: neg`) and `equiv` not run on Kaggle; second run was not used.
- New pytest test calls real Kaggle status (network) before failing at missing push.py.
