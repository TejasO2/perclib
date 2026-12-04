# Status

Handoff for the maintainer (LEAD role of D-34). Updated 4 December 2026 (INTAKE round, interrupted: see Collaborators, "4 Dec INTAKE round"); before: 00:10 UTC, end of **paced cycle 1 of 4 Dec** (rulings 37, 39: provers 0, others 2, laneC 3, wait 180). Earlier: paced cycles 1-8 of 3 Dec, cycles 1-9 before.
Older history: [STATUS_LOG.md](STATUS_LOG.md) (do not read by default; cycle 1 details are at its end).
A maintainer with no memory resumes from this file and `/home/user/reports/ACTIVE.md` (ruling 25: 40 calls per round;
order: collaborators' pull requests and fork branches, then `main`, then the task board, then our own work).

## Tip and gate

- Branch `claude/zen-lovelace-rvlcw2`. **Last gated commit `ad2c27a`** (3 Dec cycle 5: `integrate.sh 56736cd work/p-a-EH4L` on `365cefd`,
  `== gate passed`, log `/home/user/reports/integrate-pc5.log`; proof-only helpers toward EH4L, no defs/tags; the gate's NOTICE
  "interface" names only `_private...levelSuppressed_eq_iff.match_1_7`, a compiler auxiliary of a theorem: classifier false positive).
  Cycle 4 gated `56736cd` (two batches, each `== gate passed`):
  (a) `integrate.sh d5a4a60` 25Z0b, JZ89, WM3D (audit r23-a A, B, D APPROVE) -> `8f510aa` (log `/home/user/reports/integrate-pc4.log`;
  IU3W dropped: its helper `summable_indicator_edgeSet` in `HomogeneousSharpness` clashed with `LocalConvergence`);
  (b) `integrate.sh 8f510aa work/p-c-IU3W-fix` (`977f914`: helper renamed `_of_locallyFinite` + two lines wrapped; no statement change;
  first try `integrate-pc4b.log` failed on the 100-char lint) -> `56736cd` (log `integrate-pc4c.log`).
  Previous gated: `8fdc590`. `work/p-c-IU3W-fix` was pushed to origin by mistake (rule 1): see For ARCHITECT.
- **`main` = `9852081`** (#37, `ad2c27a` + STATUS, merged by us first in cycle 6 on green CI gate/kernel-replay/scripts/wiki on head
  `4b43972`; integration fast-forwarded). No PR to `main` open (cycle 6 gated nothing new). Before: `365cefd` (#36), `48050d3` (#35). In cycle 2: nothing new was gated in cycle 2 (all finished prover branches carry tags
  and wait on audit `061`). Before: `3dadc85` (#32), `dedc687` (#31).
- Cycle 3: 7WHX task held out (possible overlap with Yujin's BFS exploration, now merged in #15/#16): re-check before re-adding.
- **Kernel replay:** the run on `28c8877` is dead at 180/538 (`/home/user/wt/kreplay-28c8877`). Last passed: `a747905`.
  Restart niced when a cycle has room (`nice -n 15 scripts/kernel_replay.sh 2` in a fresh worktree of the tip); remove the old one.
- **Actions (3 Dec, cycle 8):** CI and Pages on `main` `9852081` success; CI on integration `4983db1` success, `c2df921` in progress, `0202dca` cancelled (superseded push). Cycle 5: CI `a77112e` success. Cycle 2: CI on #35 `210ab08`: gate, kernel-replay, scripts, wiki all success. Earlier: CI on #32 `7d39848`, #33 `18d2977`, #34 `287cb4d`: gate, kernel-replay, scripts, wiki all success.
- integrate.sh refuses a branch cut from an unpushed commit: push a gated tip before integrating a fix branch cut from it.

Commands (`/home/user/perclib`, `export PATH=$HOME/.elan/bin:$PATH`):

```sh
export INTEGRATE_TRAILER="Co-Authored-By: ...
Claude-Session: ..."; export MSG_1="Merge work/<a> (...)" MSG_2=...
setsid nohup scripts/integrate.sh <tip> <sha-or-branch> ... > /home/user/reports/integrate-<id>.log 2>&1 < /dev/null &
timeout 590 bash -c 'until ! pgrep -f "scripts/integ[r]ate.sh" >/dev/null; do sleep 60; done'; tail -4 /home/user/reports/integrate-<id>.log
git fetch https://github.com/yujinhkim/perclib work/<b>:refs/remotes/yujin/work/<b>; git fetch origin pull/<n>/head:refs/remotes/pr/<n>
python3 scripts/apply_exact_edits.py EDITS.json --repo <worktree>
python3 scripts/build_manifest.py .lake/gate/<sha>.json --output .lake/manifest.json
python3 scripts/frontier.py .lake/manifest.json --proof-uses wiki/records --commit <sha> --output docs/FRONTIER.md
python3 scripts/check_tasks.py      # "possibly done" warnings: check proof_status in the manifest, then git mv to tasks/done/
```

PR to `main`: POST `/pulls` (head `claude/zen-lovelace-rvlcw2`), then PUT `/pulls/<n>/merge` `{"merge_method":"merge","sha":<gated>}`.

## Collaborators (ruling 25.1)

| PR | Author / branch @ tip | State | Next |
|---|---|---|---|
| #10, #11, #12 | yujinhkim / TejasO2 | merged (#10 by Tom; #11, #12 via #24/#25) | none |
| #13-#19 | yujinhkim stack `aa1cf85`..`302759e` | **merged** (on `main` via #29, closed as merged) | follow-ups for him: A.4 `configWeight` bridge, C.1 `incidentEdges` refactor (not yet commented) |
| #20 | yujinhkim `8acc3a8` | audit c3 A **REJECT (fixable)**: `RowSum` duplicates `rowSum`; **commented cycle 7** | wait for new tip |
| #21 | yujinhkim `cd5ff5c` (P) | waits on #20; commented | gate after #20 |
| #22 | yujinhkim `cc6eb18` | audit c3 B APPROVE WITH CHANGES (2 exact edits in the report; rename `N` is his); commented | merge after #20 + #21 |
| #23 | yujinhkim `bf03542` (35 defs, 70 files; part 4a `audit-c8-yujin-23d.md`: 1 APPROVE, 4 WITH CHANGES, 7 exact edits ours at merge, changes 6-7 unbuilt lemmas: build first; **commented cycle 2**) | part 1 (`audit-c4-yujin-23a.md`): 4 APPROVE, 4 WITH CHANGES; part 2 (`audit-c6-yujin-23b.md`): 2 APPROVE, 6 WITH CHANGES (exact edits 1-8 ours at merge; 9-10 asked of him); part 3 (`audit-c7-yujin-23c.md`): 2 APPROVE, 7 WITH CHANGES, all exact edits ours at merge (change 7 = 4 bridge lemmas, build first); **part 3 commented 3 Dec**; part 4a done; part 4b (`audit-c9-yujin-23e.md`): 5 WITH CHANGES, docstring exact edits + 2 `@[simp]` ours, bridge lemma unbuilt (build first); **commented cycle 3**: all parts audited | merge after #20 (new tip needed), #21, #22; apply exact edits in a `-fix` commit |
| #30 | TejasO2 `61e8d84` (planar separated arms) | **merged** (on `main` via #32) | none |
| #33, #34 | TejasO2 (heads `e4d6117`, `bd03a55`; merged content on `main` via #35) | **closed 4 Dec at his request** (23:00 3 Dec: nothing more needed; the `hφdef` -> `hφ_eq` rename comes with his next planar PR) | none |
| #2 | tomhutchcroft `af74d50` (Codex: INACTIVE, ruling 36.2d: **adopted by us**; vs main 182 files, 45 defs, ~50 tags; CI green) | definition parts 1-5 audited and commented (c10-c14; part 5 commented 4 Dec: 3 APPROVE, 5 WITH CHANGES docstring-only, 6 exact edits) | part c15 (brief `060p`), then tags t1-t5; apply all exact edits in a `-fix` commit, gate, merge |

**4 Dec INTAKE round (ARCHITECT order; handed to OPERATOR mid-round).** Yujin's stack #20 < #21 < #22 < #23 (each branch contains
the previous; heads unchanged `8acc3a8`, `cd5ff5c`, `cc6eb18`, `bf03542`, nothing new from him since 3 Dec). Decision: all audit changes are
done BY US in `-fix` commits (rulings 35.2, 43), nothing is sent back. Fix branches exist ONLY LOCALLY on the old maintainer machine
(worktree `/home/user/wt/yujin-fix`, not pushed: rule 1; git bundle + edit JSONs saved in `/home/user/reports/handoff-yujin-fix/`), not gated, no reply posted yet:
- `work/yujin-20-fix` `2d52a2e` (on `8acc3a8`): `RowSum` deleted; bridge `uniformRowBound_iff_rowSum_le` added in `Poisson/Rows/Defs.lean`
  (unbuilt); audit c3 A exact edits 1-7. Verdict once built: APPROVE.
- `work/yujin-21-fix` `a17cfc9` (merge of 20-fix into `cd5ff5c` + fix commit): `sum_le_rowSum`, `fibre_factor_bound`, `fibre_step` take
  `UniformRowBound` (proof of `sum_le_rowSum` adjusted: charged edges join T to disjoint U, so `x ∉ image`; unbuilt);
  `uniformRowBound_of_rowSum` dropped; RowCharge imports `Poisson.Rows.Defs`.
- `work/yujin-22-fix` `90e9448`: audit c3 B edits; `N` renamed `genCardSum` (+ `_zero`, `_succ`, `_zero_left`,
  `encard_horizon_eq_one_add_genCardSum`).
- `work/yujin-23-fix` `4e0ae7d`: merged integration `4d31f32` (PercLib.lean import conflict resolved, closure ok); all 44 exact edits of
  audits c4/c6/c7/c8/c9 applied (incl. the unbuilt bridge lemmas and `@[simp]`s); `genCardSum`/`measurable_genCardSum` downstream;
  `*_inv_mul_rowSum` corollaries (Natural.lean, IntensityRpowMoments.lean) dropped. Open, non-blocking: c6 change 10
  (`Corner.moment` bridge to `rootMoment`), c4 change 1 locator question: ask him.
- No tags anywhere in the stack. Next (operator): if the local branches are unreachable, recreate them from the same edits (audit JSON blocks
  + the changes listed above); `integrate.sh 4d31f32 work/yujin-20-fix work/yujin-21-fix work/yujin-22-fix work/yujin-23-fix`
  (base extract: gate on `4d31f32` was run 4 Dec, log `/home/user/reports/gate-base-4d31f32.log`); fix build errors in the unbuilt
  lemmas; push integration; PR to `main` on green `gate`; then one reply per PR (verdict, full sha, what we changed). #2 untouched
  (`af74d50`, part c15 + tags pending).

3 Dec cycles 7-8: #2 parts 3 and 4 commented. 4 Dec cycle 1 check: open set now #2, #20-#23 (heads unchanged: `af74d50`, `8acc3a8`, `cd5ff5c`,
`cc6eb18`, `bf03542`; Yujin fork PR branches at the same tips); new comments: only Tejas on #33/#34 (closed, see table). **#2 part-5 verdict (audit c14) commented**.

## Progress (D-35 measure)

Manifest regenerated at `ad2c27a`: **444 proved** (FRONTIER: 253 ready, 699 blocked).
Paced cycle 1 (4 Dec) report: pull requests handled 3 (#33, #34 closed at the author's request; #2 part-5 audit commented); merged to
`main`: none (nothing gated; `main` = `9852081`); assertions proved: 0 new (444); agents started by me: 0; lane B finished `060o` (audit c14);
brief queued: `060p-audit-c15-tom-2f` (#2 part 6, last 6 defs). Task board: `schur-test-l2` added (ruling 38). Queue unclaimed: `000z`, `060p`, `062`, `063a`.
Paced cycle 8 (3 Dec) report: pull requests handled 1 (#2 part-4 audit commented); merged to `main`: none (nothing proof-only
waiting; `main` = `9852081` current); assertions proved: 0 new (444); agents started by me: 0; lane B finished `060n` (audit c13);
brief queued: `060o-audit-c14-tom-2e` (PR #2 part 5: last 6 defs of `Diagrams/Basic.lean` + 2 of `Diagrams/Defs.lean`). Queue unclaimed: `060o`, `062`.
Paced cycles 1-5 (3 Dec): see git history of this file. Cycles 2-9: see STATUS_LOG.md / git history of this file.
Lane B finished since cycle 1: `audit-c2-yujin-defs`, `audit-c3-yujin-defs` (cycle 7 intake), `audit-c1-planar` (report `/home/user/reports/audit-c1-planar.md`).

## Finished, not merged

- `frontier-nonbacktracking-recurrence` @ `1a3f0ed` (0MK8): approved, fails the gate on `local macro`
  (`PercLib/Combinatorics/NonbacktrackingRecurrence.lean` lines 98, 379). Needs fix branch (inline the notations, statements unchanged).
- `work/p-c-U5MC` @ `597f8b6` (U5MC, BLNL; defs `thetaBond`, `criticalProbBond`, `oneArmBond`, ...): audit r23-a C APPROVE WITH CHANGES,
  one required change needing a prover: bridge `oneArmBond` to existing `armEvent` (`Models/Planar/Arms/Defs.lean`, Tejas's area: bridge
  lemma in our file only). Fix brief not yet written. Follow-up after C merges: restate IU3W/JQLC (merged) through `criticalProbBond`/`thetaBond` (up to rfl).
- New audit requests (own tags, not yet briefed; next own batch after `062`): `p-b-OC4P` @ `6c1cfdc` (OC4P), `p-b-PMXD` @ `4851478`
  (PMXD, F067; def `IsBalancedSeparator`), `p-c-4800` @ `6d7514f` (4800); new since cycle 5: `p-a-9FO5` @ `d778bd8` (9FO5), `p-d-LO35` @ `dc5a237` (LO35; def `CorrelationLengthCondition`, J7SM);
  new since cycle 6: `p-b-UQEG` @ `4438c96`, `p-a-F9QT` @ `7fd98c5`; since cycle 7: `p-c-7HP2` @ `1d1f92c` (7HP2), `p-d-QH7Q` @ `267dd1e` (QH7Q, D9KI) (contents not yet checked); since cycle 8: `p-a-54V4` @ `a7cb43a` (54V4; built on unmerged `p-a-Z960` @ `c27b68d`: merge Z960 first). Claims `tag-6X74`, `tag-E7N9` (3 Dec 18:5x) have no branch: release after 4 Dec 19:00 if still none.
  `p-a-EH4L` helpers merged cycle 5; EH4L itself in `hard/EH4L.md`.
- Briefed in `062-audit-r23-b` (cycle 3): `p-d-CQYY` (CQYY @ `526bde8`), `p-a-2P4M` (2P4M @ `aa0fab5`).
- YXL0 set aside by prover slot a (`/home/user/reports/hard/YXL0.md`: needs new spin/Gaussian definitions; scoping only).
- `work/p-b-Z4JP` @ `6d15a35` (Z4JP, WSKG): audit r20-b A APPROVE WITH CHANGES, change 1 blocking and needs judgement (move
  `permuteHilbertBasis` + API to new `PercLib/Analysis/PermuteHilbertBasis/Defs.lean`); fix brief not yet written. TVM9/MTYL merged cycle 6.

## In flight / claims

- Lane B done: `060i`-`060o`, `061`. Queued unclaimed, in order: `000z-tooling-toolchain-bump` (ruling 39, stays first until done; no session yet,
  no `/home/user/bump`), `060p-audit-c15-tom-2f` (#2 part 6), `062-audit-r23-b` (2 own tags), `063a-scout-continuum-objects` (ruling 36.4).
  Split of the rest of #2: `audit-c10-tom-2a.md` (c15, t1-t5).
- PR #2 `af74d50` (local ref `refs/remotes/pr/2` re-fetched cycle 7): exact docstring edits, part 1 (3) `audit-c10-tom-2a.md`, part 2 (4)
  `audit-c11-tom-2b.md`, part 3 (7; change 4 after Tom confirms the HvdH equation) `audit-c12-tom-2c.md`, part 4 (5; changes 2, 4 unbuilt) `audit-c13-tom-2d.md`; ours at merge unless Tom applies them.
- Task board 4 Dec cycle 1: `tasks/open/schur-test-l2.md` added from `public-requests/` (ruling 38; file moved to `done/`); damped-ODE request
  withdrawn (ruling 39.4), no task for it existed. `check_tasks.py` clean.
- Launcher `tag-*` claims: self-directed provers (PROVER-CHARTER).

## Queue (`/home/user/reports/queue/`)

Next lane-B briefs (ruling 30: one slot, collaborators first): queued `000z`, `060p`, `062`, `063a`; then PR #2 tags t1-t5; own tags 54V4 (after Z960)/OC4P/PMXD+F067/4800/9FO5/LO35+J7SM/UQEG/F9QT/7HP2/QH7Q+D9KI; U5MC bridge fix; then Tejas's tags PR when it comes; (3) Z4JP move fix (r20-b A.1, A.2);
(4) 0MK8 macro fix; (5) PR #2 definition audit; (6) ruling 27 wiki briefs; (7) restock, planar map, `tasks/areas/long-range.md`
listing of the merged #13-#19, `docs/reviews/pr-{13,15,17,20,22}.md` from audits c2/c3, check_d35 label regex, integrate.sh culprit parsing.
Prover drain only (ruling 21): `420`-`423` in queue. Held: `HOLD-060/205/210/220/230/371` (ruling 18b).

## Held items

- Port packages (ruling 18b). MDB8 follow-up (move `ConvexOrder`/`UnifIntegrableAlong` to Defs). XMYD follow-up
  (`HierarchicalLayers.pairLevel` via `level`).

## For ARCHITECT

- 3 Dec 21:00 UTC: ARCHITECT session and machine changed (ruling 33 in ACTIVE.md). Worktrees, `.lake/gate` extracts and integrate logs of the
  old machine are gone; unmerged `work/*` branches are restored as local branches. First gate: run it on the base first. Claim `tag-AK2E` released.

- Cycle 4: I pushed `work/p-c-IU3W-fix` (`3c633dd`) to origin against rule 1 (only the integration branch). It is merged via the gated batch; please delete the remote branch.

- `/home/user/reports/hard/`: `YXL0.md` (hierarchical-runaway spin comparison; needs new definitions, set aside by slot a); `EH4L.md` (too large for
  one session; general helpers merged cycle 5).
- Cycle 5: `check_proof_pr.py` classifies a private `match_` auxiliary of a theorem as a changed non-theorem declaration (EH4L batch):
  tooling fix for the classifier when the slot is free.
- 3 Dec: integrate.sh blamed `pr/34` for `error: PercLib.lean:1:0: import X failed, environment already contains 'N' from Y`;
  the culprit is the branch adding X (here FZQQ). Teach the culprit parser that message (tooling brief when the slot is free).
- The Yujin stack is ~45k lines with ~78 definitions; at one lane-B worker per cycle its audits take many cycles. Consider raising
  `others` for a few cycles, or asking him for smaller branches (asked on #23).
- The task board is down to 8 open tasks after moving 7 proved ones to done; a restock needs the single wiki/tooling slot.
- integrate.sh culprit detection misses gate `FAIL <file>: forbidden tokens` and lake's "logged failures" list; trial merges
  still run on the main checkout.

## For Tom

- Merged by us under ruling 22, cycle 5: #27 (`5eea93e`: task board only, gate `8f875be`).
- Merged by us under ruling 22, cycle 3: #26 (`026af1c`: task-board restock, gate `97fee82`; 7WHX task held, see Tip).
- Merged by us under ruling 22: #24 (`c1f1a95`: Tejas's #11, #12 after a D-35 audit + gate; KGNK) and #25 (`be36e68`: audit
  docstring edits, task board, FRONTIER). Compare link: https://github.com/tomhutchcroft/perclib/compare/main...claude/zen-lovelace-rvlcw2 —
  last gate `97fee82` (local, not CI); last gate + kernel replay: `a747905`.
- Pull requests #13-#23 were opened by us from Yujin's fork (ruling 24) so that each has a thread; their audit has started.
- Stray remote branch `work/fix-ci-cancelled-push-run-fix` (merged); delete when convenient. Issue #1 can be closed.

## Lessons

- After a stop of several days, read `git log origin/main` first: Tom may have merged work while STATUS was stale.
- integrate.sh may drop innocent branches: when the gate log names a forbidden-token or module failure in one branch,
  re-merge the others in a new batch.
- An approved audit does not mean the gate passes (forbidden tokens such as `macro`): audit briefs now ask auditors to flag them.
- The gate extract `.lake/gate/<sha>.json` feeds `build_manifest.py` directly: FRONTIER regeneration costs no extra build.
- Check `git status -sb` before committing STATUS, and `git ls-remote` after pushing. Push only the integration branch.
- Older lessons: STATUS at `2e65744` and STATUS_LOG.md "Lessons".
