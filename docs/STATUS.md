# Status

Handoff for the maintainer (LEAD role of D-34). Updated 3 December 2026, end of **paced cycle 4 of the new pace** (ruling 30: provers 2, others 1, wait 180; 27 Nov - 3 Dec stopped on a usage limit). Earlier cycles were numbered 1-9.
Older history: [STATUS_LOG.md](STATUS_LOG.md) (do not read by default; cycle 1 details are at its end).
A maintainer with no memory resumes from this file and `/home/user/reports/ACTIVE.md` (ruling 25: 40 calls per round;
order: collaborators' pull requests and fork branches, then `main`, then the task board, then our own work).

## Tip and gate

- Branch `claude/zen-lovelace-rvlcw2`. **Last gated commit `56736cd`** (3 Dec cycle 4, two batches, each `== gate passed`):
  (a) `integrate.sh d5a4a60` 25Z0b, JZ89, WM3D (audit r23-a A, B, D APPROVE) -> `8f510aa` (log `/home/user/reports/integrate-pc4.log`;
  IU3W dropped: its helper `summable_indicator_edgeSet` in `HomogeneousSharpness` clashed with `LocalConvergence`);
  (b) `integrate.sh 8f510aa work/p-c-IU3W-fix` (`977f914`: helper renamed `_of_locallyFinite` + two lines wrapped; no statement change;
  first try `integrate-pc4b.log` failed on the 100-char lint) -> `56736cd` (log `integrate-pc4c.log`).
  Previous gated: `8fdc590`. `work/p-c-IU3W-fix` was pushed to origin by mistake (rule 1): see For ARCHITECT.
- **`main` = `48050d3`** (#35, merged by us at the start of paced cycle 2 on green CI `gate`/kernel-replay/scripts/wiki on head `210ab08`;
  integration fast-forwarded to it). **PR to `main` for `56736cd` opened cycle 4 (number below in the cycle-4 report): merge it FIRST next cycle if `gate` is green on its head (ruling 29).** Before it: nothing new was gated in cycle 2 (all finished prover branches carry tags
  and wait on audit `061`). Before: `3dadc85` (#32), `dedc687` (#31).
- Cycle 3: 7WHX task held out (possible overlap with Yujin's BFS exploration, now merged in #15/#16): re-check before re-adding.
- **Kernel replay:** the run on `28c8877` is dead at 180/538 (`/home/user/wt/kreplay-28c8877`). Last passed: `a747905`.
  Restart niced when a cycle has room (`nice -n 15 scripts/kernel_replay.sh 2` in a fresh worktree of the tip); remove the old one.
- **Actions (3 Dec, cycle 2):** CI on #35 `210ab08`: gate, kernel-replay, scripts, wiki all success. Earlier: CI on #32 `7d39848`, #33 `18d2977`, #34 `287cb4d`: gate, kernel-replay, scripts, wiki all success.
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
| #33, #34 | TejasO2 `18d2977`, `287cb4d` (#34 stacked on #33; drafts; proof-only, no defs/tags; CI green) | merged into integration 3 Dec (`d06e12c`) while drafts, on `main` via #35. He pushed `e910c0e`/`91b7f8d` (rename `hφdef` -> `hφ_eq` + merges). **Ruling 31 comment posted cycle 2** (what is merged stays; asked whether to take the new commits now or when ready) | take nothing more until he marks ready or asks; then gate the new commits |
| #2 | tomhutchcroft `af74d50` (moved again by 27 Nov; was `bfb66cf`; vs main 56 files +9.6k, Percolation + wiki, new defs; CI green) | new tip `af74d50` **acknowledged cycle 2** (asked whether to audit ahead of the Yujin stack or in parts) | D-35 audit after the Yujin stack, unless Tom merges or asks otherwise |

3 Dec cycle 4 check (11:15 UTC): same open set; #33 `e4d6117`, #34 `bd03a55` still drafts, new tips are only merges of `main` (`48050d3`), CI green; no reply to the ruling-31 comment: take nothing. No new comments from collaborators. Actions: CI `d5a4a60` success; Automerge on `main` skipped.
3 Dec cycle 3 check (07:55 UTC): same open set, tips unchanged (#33 `e910c0e`, #34 `91b7f8d` still drafts), no new comments from collaborators, fork tips unchanged; Actions: CI `3f02c6f` and `main` `48050d3` success, Pages success.
3 Dec cycle 2 check: open #2, #20-#23, #33, #34 (drafts); no new PRs; #20-#22 tips unchanged since 26 Nov; fork `work/yujin-*` tips unchanged since 27 Nov (#20-#23 tips above; the other eight are on `main`); `lrp-I41-mt-updated` `e6cf6fe` merged. No fork of `TejasO2` is watched (he opens pull requests directly).

## Progress (D-35 measure)

Manifest regenerated at `56736cd`: **444 proved** (FRONTIER: 253 ready, 699 blocked).
Paced cycle 4 (3 Dec) report: pull requests handled 2 (#33, #34 new tips checked: merges of `main` only, drafts, nothing taken);
merged to `main`: none yet (PR for `56736cd` opened, see Tip); assertions proved: 6 merged (438 -> 444: 25Z0, JZ89, 3RIO, WM3D, IU3W, JQLC;
audit r23-a); agents started by me: 0; lane B finished `061` (audit r23-a: 4 APPROVE, C WITH CHANGES); brief queued: `060k-audit-c10-tom-2a`
(PR #2 part 1, 7 defs). Queue unclaimed: `060k`, `062`.
Paced cycle 3 (3 Dec) report: pull requests handled 1 (#23 part-4b verdict commented; no other new or updated pull request or fork branch);
merged to `main`: none (`main` = `48050d3`, unchanged; nothing gateable: every finished branch carries tags awaiting audit); assertions proved: 0 new (438);
agents started by me: 0; lane B finished `060j` (audit c9); brief queued: `062-audit-r23-b` (CQYY, 2P4M). Queue unclaimed: `061`, `062`.
Paced cycle 2 (3 Dec) report: pull requests handled 5 (#35 merged to `main` = `48050d3`; ruling-31 comments on drafts #33, #34; #23 part-4a
verdict commented; #2 new tip acknowledged); merged to `main`: #35; assertions proved: 0 new (438; nothing gated, all finished prover
branches await audit); agents started by me: 0; briefs queued: `060j-audit-c9-yujin-23e` (#23 part 4b), `061-audit-r23-a` (8 own tags).
Paced cycle 1 (3 Dec) report: pull requests handled 4 (#32 merged to `main`; #33, #34 gated and merged into integration, commented;
#23 part-3 verdict commented); merged to `main`: #32 (`3dadc85`); PR #35 opened for gated `8fdc590`; assertions proved: 7 merged (431 -> 438:
FZQQ, 27T8, XXQK, N9P5, Q4NA, 4OFD, AGPB; audit r22-a all APPROVE); agents started by me: 0; brief queued: `060i-audit-c8-yujin-23d`.
Cycles 2-9: see STATUS_LOG.md / git history of this file.
Lane B finished since cycle 1: `audit-c2-yujin-defs`, `audit-c3-yujin-defs` (cycle 7 intake), `audit-c1-planar` (report `/home/user/reports/audit-c1-planar.md`).

## Finished, not merged

- `frontier-nonbacktracking-recurrence` @ `1a3f0ed` (0MK8): approved, fails the gate on `local macro`
  (`PercLib/Combinatorics/NonbacktrackingRecurrence.lean` lines 98, 379). Needs fix branch (inline the notations, statements unchanged).
- `work/p-c-U5MC` @ `597f8b6` (U5MC, BLNL; defs `thetaBond`, `criticalProbBond`, `oneArmBond`, ...): audit r23-a C APPROVE WITH CHANGES,
  one required change needing a prover: bridge `oneArmBond` to existing `armEvent` (`Models/Planar/Arms/Defs.lean`, Tejas's area: bridge
  lemma in our file only). Fix brief not yet written. Follow-up after C merges: restate IU3W/JQLC (merged) through `criticalProbBond`/`thetaBond` (up to rfl).
- Briefed in `062-audit-r23-b` (cycle 3): `p-d-CQYY` (CQYY @ `526bde8`), `p-a-2P4M` (2P4M @ `aa0fab5`).
- YXL0 set aside by prover slot a (`/home/user/reports/hard/YXL0.md`: needs new spin/Gaussian definitions; scoping only).
- `work/p-b-Z4JP` @ `6d15a35` (Z4JP, WSKG): audit r20-b A APPROVE WITH CHANGES, change 1 blocking and needs judgement (move
  `permuteHilbertBasis` + API to new `PercLib/Analysis/PermuteHilbertBasis/Defs.lean`); fix brief not yet written. TVM9/MTYL merged cycle 6.

## In flight / claims

- Lane B done: `060i`, `060j`, `061`. Queued unclaimed, in order: `060k-audit-c10-tom-2a` (PR #2 part 1: `Lace/Basic.lean`, `Lace/Expansion/Defs.lean`), `062-audit-r23-b` (2 own tags).
- PR #2 now `af74d50`: 182 files, +34k, 45 defs, ~50 tags (mostly `Percolation/Bond/Lace`); part 1 asks the auditor for a split of the rest.
- Task board 3 Dec cycle 4: `largest-component-power-tail` -> done (JZ89 proved); `check_tasks.py` clean, 13 open.
- Task board 3 Dec cycle 3: `check_tasks.py` clean, 14 open.
- Task board (cycle 5, `8f875be`): of the 7 non-lrp claimed tasks, 6 are `proved` in the manifest (R3I9, D106, UNJ6, HQ6X, GGH2, YPNG)
  and moved to `done/`; `countable-closed-product` (QH7Q, unformalised, no branch activity) released to `open/`. `claimed/` now holds
  only the three held lrp ports. `check_tasks.py` clean, 16 open. `work/p-a-YXL0` = `62815b5` (prover slot a, no commits yet).
- Launcher `tag-*` claims: self-directed provers (PROVER-CHARTER).

## Queue (`/home/user/reports/queue/`)

Next lane-B briefs (ruling 30: one slot, collaborators first): queued `060k`, `062`; then PR #2 parts 2+; U5MC bridge fix; then Tejas's tags PR when it comes; (3) Z4JP move fix (r20-b A.1, A.2);
(4) 0MK8 macro fix; (5) PR #2 definition audit; (6) ruling 27 wiki briefs; (7) restock, planar map, `tasks/areas/long-range.md`
listing of the merged #13-#19, `docs/reviews/pr-{13,15,17,20,22}.md` from audits c2/c3, check_d35 label regex, integrate.sh culprit parsing.
Prover drain only (ruling 21): `420`-`423` in queue. Held: `HOLD-060/205/210/220/230/371` (ruling 18b).

## Held items

- Port packages (ruling 18b). MDB8 follow-up (move `ConvexOrder`/`UnifIntegrableAlong` to Defs). XMYD follow-up
  (`HierarchicalLayers.pairLevel` via `level`).

## For ARCHITECT

- Cycle 4: I pushed `work/p-c-IU3W-fix` (`3c633dd`) to origin against rule 1 (only the integration branch). It is merged via the gated batch; please delete the remote branch.

- `/home/user/reports/hard/`: `YXL0.md` (hierarchical-runaway spin comparison; needs new definitions, set aside by slot a).
- 3 Dec: integrate.sh blamed `pr/34` for `error: PercLib.lean:1:0: import X failed, environment already contains 'N' from Y`;
  the culprit is the branch adding X (here FZQQ). Teach the culprit parser that message (tooling brief when the slot is free).
- Cycle 6: lane B finished `050a` (r20-b); check_d35 label regex gives false positives on maths in headers (TVM9).
- Cycle 5: still nothing claimed by lane B; six audit requests (9 tags) plus `050a` and the Yujin stack wait on audits, so nothing can reach `main`.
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
