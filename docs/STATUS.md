# Status

Updated 4 December 2026. Older history: [STATUS_LOG.md](STATUS_LOG.md) and the git history of this file.

## Progress

- Work lands on the integration branch `claude/zen-lovelace-rvlcw2` and reaches `main` through
  pull requests with green CI (gate, kernel replay, scripts, wiki).
- Last assertion count (manifest at `ad2c27a`): **444 wiki assertions proved**; of the rest,
  253 are ready (all prerequisites proved) and 699 are blocked. See [FRONTIER.md](FRONTIER.md).
- 4 December: merged on the integration branch the BFS generation and moment stack (#20-#23),
  the task-board pull requests #41-#45, #47, #49, #52, #62-#68, and wiki house-style revisions
  #46, #48, #50, #51, #53-#60.
- Task board: see [`tasks/`](../tasks/README.md) for open, claimed and finished tasks.

## Collaborators

| Contributor | Area | Recent pull requests |
|---|---|---|
| yujinhkim | BFS exploration, generation and moment bounds | #13-#23 (merged) |
| TejasO2 | planar percolation (RSW, arm events, separation) | #11, #12, #30 (merged); #33, #34 (content merged via #35, closed) |
| Codex agents (`work/codex-pub-*` branches) | task-board tasks, Tau Ceti ports, wiki revisions | #41-#68 (most merged) |

## Open pull requests

| PR | Branch | Subject | State |
|---|---|---|---|
| #2 | `work/lace-foundations` | canonical lace expansion and the critical bootstrap | definition review in progress |
| #61 | `work/codex-pub-apple-ordered-product-association` | `ordered-product-association` wiki revision | draft |
