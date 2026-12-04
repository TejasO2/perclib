---
id: tau-ceti-ports
title: Tau Ceti ports
difficulty: medium
kind: interface
labels: []
---

# Tau Ceti ports

## Goal
PercLib now depends on Tau Ceti (`https://github.com/TauCetiProject/TauCeti`, tag `v4.36.0`,
see `docs/CHANGES.md`). Wherever a PercLib declaration duplicates one that Tau Ceti has at
that tag, use theirs; where ours is the interface the library is built on (the bond
percolation model), keep ours and add a bridge lemma. The aim is less duplicated mathematics,
with no change to any statement the wiki tags depend on.

## Target
Search Tau Ceti at `v4.36.0` (`.lake/packages/TauCeti` after `lake exe cache get`; the
repository is also at the URL above) for each of the areas below, **by statement, not by
name** (the same fact is often stated with different hypotheses or in a different
namespace). Check at least:

1. Cramér–Rao bound and Fisher information.
2. Comparison for damped linear ODEs.
3. Brownian bridge.
4. `bondPercolation` (the bond percolation model and its product law).
5. Method of moments.
6. Regular variation (Karamata-type statements).
7. Gronwall-type bounds.

A first survey, to be checked and not trusted: Tau Ceti has no Fisher-information code (only
Fisher–Snedecor distributions) and no Brownian bridge; it has no bond percolation model;
for the method of moments it has `ProbabilityMeasure.tendsto_of_tendsto_integral_pow`
(real line, compactly supported limit), whereas `PercLib/Probability/MomentConvergence.lean`
treats laws on a compact `K ⊆ ℝ^d` and random measures, so the statements differ; it has
`TauCeti/Analysis/ODE/Gronwall.lean`, `ScalarComparison.lean` and `ScalarLinear.lean`
(comparison on intervals), which PercLib's ODE files may be able to use inside proofs. The
survey may have missed duplicates: search again with the statements in hand.

For every case, decide one of:
- **replace**: our declaration duplicates theirs, so prove ours from theirs (or delete it and
  repoint its users) if it is untagged;
- **bridge**: ours is the interface (for the bond percolation model, always this); add a
  lemma that identifies ours with the corresponding Tau Ceti notion, leave ours in place;
- **keep**: the statements genuinely differ; say why.

A tagged declaration (`@[tag "XXXX"]`) is never changed and never deleted. If a tagged
statement duplicates a Tau Ceti one, keep it, give it a proof from theirs if that is possible
without changing the statement, and otherwise add a bridge lemma. An untagged declaration may
be deprecated (`@[deprecated ... (since := "2026-12-04")]`) with a bridge instead of deleted
when other work may use it. Never change a `def`'s meaning without a maintainer's review.

## Owned files
One pull request per area (the seven above, plus any further duplicate found, each its own
pull request). A pull request may change only the files of its own area, the files that use
the replaced declarations, and one import line per new module in `PercLib.lean`; move this
task file to `tasks/done/` only in the last pull request.

## Allowed inputs
All of PercLib, Tau Ceti at `v4.36.0`, mathlib at the pin of `lake-manifest.json`.

## Stop condition
Each area has a decision (replace, bridge or keep) recorded in its pull request, replaced
and bridged cases are built with `--wfail`, and `scripts/gate.sh` passes. Stop and report if
a replacement would need a tagged statement to change.

## Hand-off
Branch from `claude/zen-lovelace-rvlcw2` and open each pull request **against that branch**,
not `main`. The description lists every case examined (our declaration, theirs, file paths),
the decision taken and why, and the gate result.
