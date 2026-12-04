# Changes affecting contributors

Entries are newest first. Each says what changed upstream or in the library interface and
what a contributor with a local branch must do.

## 2026-12-04: Lean v4.36.0, new Mathlib pin, Tau Ceti dependency

**Toolchain and pins.** The pins are those of Tau Ceti's tag `v4.36.0`
(commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, its `lake-manifest.json`).

| | old | new |
|---|---|---|
| Lean (`lean-toolchain`) | `v4.35.0` | `v4.36.0` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `dfa4f381` | `054b228c` |
| LeanSearchClient | `d6b4c7be` | `4fb58e74` |
| importGraph | `a41f0e9a` | `8370c640` |
| proofwidgets | `df72b022` | `2f0f3520` |
| aesop | `4a174c49` | `66ff77cf` |
| Qq | `dce0ad79` | `ff055a2f` |
| batteries | `66e46918` | `b4b25a38` |
| Cli | `c24fe607` (`v4.35.0`) | `50810f72` (`v4.36.0`) |

**New dependency.** `lakefile.toml` now requires Tau Ceti
(`https://github.com/TauCetiProject/TauCeti`) at the tag `v4.36.0`. PercLib may import
`TauCeti.*` modules; `scripts/check_import_closure.py` accepts Tau Ceti as an upstream next to
Lean and Mathlib (and rejects imports from any other package), and the axiom audit applies the
same three-axiom allowlist to everything a PercLib constant reaches through Tau Ceti.

**Upstream change that matters most.** Mathlib now defines `Set α` as a structure
(`Set.ofPred` / `Set.Mem`) instead of `α → Prop`. Proofs may no longer use the definitional
equality `Set α = α → Prop`. In practice:
- set equalities and `s =ᵐ[μ] t` unfold to `↔`, not to an equality of propositions: drop
  `propext` (`refine propext ?_` becomes `refine ?_`);
- `fun x hx => hx.1` against a set that is still a metavariable fails; write
  `fun x hx => by exact hx.1` or give the set;
- give `⊆` between set-builder sets with `Set.ofPred_subset_ofPred_of_imp`, not a bare lambda;
- `convert measure_empty` should be `convert measure_empty using 2` before `ext`;
- `Summable.subtype` takes a predicate: `hf.subtype (· ∈ s)`;
- the measurable structure on `Set ι` is transported along `MeasurableEquiv.setOfPred`
  (`(ι → Prop) ≃ᵐ Set ι`), e.g. to use `measurableCylinders`.

Other renames met in PercLib: the `ENNReal.tsum_*` / `ENNReal.le_tsum` / `ENNReal.sum_le_tsum`
lemmas are deprecated for the generic ones (`le_tsum` now takes the function explicitly:
`le_tsum _ a`), `ENNReal.summable` → `CompleteLattice.summable`, `ENNReal.tsum_eq_zero` →
`tsum_eq_zero_iff`, `nnnorm_*` → `nnNorm_*`, `enorm_*` → `eNorm_*`, `setOf` → `ofPred` in lemma
names, `Nat.strong_induction_on`'s case is named `ind`, `Matrix.mul_apply` and
`Matrix.one_apply` are protected.

**PercLib declarations.** No PercLib declaration was renamed, and no statement changed
(tagged or not); all changes are inside proofs, plus the import-closure script.

**Tau Ceti ports.** Declarations that duplicate ones in Tau Ceti are being replaced by theirs
(or bridged) in separate pull requests; see `tasks/open/tau-ceti-ports.md`. Tagged
declarations are never changed or deleted: they are deprecated with a bridge lemma instead.

**When this reaches `main`.** This change merges to `main` no earlier than 2026-12-08 00:00 UTC
(announced 2026-12-04, plus three full days). Open pull requests will be brought onto the new
pin by the maintainers; contributors need not rebase them for this change.

**What to do with a local branch.** After merging `main`, run `lake exe cache get` (it
downloads Mathlib's build for the new pin; do not build Mathlib from source), then
`lake build`. Expect the breakage listed above in your own proofs.
