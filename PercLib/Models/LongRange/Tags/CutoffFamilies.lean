/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the finite-edge Russo formula along the cut-off power-law family.
All mathematical inputs are proved in the imported modules. Mathematical reference:
T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, Section I.1.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Models.LongRange.CutoffRusso

/-!
# Cut-off families: correspondence

Wiki correspondence for Russo's formula on a finite edge set along the cut-off family.

## Main results

* `cutoffPowerLaw_finite_russo`
-/

@[expose] public section
noncomputable section
open MeasureTheory PercLib.Percolation.Bond PercLib.Probability PercLib.Analysis
open scoped NNReal

namespace PercLib.Models.LongRange

/-- On a finite set `E` of edges of `ℤ^d`, with independent edges open with the cut-off
power-law probabilities `q_{β,r}(e) = 1 - exp(-β J_r(e))` (`a = d + α`, `α > 0`), and for an
increasing event `A`: at every `r` other than the corners `r = N(x - y)` of the edges of `E`,
and hence for Lebesgue-almost every `r`, the probability of `A` is differentiable in `r` with
`d/dr P_{β,r}(A) = ∑_{e ∈ E} (d/dr q_{β,r}(e)) P_{β,r}(e is pivotal for A)`, pivotality being
tested with `e` forced open and forced closed. -/
@[tag "4OFD"]
theorem cutoffPowerLaw_finite_russo {d : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ModelNorm (Fin d → ℝ)) (β : ℝ≥0) (E : Finset (Sym2 (Fin d → ℤ)))
    {A : Set (Set E)} (hA : IsUpperSet A) :
    (∀ r : ℝ, (∀ x y, s(x, y) ∈ E → x ≠ y → r ≠ N (Int.cast ∘ (x - y))) →
      HasDerivAt (fun r => (prodBernoulli fun e : E =>
          intensityProfile (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real A)
        (∑ e : E, deriv (fun r => (intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1 : ℝ)) r *
          (prodBernoulli fun e : E => intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real
            {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}) r) ∧
    ∀ᵐ r ∂(volume : Measure ℝ),
      HasDerivAt (fun r => (prodBernoulli fun e : E =>
          intensityProfile (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real A)
        (∑ e : E, deriv (fun r => (intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1 : ℝ)) r *
          (prodBernoulli fun e : E => intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real
            {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}) r :=
  ⟨fun _ hr => hasDerivAt_prodBernoulli_cutoffPowerLaw hα N β E hA hr,
    ae_hasDerivAt_prodBernoulli_cutoffPowerLaw hα N β E hA⟩

end PercLib.Models.LongRange
