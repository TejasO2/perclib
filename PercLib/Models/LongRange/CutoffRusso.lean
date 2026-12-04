/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-11-26. Mathematical reference: T. Hutchcroft, *Critical long-range
percolation I*, arXiv:2508.18807v1, Section I.1 (the cut-off family). No upstream code is copied.
-/
module

public import PercLib.Models.LongRange.CutoffPowerLaw
public import PercLib.Probability.Russo
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Russo's formula along the cut-off power-law family

On a finite set `E` of edges of `ℤ^d`, the edge probabilities of the cut-off power-law model
`q_{β,r}(e) = 1 - exp(-β J_r(e))` are differentiable in `r` away from the finitely many
corners `r = N(x - y)`, so the finite Russo formula applies there: for an increasing event `A`,
`d/dr P_{β,r}(A) = ∑_{e ∈ E} (d/dr q_{β,r}(e)) P_{β,r}(e is pivotal for A)`. The corners form a
countable set, so the identity holds for Lebesgue-almost every `r`.

## Main results

* `hasDerivAt_cutoffPowerLaw_intensityProfile`: each edge probability is differentiable off its
  corner (on the diagonal it is identically zero).
* `hasDerivAt_prodBernoulli_cutoffPowerLaw`: Russo's formula at every non-corner `r`.
* `ae_hasDerivAt_prodBernoulli_cutoffPowerLaw`: Russo's formula for almost every `r`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal unitInterval

namespace PercLib.Models.LongRange

open PercLib.Percolation.Bond PercLib.Probability PercLib.Analysis

/-- Off its corner, the cut-off power-law edge probability `r ↦ q_{β,r}(e)` is differentiable.
On the diagonal it is identically zero. -/
theorem hasDerivAt_cutoffPowerLaw_intensityProfile {d : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ModelNorm (Fin d → ℝ)) (β : ℝ≥0) (e : Sym2 (Fin d → ℤ)) {r : ℝ}
    (hr : ∀ x y, s(x, y) = e → x ≠ y → r ≠ N (Int.cast ∘ (x - y))) :
    HasDerivAt (fun r => (intensityProfile
        (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e : ℝ))
      (deriv (fun r => (intensityProfile
        (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e : ℝ))
        r) r := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      have h : (fun r => (intensityProfile
          (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β s(x, x) : ℝ)) =
          fun _ => 0 := by
        funext r
        simp [intensityProfile, cutoffKernel_def]
      rw [h]
      exact (hasDerivAt_const r (0 : ℝ)).congr_deriv (by simp)
    · exact ((cutoffPowerLawDerivative d α N β r x y hα hxy
        (hr x y rfl hxy)).2.differentiableAt).hasDerivAt

/-- Russo's formula for a finite edge set and an arbitrary edge-probability family
`r ↦ q r e`, differentiable at `r` on every edge of `E`. -/
theorem hasDerivAt_prodBernoulli_finset {V : Type*} (q : ℝ → Sym2 V → I)
    (E : Finset (Sym2 V)) {A : Set (Set E)} (hA : IsUpperSet A) {r : ℝ}
    (hq : ∀ e ∈ E, HasDerivAt (fun r => (q r e : ℝ)) (deriv (fun r => (q r e : ℝ)) r) r) :
    HasDerivAt (fun r => (prodBernoulli fun e : E => q r e).real A)
      (∑ e : E, deriv (fun r => (q r e : ℝ)) r *
        (prodBernoulli fun e : E => q r e).real {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}) r := by
  have h := FiniteProfile.event_real_hasDerivWithinAt (fun (e : E) r => (q r e : ℝ))
    (fun e => deriv (fun r => (q r e : ℝ)) r) r (fun e => hq e e.2)
    (fun r (e : E) => q r e) univ (fun _ => rfl) (fun _ _ _ => rfl) hA
  exact hasDerivWithinAt_univ.1 h

/-- **Russo's formula along the cut-off family**, at every `r` that is not a corner of an
edge of the finite edge set `E`: for an increasing event `A` of configurations of `E`,
`d/dr P_{β,r}(A) = ∑_{e ∈ E} (d/dr q_{β,r}(e)) P_{β,r}(e is pivotal for A)`. -/
theorem hasDerivAt_prodBernoulli_cutoffPowerLaw {d : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ModelNorm (Fin d → ℝ)) (β : ℝ≥0) (E : Finset (Sym2 (Fin d → ℤ)))
    {A : Set (Set E)} (hA : IsUpperSet A) {r : ℝ}
    (hr : ∀ x y, s(x, y) ∈ E → x ≠ y → r ≠ N (Int.cast ∘ (x - y))) :
    HasDerivAt (fun r => (prodBernoulli fun e : E =>
        intensityProfile (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real A)
      (∑ e : E, deriv (fun r => (intensityProfile
          (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1 : ℝ)) r *
        (prodBernoulli fun e : E => intensityProfile
          (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real
          {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}) r := by
  refine hasDerivAt_prodBernoulli_finset (V := Fin d → ℤ)
    (fun r => intensityProfile (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β)
    E hA fun e he => ?_
  exact hasDerivAt_cutoffPowerLaw_intensityProfile hα N β e
    fun x y hxy hne => hr x y (hxy ▸ he) hne

/-- The corners `N(x - y)` of the cut-off family form a Lebesgue-null set. -/
theorem ae_ne_cutoff_corner {d : ℕ} (N : ModelNorm (Fin d → ℝ)) :
    ∀ᵐ r ∂(volume : Measure ℝ), ∀ x y : Fin d → ℤ, r ≠ N (Int.cast ∘ (x - y)) := by
  have hc : (range fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      N (Int.cast ∘ (p.1 - p.2))).Countable := countable_range _
  filter_upwards [hc.ae_notMem volume] with r hr x y h
  exact hr ⟨(x, y), h.symm⟩

/-- **Russo's formula along the cut-off family**, for Lebesgue-almost every `r`. -/
theorem ae_hasDerivAt_prodBernoulli_cutoffPowerLaw {d : ℕ} {α : ℝ} (hα : 0 < α)
    (N : ModelNorm (Fin d → ℝ)) (β : ℝ≥0) (E : Finset (Sym2 (Fin d → ℤ)))
    {A : Set (Set E)} (hA : IsUpperSet A) :
    ∀ᵐ r ∂(volume : Measure ℝ),
      HasDerivAt (fun r => (prodBernoulli fun e : E =>
          intensityProfile (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real A)
        (∑ e : E, deriv (fun r => (intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1 : ℝ)) r *
          (prodBernoulli fun e : E => intensityProfile
            (cutoffKernel N (powerLawProfile (1 / (d + α)) (d + α)) r) β e.1).real
            {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}) r := by
  filter_upwards [ae_ne_cutoff_corner N] with r hr
  exact hasDerivAt_prodBernoulli_cutoffPowerLaw hα N β E hA fun x y _ _ => hr x y

end PercLib.Models.LongRange
