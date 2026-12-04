/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.FiniteGraph

/-!
# Mean susceptibility of Erdős–Rényi graphs

## Main results

* `sum_chi_div_le_of_completeGraph`: the subcritical bound for the uniform average over roots.
-/

@[expose] public section

noncomputable section

open PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.Models

/-- The complete-graph susceptibility bound survives averaging over roots.
For `n = 0` the sum is empty and its quotient by zero in `ℝ≥0∞` is zero. -/
theorem sum_chi_div_le_of_completeGraph (n : ℕ) (q : Sym2 (Fin n) → unitInterval)
    (p : unitInterval) (hq : ∀ v w, v ≠ w → q s(v, w) = p)
    (hp : ((n - 1 : ℕ) : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) < 1) :
    (∑ x, chi q x) / n ≤ (1 - ((n - 1 : ℕ) : ℝ≥0∞) *
      (unitInterval.toNNReal p : ℝ≥0∞))⁻¹ := by
  let C : ℝ≥0∞ := (1 - ((n - 1 : ℕ) : ℝ≥0∞) *
    (unitInterval.toNNReal p : ℝ≥0∞))⁻¹
  calc
    (∑ x, chi q x) / n ≤ (∑ _ : Fin n, C) / n := by
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun x _ => chi_completeGraph_le n q p hq hp x
    _ = C * ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_eq_mul_inv]
      ac_rfl
    _ ≤ C := by simpa only [mul_one] using mul_le_mul_right (ENNReal.mul_inv_le_one n) C

end PercLib.Models
