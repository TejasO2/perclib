/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-! # Subcritical analyticity

## Main results

The complex open and closed edge weights are controlled by the real Bernoulli weights
at intensity `b ≥ ‖z‖`, with the same factor `exp ((b - z.re) * j)` for both states.
Consequently, the product of the comparison factors is controlled by the sum of the
edge intensities.
-/

@[expose] public section

namespace PercLib.Percolation.Bond

/-- The closed-edge comparison is exact. -/
theorem norm_closedEdgeWeight (z : ℂ) (j b : ℝ) :
    ‖Complex.exp (-(z * (j : ℂ)))‖ =
      Real.exp ((b - z.re) * j) * Real.exp (-(b * j)) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

/-- Bounding the norm of the open-edge weight at a complex intensity by its value at
a larger real intensity uses the nonnegative power series of `exp - 1`. -/
theorem norm_openEdgeWeight_le (z : ℂ) {j b : ℝ} (hj : 0 ≤ j) (hb : ‖z‖ ≤ b) :
    ‖1 - Complex.exp (-(z * (j : ℂ)))‖ ≤
      Real.exp ((b - z.re) * j) * (1 - Real.exp (-(b * j))) := by
  let w : ℂ := z * (j : ℂ)
  have hw : ‖w‖ ≤ b * j := by
    simpa only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj] using
      mul_le_mul_of_nonneg_right hb hj
  have hseries : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  have hsub : 1 - Complex.exp (-w) = Complex.exp (-w) * (Complex.exp w - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change ‖1 - Complex.exp (-w)‖ ≤ _
  rw [hsub, norm_mul]
  change ‖Complex.exp (-(z * (j : ℂ)))‖ * ‖Complex.exp w - 1‖ ≤ _
  rw [norm_closedEdgeWeight z j b, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc
    Real.exp (-(b * j)) * ‖Complex.exp w - 1‖ ≤
        Real.exp (-(b * j)) * (Real.exp (b * j) - 1) :=
      mul_le_mul_of_nonneg_left (hseries.trans (sub_le_sub_right (Real.exp_le_exp.mpr hw) _))
        (Real.exp_pos _).le
    _ = 1 - Real.exp (-(b * j)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end PercLib.Percolation.Bond
