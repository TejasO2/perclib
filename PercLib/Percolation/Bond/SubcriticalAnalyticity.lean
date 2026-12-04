/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.NNReal.Basic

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

/-- The comparison for a finite configuration costs only the sum of all edge intensities. -/
theorem norm_finset_edgeWeight_prod_le {E : Type*} [DecidableEq E] (S A : Finset E)
    (j : E → ℝ≥0) (z : ℂ) {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
      else Complex.exp (-(z * (j e : ℂ)))‖ ≤
      Real.exp ((b - z.re) * ∑ e ∈ S, (j e : ℝ)) *
        ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
          else Real.exp (-(b * (j e : ℝ))) := by
  classical
  rw [norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => ?_
  by_cases he : e ∈ A
  · simpa only [if_pos he] using norm_openEdgeWeight_le z (j e).coe_nonneg hb
  · simpa only [if_neg he] using (norm_closedEdgeWeight z (j e) b).le

/-- Summing over any family of internal configurations and imposing a closed boundary
retains the same exponential penalty in the internal plus boundary intensity. -/
theorem norm_edgeWeight_sum_mul_closed_le {E : Type*} [DecidableEq E] (S : Finset E)
    (C : Finset (Finset E)) (j : E → ℝ≥0) (z : ℂ) (B : ℝ) {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖(∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
      else Complex.exp (-(z * (j e : ℂ)))) * Complex.exp (-(z * (B : ℂ)))‖ ≤
      Real.exp ((b - z.re) * ((∑ e ∈ S, (j e : ℝ)) + B)) *
        ((∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
          else Real.exp (-(b * (j e : ℝ)))) * Real.exp (-(b * B))) := by
  classical
  rw [norm_mul, norm_closedEdgeWeight z B b, mul_add, Real.exp_add]
  calc
    _ ≤ (∑ A ∈ C, ‖∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
        else Complex.exp (-(z * (j e : ℂ)))‖) *
          (Real.exp ((b - z.re) * B) * Real.exp (-(b * B))) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ (∑ A ∈ C, Real.exp ((b - z.re) * ∑ e ∈ S, (j e : ℝ)) *
          ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
            else Real.exp (-(b * (j e : ℝ)))) *
          (Real.exp ((b - z.re) * B) * Real.exp (-(b * B))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun A _ => norm_finset_edgeWeight_prod_le S A j z hb
    _ = _ := by rw [← Finset.mul_sum]; ring

end PercLib.Percolation.Bond
