/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterLaw
public import PercLib.Percolation.Bond.IntensityMonotone
public import PercLib.Percolation.Bond.Sharpness
public import PercLib.Percolation.Bond.Wiring.Collapse
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Subcritical analyticity

## Main results

The complex open and closed edge weights are controlled by the real Bernoulli weights
at intensity `b ≥ ‖z‖`, with the same factor `exp ((b - z.re) * j)` for both states.
Consequently, the product of the comparison factors is controlled by the sum of the
edge intensities.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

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
    simpa only [w, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj] using
      mul_le_mul_of_nonneg_right hb hj
  have hseries : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  have hsub : 1 - Complex.exp (-w) = Complex.exp (-w) * (Complex.exp w - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change ‖1 - Complex.exp (-w)‖ ≤ _
  rw [hsub, Complex.norm_mul]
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
  rw [Complex.norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
  by_cases he : e ∈ A
  · simpa only [ite_eq_left he] using norm_openEdgeWeight_le z (j e).coe_nonneg hb
  · simpa only [ite_eq_right he] using (norm_closedEdgeWeight z (j e) b).le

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
  rw [Complex.norm_mul, norm_closedEdgeWeight z B b, mul_add, Real.exp_add]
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

/-- The polynomial in the internal edge weights times the closed-boundary exponential
is holomorphic for every complex intensity. -/
theorem differentiable_edgeWeight_sum_mul_closed {E : Type*} [DecidableEq E]
    (S : Finset E) (C : Finset (Finset E)) (j : E → ℝ≥0) (B : ℝ) :
    Differentiable ℂ (fun z =>
      (∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
        else Complex.exp (-(z * (j e : ℂ)))) * Complex.exp (-(z * (B : ℂ)))) := by
  apply Differentiable.mul
  · apply Differentiable.fun_sum
    intro A _
    apply Differentiable.fun_finsetProd
    intro e _
    by_cases he : e ∈ A
    · simp only [ite_eq_left he]
      fun_prop
    · simp only [ite_eq_right he]
      fun_prop
  · fun_prop

/-- A summable majorant on a complex neighborhood gives real analyticity of the
real part of the summed configuration weights. -/
theorem analyticAt_re_tsum_of_summable_majorant {ι : Type*} {F : ι → ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) {β : ℝ} (hβ : (β : ℂ) ∈ U) {a : ι → ℝ}
    (ha : Summable a) (hF : ∀ i, Differentiable ℂ (F i))
    (hbound : ∀ i z, z ∈ U → ‖F i z‖ ≤ a i) :
    AnalyticAt ℝ (fun x : ℝ => (∑' i, F i x).re) β :=
  ((Complex.differentiableOn_tsum_of_summable_norm ha
    (fun i => (hF i).differentiableOn) hU hbound).analyticOnNhd hU _ hβ).re_ofReal

/-- The boundary factor of a prescribed cluster is the exponential of its total boundary
intensity. The internal factor depends on the edges within the prescribed set. -/
theorem law_cluster_eq_mul_exponential_boundary {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) {x : V} {C : Set V} (hx : x ∈ C)
    (hJ : Summable fun p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} =>
      (J s(p.1.1, p.1.2) : ℝ)) :
    law (intensityProfile J β) {ω | cluster ω x = C} =
      law (intensityProfile J β) {ω | ∀ y ∈ C, ω ∈ localConn C x y} *
        ENNReal.ofReal (Real.exp (-(β : ℝ) *
          ∑' p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, (J s(p.1.1, p.1.2) : ℝ))) := by
  rw [law_cluster_eq_eq_mul _ hx]
  have hset : {ω : Config V | ∀ u ∈ C, ∀ v ∉ C, s(u, v) ∉ ω} =
      {ω | ∀ p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, s(p.1.1, p.1.2) ∉ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h p => h p.1.1 p.2.1 p.1.2 p.2.2,
      fun h u hu v hv => h ⟨(u, v), hu, hv⟩⟩
  rw [hset, law_all_closed_exponential _ (injective_sym2_mk_boundary C) J β hJ]

/-- Sprinkling a single edge out of an isolated root gives a lower bound on the
increase in the two-point function. -/
theorem tau_add_law_isolated_mul_le_tau_intensity_add {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β δ : ℝ≥0) {x y : V} (hxy : x ≠ y) :
    tau (intensityProfile J β) x y +
        law (intensityProfile J β) {ω | cluster ω x = {x}} *
          law (intensityProfile J δ) {ω | s(x, y) ∈ ω} ≤
      tau (intensityProfile J (β + δ)) x y := by
  classical
  let A : Set (Config V) := {ω | cluster ω x = {x}}
  let B : Set (Config V) := {ω | s(x, y) ∈ ω}
  have hB : MeasurableSet B := PercLib.Probability.measurableSet_mem _
  have hA : MeasurableSet A := measurableSet_setOf_cluster_eq x {x}
  have hdis : Disjoint (conn x y ×ˢ (Set.univ : Set (Config V))) (A ×ˢ B) := by
    refine Set.disjoint_left.mpr fun ω hconn hiso => hxy.symm ?_
    have hymem := (mem_cluster_iff ω.1 x y).2 hconn.1
    rw [show cluster ω.1 x = {x} from hiso.1] at hymem
    exact Set.mem_singleton_iff.mp hymem
  have hUnion : Measurable (fun ω : Config V × Config V => ω.1 ∪ ω.2) :=
    measurable_fst.union measurable_snd
  unfold tau
  rw [law_intensityProfile_add, Measure.map_apply hUnion (measurableSet_conn x y)]
  let P := (law (intensityProfile J β)).prod (law (intensityProfile J δ))
  calc
    _ = P ((conn x y ×ˢ Set.univ) ∪ (A ×ˢ B)) := by
      rw [measure_union hdis (hA.prod hB), Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one]
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      rcases hω with hω | hω
      · exact conn_mono subset_union_left hω.1
      · exact mem_conn_of_mem hxy (Or.inr hω.2)

/-- At a subcritical intensity the common susceptibility of a transitive model supplies
a uniform finite bound for all roots. -/
theorem exists_nnreal_bound_chi_of_lt_rootCriticalIntensity {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {o : V} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < rootCriticalIntensity J o) :
    ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M := by
  have hfin := (chi_lt_top_of_lt_rootCriticalIntensity J hT hJ hb).ne
  refine ⟨(chi (intensityProfile J b) o).toNNReal, fun x => ?_⟩
  rw [chi_eq_of_transitive J hT b x o, ENNReal.coe_toNNReal hfin]

end PercLib.Percolation.Bond
