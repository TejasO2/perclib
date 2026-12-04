/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors

Mathematical reference: I. Schur, J. Reine Angew. Math. 140 (1911), 1–28.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Schur's test on countable sets

The row and column weights are absorbed into counting measures with squared densities.
Tau Ceti's integral Schur estimate then gives the estimate for the sum of squares.

## Main results

* `ENNReal.tsum_sq_tsum_mul_le_of_schur`: the weighted square-sum bound.
* `lp.exists_schur_operator`: absolute convergence and the operator norm bound for real or complex
  kernels dominated by a nonnegative kernel.
* `lp.exists_schur_operator_of_row_col`: the estimate with unit weights.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

private theorem lintegral_sum_smul_dirac {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (r : Z → ℝ≥0) (f : Z → ℝ≥0∞) :
    ∫⁻ z, f z ∂(Measure.sum fun z => r z • Measure.dirac z) = ∑' z, (r z : ℝ≥0∞) * f z := by
  simp only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def,
    smul_eq_mul]

/-- Weighted Schur estimate for a nonnegative kernel on two countable sets. All series are
taken in the extended nonnegative reals, where divergence is represented by infinity. -/
theorem ENNReal.tsum_sq_tsum_mul_le_of_schur {X Y : Type*} [Countable X] [Countable Y]
    (K : X → Y → ℝ≥0∞) (p : X → ℝ≥0) (q : Y → ℝ≥0)
    (hp : ∀ x, p x ≠ 0) (hq : ∀ y, q y ≠ 0) (A B : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, K x y * q y) ≤ A * p x)
    (hcol : ∀ y, (∑' x, K x y * p x) ≤ B * q y) (g : Y → ℝ≥0∞) :
    (∑' x, (∑' y, K x y * g y) ^ 2) ≤ A * B * ∑' y, g y ^ 2 := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  let P (x : X) : ℝ≥0∞ := p x
  let Q (y : Y) : ℝ≥0∞ := q y
  let μ : Measure X := Measure.sum fun x => p x ^ 2 • Measure.dirac x
  let ν : Measure Y := Measure.sum fun y => q y ^ 2 • Measure.dirac y
  let k (x : X) (y : Y) := K x y * (P x)⁻¹ * (Q y)⁻¹
  let u (y : Y) := (Q y)⁻¹ * g y
  have hP (x : X) : P x * (P x)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simpa [P] using hp x) ENNReal.coe_ne_top
  have hQ (y : Y) : Q y * (Q y)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simpa [Q] using hq y) ENNReal.coe_ne_top
  have hμ (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑' x, P x ^ 2 * f x := by
    simp only [μ, lintegral_sum_smul_dirac, ENNReal.coe_pow, P]
  have hν (f : Y → ℝ≥0∞) : ∫⁻ y, f y ∂ν = ∑' y, Q y ^ 2 * f y := by
    simp only [ν, lintegral_sum_smul_dirac, ENNReal.coe_pow, Q]
  have hA (x : X) : ∫⁻ y, k x y ∂ν ≤ A := by
    rw [hν]
    have hterm (y : Y) : Q y ^ 2 * k x y = K x y * Q y * (P x)⁻¹ := by
      calc
        _ = K x y * Q y * (P x)⁻¹ * (Q y * (Q y)⁻¹) := by dsimp [k]; ring
        _ = _ := by rw [hQ, mul_one]
    simp only [hterm, ENNReal.tsum_mul_right]
    calc
      _ ≤ (A * P x) * (P x)⁻¹ := mul_le_mul_left (hrow x) _
      _ = A := by rw [mul_assoc, hP, mul_one]
  have hB (y : Y) : ∫⁻ x, k x y ∂μ ≤ B := by
    rw [hμ]
    have hterm (x : X) : P x ^ 2 * k x y = K x y * P x * (Q y)⁻¹ := by
      calc
        _ = K x y * P x * (Q y)⁻¹ * (P x * (P x)⁻¹) := by dsimp [k]; ring
        _ = _ := by rw [hP, mul_one]
    simp only [hterm, ENNReal.tsum_mul_right]
    calc
      _ ≤ (B * Q y) * (Q y)⁻¹ := mul_le_mul_left (hcol y) _
      _ = B := by rw [mul_assoc, hQ, mul_one]
  have hinner (x : X) :
      (∫⁻ y, k x y * u y ∂ν) = (∑' y, K x y * g y) * (P x)⁻¹ := by
    rw [hν, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro y
    calc
      _ = K x y * g y * (P x)⁻¹ * (Q y * (Q y)⁻¹) ^ 2 := by dsimp [k, u]; ring
      _ = _ := by rw [hQ, one_pow, mul_one]
  have hinput : (∫⁻ y, (u y) ^ 2 ∂ν) = ∑' y, g y ^ 2 := by
    rw [hν]
    apply tsum_congr
    intro y
    rw [show Q y ^ 2 * (u y) ^ 2 = g y ^ 2 * (Q y * (Q y)⁻¹) ^ 2 by dsimp [u]; ring,
      hQ, one_pow, mul_one]
  have houtput : (∫⁻ x, (∫⁻ y, k x y * u y ∂ν) ^ 2 ∂μ) =
      ∑' x, (∑' y, K x y * g y) ^ 2 := by
    rw [hμ]
    apply tsum_congr
    intro x
    rw [hinner]
    set s := ∑' y, K x y * g y
    rw [show P x ^ 2 * (s * (P x)⁻¹) ^ 2 = s ^ 2 * (P x * (P x)⁻¹) ^ 2 by ring,
      hP, one_pow, mul_one]
  have h := TauCeti.lintegral_rpow_lintegral_mul_le (μ := μ) (ν := ν) (k := k)
    (measurable_of_countable _).aemeasurable (g := u) (measurable_of_countable _).aemeasurable
    (p := 2) (by norm_num) (Filter.Eventually.of_forall hA) (Filter.Eventually.of_forall hB)
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_ofNat, hinput, houtput] using h

/-- Weighted Schur test for an operator whose entries are dominated by a nonnegative kernel.
The conclusion includes absolute convergence of each row and the operator norm bound.
The field may be either the reals or the complexes, so the estimate also applies to complex
kernels with phases and to real kernels with signs. -/
theorem lp.exists_schur_operator {X Y 𝕜 : Type*} [Countable X] [Countable Y]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (K : X → Y → 𝕜) (L : X → Y → ℝ≥0∞) (hK : ∀ x y, ‖K x y‖ₑ ≤ L x y)
    (p : X → ℝ≥0) (q : Y → ℝ≥0) (hp : ∀ x, p x ≠ 0) (hq : ∀ y, q y ≠ 0)
    (A B : ℝ≥0)
    (hrow : ∀ x, (∑' y, L x y * q y) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ y, (∑' x, L x y * p x) ≤ (B : ℝ≥0∞) * q y) :
    ∃ T : lp (fun _ : Y => 𝕜) 2 →L[𝕜] lp (fun _ : X => 𝕜) 2,
      (∀ f x, Summable (fun y => ‖K x y * f y‖) ∧ HasSum (fun y => K x y * f y) (T f x)) ∧
      ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) := by
  let toFun (f : lp (fun _ : Y => 𝕜) 2) (x : X) := ∑' y, K x y * f y
  have hin (f : lp (fun _ : Y => 𝕜) 2) : (∑' y, ‖f y‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := by
    have hs : HasSum (fun y => ‖f y‖ ^ 2) (‖f‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (lp.hasSum_norm (p := 2) (by norm_num) f)
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
  have hmajor (f : lp (fun _ : Y => 𝕜) 2) (x : X) :
      (∑' y, ‖K x y * f y‖ₑ) ≤ ∑' y, L x y * ‖f y‖ₑ := by
    refine tsum_le_tsum fun y => ?_
    rw [eNorm_mul]
    exact mul_le_mul_left (hK x y) _
  have hbound (f : lp (fun _ : Y => 𝕜) 2) :
      (∑' x, (∑' y, L x y * ‖f y‖ₑ) ^ 2) ≤ (A : ℝ≥0∞) * B * ‖f‖ₑ ^ 2 := by
    rw [← hin f]
    exact ENNReal.tsum_sq_tsum_mul_le_of_schur L p q hp hq A B hrow hcol _
  have habs (f : lp (fun _ : Y => 𝕜) 2) (x : X) : Summable fun y => ‖K x y * f y‖ := by
    apply tsum_eNorm_ne_top_iff_summable_norm.mp
    refine ne_top_of_le_ne_top ?_ (hmajor f x)
    intro hx
    have h := (le_tsum (fun z : X => (∑' y, L z y * ‖f y‖ₑ) ^ 2) x).trans (hbound f)
    rw [hx, ENNReal.top_pow (by decide)] at h
    have hf : (A : ℝ≥0∞) * B * ‖f‖ₑ ^ 2 ≠ ∞ := by
      simp only [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.coe_mul]
      exact ENNReal.coe_ne_top
    exact hf (top_le_iff.mp h)
  have hpartial (f : lp (fun _ : Y => 𝕜) 2) (s : Finset X) :
      ∑ x ∈ s, ‖toFun f x‖ ^ 2 ≤ (Real.sqrt ((A : ℝ) * (B : ℝ)) * ‖f‖) ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    calc
      _ ≤ ∑ x ∈ s, (∑' y, L x y * ‖f y‖ₑ) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ENNReal.pow_le_pow_left ?_
        exact eNorm_tsum_le_tsum_eNorm.trans (hmajor f x)
      _ ≤ ∑' x, (∑' y, L x y * ‖f y‖ₑ) ^ 2 := sum_le_tsum s
      _ ≤ (A : ℝ≥0∞) * B * ‖f‖ₑ ^ 2 := hbound f
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hmem (f : lp (fun _ : Y => 𝕜) 2) : Memℓp (toFun f) 2 :=
    memℓp_gen' fun s => by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hpartial f s
  let S : lp (fun _ : Y => 𝕜) 2 →ₗ[𝕜] lp (fun _ : X => 𝕜) 2 :=
    { toFun := fun f => ⟨toFun f, hmem f⟩
      map_add' := fun f g => by
        ext x
        change (∑' y, K x y * (f y + g y)) = toFun f x + toFun g x
        simp_rw [mul_add]
        exact (habs f x).of_norm.tsum_add (habs g x).of_norm
      map_smul' := fun c f => by
        ext x
        change (∑' y, K x y * (c * f y)) = c * toFun f x
        calc
          (∑' y, K x y * (c * f y)) = ∑' y, c * (K x y * f y) :=
            tsum_congr fun _ => mul_left_comm _ _ _
          _ = c * toFun f x := (habs f x).of_norm.tsum_mul_left c }
  have hSapply (f : lp (fun _ : Y => 𝕜) 2) (x : X) : S f x = toFun f x := rfl
  have hS (f : lp (fun _ : Y => 𝕜) 2) : ‖S f‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * ‖f‖ := by
    apply lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity)
    intro s
    simpa only [hSapply, ENNReal.toReal_ofNat, Real.rpow_ofNat] using hpartial f s
  refine ⟨S.mkContinuous _ hS, fun f x => ⟨habs f x, (habs f x).of_norm.hasSum⟩, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Schur's test with constant row and column weights. -/
theorem lp.exists_schur_operator_of_row_col {X Y 𝕜 : Type*} [Countable X] [Countable Y]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (K : X → Y → 𝕜) (A B : ℝ≥0)
    (hrow : ∀ x, (∑' y, ‖K x y‖ₑ) ≤ (A : ℝ≥0∞))
    (hcol : ∀ y, (∑' x, ‖K x y‖ₑ) ≤ (B : ℝ≥0∞)) :
    ∃ T : lp (fun _ : Y => 𝕜) 2 →L[𝕜] lp (fun _ : X => 𝕜) 2,
      (∀ f x, Summable (fun y => ‖K x y * f y‖) ∧ HasSum (fun y => K x y * f y) (T f x)) ∧
      ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) :=
  lp.exists_schur_operator K (fun x y => ‖K x y‖ₑ) (fun _ _ => le_rfl)
    (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) A B
    (by simpa only [ENNReal.coe_one, mul_one] using hrow)
    (by simpa only [ENNReal.coe_one, mul_one] using hcol)

/-- The weighted Schur test for a nonnegative real kernel. -/
theorem lp.exists_schur_operator_nnreal {X Y : Type*} [Countable X] [Countable Y]
    (K : X → Y → ℝ≥0) (p : X → ℝ≥0) (q : Y → ℝ≥0)
    (hp : ∀ x, p x ≠ 0) (hq : ∀ y, q y ≠ 0) (A B : ℝ≥0)
    (hrow : ∀ x, (∑' y, (K x y : ℝ≥0∞) * q y) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ y, (∑' x, (K x y : ℝ≥0∞) * p x) ≤ (B : ℝ≥0∞) * q y) :
    ∃ T : lp (fun _ : Y => ℝ) 2 →L[ℝ] lp (fun _ : X => ℝ) 2,
      (∀ f x, Summable (fun y => ‖(K x y : ℝ) * f y‖) ∧
        HasSum (fun y => (K x y : ℝ) * f y) (T f x)) ∧
      ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) :=
  lp.exists_schur_operator (fun x y => (K x y : ℝ)) (fun x y => (K x y : ℝ≥0∞))
    (fun x y => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (K x y).coe_nonneg,
        ENNReal.ofReal_coe_nnreal]) p q hp hq A B hrow hcol
