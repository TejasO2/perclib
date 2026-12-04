/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs on the Galton–Watson interface of `PercLib.Probability.GaltonWatson.Defs`. No
source text or code is copied. Mathematical reference: K. B. Athreya and P. E. Ney,
*Branching Processes*, Springer, 1972, Chapter I; the near-critical expansion of the extinction
equation.
-/
module

public import PercLib.Probability.GaltonWatsonCriticalSurvival
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Near-critical survival for a varying family of offspring laws

Let `ξ j` be offspring laws with means `m j > 1`, `m j → 1`, converging pointwise to a law `ξ`
of mean one and variance `σ² ∈ (0, ∞)`, with uniformly integrable squares. Writing `ρ j` for the
survival probability and `b j = ∑ k (k - 1) ξ j k`, we show `b j → σ²`,
`(m j - 1) / ρ j → σ² / 2`, `ρ j ∼ 2 (m j - 1) / σ²` and `ρ j ∼ 2 (m j - 1) / b j`.

The proof works with the exact identity `∑ₖ aₖ ((1 - ρ)ᵏ - 1 + kρ) = (m - 1) ρ`, valid at the
survival probability `ρ`, and with the termwise bounds
`(k - 1) u² ≤ (1 - u)ᵏ - 1 + ku ≤ k (k - 1) / 2 · u²` (`k ≥ 1`) and the cubic lower bound.
The first gives `ρ ≤ (m - 1) / (m - 1 + ξ 0)`, hence `ρ j → 0` because the limit law gives
positive mass to `0`; truncation at a level `R` and uniform integrability give the rest.

We also record the two-point family `ξ_j ∈ {1, j}` showing that bounded second moments alone do
not suffice: there `2 (m_j - 1) / E[ξ_j (ξ_j - 1)] = 2 / j → 0` while `ρ_j = 1`.

## Main results

* `measureReal_survival_eq_one_sub_extinction`, `measureReal_survival_pos`,
  `tsum_mul_one_sub_survival_pow`: survival as one minus extinction, its positivity above
  criticality, and the fixed-point equation at `1 - ρ`.
* `mul_le_sub_one_of_fixedPoint`, `sub_one_le_mul_of_fixedPoint`,
  `mul_le_sub_one_of_fixedPoint_of_tail`: the three bounds on `ρ` from the extinction equation.
* `tendsto_tsum_factorialMoment_and_sub_one_div_survival`, `tendsto_survival_of_tendsto_law`:
  `b j → σ²`, `(m j - 1) / ρ j → σ² / 2` and `ρ j → 0`.
* `isEquivalent_survival_of_tendsto_law`,
  `isEquivalent_survival_factorialMoment_of_tendsto_law`: the near-critical equivalents.
* `summable_and_eventually_tsum_ite_le_of_tendsto_iSup`,
  `tendsto_toReal_apply_of_tendsto_probabilityMeasure`: the hypotheses in real, pointwise form.
* `exists_pmf_twoPoint`, `tsum_natCast_mul_twoPoint`, `tsum_factorialMoment_twoPoint`,
  `tsum_sq_mul_twoPoint`, `measureReal_survival_twoPoint`: the two-point family `{1, j}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

namespace PercLib.Probability

/-! ### Elementary bounds -/

/-- `(1 - u)ᵏ ≥ 1 - ku + (k - 1) u²` on `[0, 1]` for `k ≥ 1`. -/
theorem one_sub_mul_add_sub_one_mul_sq_le_one_sub_pow {u : ℝ} (hu1 : u ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) : 1 - k * u + (k - 1) * u ^ 2 ≤ (1 - u) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1u : 0 ≤ 1 - u := by linarith
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ (1 - u) k]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih h1u,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hk') (sq_nonneg u)) h1u]

/-- `(1 - u)ᵏ - 1 + ku ≥ 0` on `[0, 1]` (Bernoulli). -/
theorem one_sub_pow_sub_one_add_nonneg {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    0 ≤ (1 - u) ^ k - 1 + k * u := by
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) k
  rw [← sub_eq_add_neg] at h
  linarith

/-- The tail `∑_{k > R} f k` together with the head `∑_{k ≤ R} f k` gives `∑ f`. -/
theorem tsum_eq_sum_range_add_tsum_ite {f : ℕ → ℝ} (hf : Summable f) (R : ℕ) :
    ∑' k, f k = ∑ k ∈ Finset.range (R + 1), f k + ∑' k, if R < k then f k else 0 := by
  rw [← hf.sum_add_tsum_compl (s := Finset.range (R + 1)), tsum_subtype]
  congr 1
  refine tsum_congr fun k => ?_
  simp [Set.indicator_apply]

/-- Tails of a summable real sequence are summable. -/
theorem summable_ite_lt {f : ℕ → ℝ} (hf : Summable f) (R : ℕ) :
    Summable fun k => if R < k then f k else 0 := by
  convert hf.indicator {k | R < k} using 1
  ext k
  simp [Set.indicator_apply]

/-- Tails of a summable real sequence tend to zero. -/
theorem tendsto_tsum_ite_lt {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun R : ℕ => ∑' k, if R < k then f k else 0) atTop (𝓝 0) := by
  have h := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he : (fun R : ℕ => ∑' k, if R < k then f k else 0) =
      fun R => ∑' k, f k - ∑ k ∈ Finset.range (R + 1), f k := by
    funext R
    rw [tsum_eq_sum_range_add_tsum_ite hf R]
    ring
  rw [he]
  simpa using (tendsto_const_nhds (x := ∑' k, f k)).sub h

/-! ### The extinction equation for a real sequence -/

section Sequence

variable {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha1 : HasSum a 1)
  (ha2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * a k)
include ha0 ha1 ha2

omit ha1 in
theorem summable_natCast_mul_of_summable_sq : Summable fun k : ℕ => (k : ℝ) * a k :=
  ha2.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k) (ha0 k)) fun k =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero k) (ha0 k)

omit ha1 in
theorem summable_factorialMoment_of_summable_sq :
    Summable fun k : ℕ => (k : ℝ) * (k - 1) * a k :=
  ha2.of_nonneg_of_le (fun k => mul_nonneg (natCast_mul_sub_one_nonneg k) (ha0 k)) fun k =>
    mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (ha0 k)

/-- At a fixed point `1 - u` of the generating function,
`∑ₖ aₖ ((1 - u)ᵏ - 1 + ku) = (m - 1) u`. -/
theorem hasSum_one_sub_pow_sub_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hfix : ∑' k, a k * (1 - u) ^ k = 1 - u) :
    HasSum (fun k => a k * ((1 - u) ^ k - 1 + k * u)) ((∑' k : ℕ, (k : ℝ) * a k - 1) * u) := by
  have hA : Summable fun k => a k * (1 - u) ^ k :=
    ha1.summable.of_nonneg_of_le (fun k => mul_nonneg (ha0 k) (pow_nonneg (by linarith) k))
      fun k => mul_le_of_le_one_right (ha0 k) (pow_le_one₀ (by linarith) (by linarith))
  have h := (hfix ▸ hA.hasSum).sub ha1 |>.add
    ((summable_natCast_mul_of_summable_sq ha0 ha2).hasSum.mul_right u)
  convert h using 1
  · funext k; ring
  · ring

/-- The crude bound `(m - 1 + a₀) u ≤ m - 1` at a fixed point `1 - u` with `u > 0`. -/
theorem mul_le_sub_one_of_fixedPoint {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hfix : ∑' k, a k * (1 - u) ^ k = 1 - u) :
    (∑' k : ℕ, (k : ℝ) * a k - 1 + a 0) * u ≤ ∑' k : ℕ, (k : ℝ) * a k - 1 := by
  have hE := hasSum_one_sub_pow_sub_one_add ha0 ha1 ha2 hu0.le hu1 hfix
  have hz : HasSum (fun k => if k = 0 then a k else 0) (a 0) := by
    convert hasSum_ite_eq 0 (a 0) using 1
    funext k; split_ifs with h <;> simp [h]
  have hL : HasSum (fun k : ℕ => (k * a k - a k + if k = 0 then a k else 0) * u ^ 2)
      ((∑' k : ℕ, (k : ℝ) * a k - 1 + a 0) * u ^ 2) :=
    (((summable_natCast_mul_of_summable_sq ha0 ha2).hasSum.sub ha1).add hz).mul_right _
  have hle := hasSum_le (fun k => ?_) hL hE
  · have : (∑' k : ℕ, (k : ℝ) * a k - 1 + a 0) * u * u ≤ (∑' k : ℕ, (k : ℝ) * a k - 1) * u := by
      linarith
    exact le_of_mul_le_mul_right this hu0
  · have h := mul_le_mul_of_nonneg_left
      (show ((k : ℝ) - 1 + if k = 0 then 1 else 0) * u ^ 2 ≤ (1 - u) ^ k - 1 + k * u by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · simp only [hk.ne', ↓reduceIte]
          linarith [one_sub_mul_add_sub_one_mul_sq_le_one_sub_pow hu1 hk]) (ha0 k)
    refine le_of_eq_of_le ?_ h
    split_ifs <;> ring

/-- The upper bound `m - 1 ≤ (b / 2) u` at a fixed point `1 - u` with `u > 0`. -/
theorem sub_one_le_mul_of_fixedPoint {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hfix : ∑' k, a k * (1 - u) ^ k = 1 - u) :
    ∑' k : ℕ, (k : ℝ) * a k - 1 ≤ (∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 * u := by
  have hE := hasSum_one_sub_pow_sub_one_add ha0 ha1 ha2 hu0.le hu1 hfix
  have hU : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * a k / 2 * u ^ 2)
      ((∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 * u ^ 2) :=
    ((summable_factorialMoment_of_summable_sq ha0 ha2).hasSum.div_const 2).mul_right _
  have hle := hasSum_le (fun k => ?_) hE hU
  · have : (∑' k : ℕ, (k : ℝ) * a k - 1) * u ≤
        (∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 * u * u := by linarith
    exact le_of_mul_le_mul_right this hu0
  · have h := mul_le_mul_of_nonneg_left (one_sub_pow_le hu0.le hu1 k) (ha0 k)
    linarith

/-- The truncated lower bound `(b / 2 - T_R - R³ u) u ≤ m - 1`, where
`T_R = ∑_{k > R} k² aₖ`, at a fixed point `1 - u` with `u > 0`. -/
theorem mul_le_sub_one_of_fixedPoint_of_tail {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hfix : ∑' k, a k * (1 - u) ^ k = 1 - u) (R : ℕ) :
    ((∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 -
        (∑' k : ℕ, if R < k then (k : ℝ) ^ 2 * a k else 0) - (R : ℝ) ^ 3 * u) * u ≤
      ∑' k : ℕ, (k : ℝ) * a k - 1 := by
  have hE := hasSum_one_sub_pow_sub_one_add ha0 ha1 ha2 hu0.le hu1 hfix
  have hL : HasSum (fun k : ℕ => ((k : ℝ) * (k - 1) * a k / 2 -
        (if R < k then (k : ℝ) ^ 2 * a k else 0) - (R : ℝ) ^ 3 * u * a k) * u ^ 2)
      (((∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 -
        (∑' k : ℕ, if R < k then (k : ℝ) ^ 2 * a k else 0) - (R : ℝ) ^ 3 * u * 1) * u ^ 2) :=
    ((((summable_factorialMoment_of_summable_sq ha0 ha2).hasSum.div_const 2).sub
      (summable_ite_lt ha2 R).hasSum).sub (ha1.mul_left _)).mul_right _
  have hle := hasSum_le (fun k => ?_) hL hE
  · have : ((∑' k : ℕ, (k : ℝ) * (k - 1) * a k) / 2 -
        (∑' k : ℕ, if R < k then (k : ℝ) ^ 2 * a k else 0) - (R : ℝ) ^ 3 * u) * u * u ≤
        (∑' k : ℕ, (k : ℝ) * a k - 1) * u := by linarith
    exact le_of_mul_le_mul_right this hu0
  · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hau : 0 ≤ a k * u ^ 2 := mul_nonneg (ha0 k) (sq_nonneg u)
    split_ifs with h
    · have hB := mul_nonneg (ha0 k) (one_sub_pow_sub_one_add_nonneg hu1 k)
      have hb : (k : ℝ) * (k - 1) / 2 - k ^ 2 - (R : ℝ) ^ 3 * u ≤ 0 := by
        nlinarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) 3]
      have : ((k : ℝ) * (k - 1) * a k / 2 - (k : ℝ) ^ 2 * a k - (R : ℝ) ^ 3 * u * a k) * u ^ 2 =
          (a k * u ^ 2) * ((k : ℝ) * (k - 1) / 2 - k ^ 2 - (R : ℝ) ^ 3 * u) := by ring
      rw [this]
      exact (mul_nonpos_of_nonneg_of_nonpos hau hb).trans hB
    · have hkR : (k : ℝ) ≤ R := by exact_mod_cast not_lt.1 h
      have hc : (k : ℝ) * (k - 1) * (k - 2) / 6 ≤ (R : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [pow_le_pow_left₀ hk0 hkR 3, mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ 3 * k - 2)]
      have h1 := mul_le_mul_of_nonneg_left (one_sub_pow_ge hu0.le hu1 k) (ha0 k)
      have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg (ha0 k) (pow_nonneg hu0.le 3))
      nlinarith

end Sequence

/-! ### Survival probability -/

variable (p : PMF ℕ)

/-- Survival probability as one minus the extinction probability. -/
theorem measureReal_survival_eq_one_sub_extinction :
    (galtonWatsonMeasure p).real {ω | ∀ n, generationSize n ω ≠ 0} =
      1 - (galtonWatsonMeasure p {ω | ∃ n, generationSize n ω = 0}).toReal := by
  have hE : MeasurableSet {ω : ℕ → ℕ → ℕ | ∃ n, generationSize n ω = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_eq_fun (measurable_generationSize n) measurable_const
  have hc : {ω : ℕ → ℕ → ℕ | ∀ n, generationSize n ω ≠ 0} =
      {ω | ∃ n, generationSize n ω = 0}ᶜ := by
    ext ω; simp
  rw [hc, measureReal_def, prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- One minus the survival probability is a fixed point of the generating function. -/
theorem tsum_mul_one_sub_survival_pow :
    ∑' k, (p k).toReal * (1 - (galtonWatsonMeasure p).real {ω | ∀ n, generationSize n ω ≠ 0}) ^ k =
      1 - (galtonWatsonMeasure p).real {ω | ∀ n, generationSize n ω ≠ 0} := by
  rw [measureReal_survival_eq_one_sub_extinction, sub_sub_cancel]
  exact (isLeast_galtonWatsonMeasure_extinction p).1.2

/-- The real mean of an offspring law is the real part of its extended mean. -/
theorem tsum_natCast_mul_toReal :
    ∑' k : ℕ, (k : ℝ) * (p k).toReal = (∑' k : ℕ, (k : ℝ≥0∞) * p k).toReal := by
  rw [ENNReal.tsum_toReal_eq fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
    (PMF.apply_ne_top p k)]
  simp [ENNReal.toReal_mul]

/-- Supercritical laws survive with positive probability. -/
theorem measureReal_survival_pos (hm : 1 < ∑' k : ℕ, (k : ℝ) * (p k).toReal) :
    0 < (galtonWatsonMeasure p).real {ω | ∀ n, generationSize n ω ≠ 0} := by
  have hm' : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * p k := by
    by_contra h
    push Not at h
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rw [ENNReal.toReal_one, ← tsum_natCast_mul_toReal] at this
    linarith
  rw [measureReal_survival_eq_one_sub_extinction, sub_pos]
  exact genFun_least_fixedPoint_lt_one p hm' (isLeast_galtonWatsonMeasure_extinction p)

/-! ### Near-critical asymptotics -/

/-- **Near-critical survival with uniformly integrable squared offspring**, with the convergence
in law written pointwise and uniform integrability in real form. Here `ξ j` has mean
`m j > 1`, `m j → 1`, `ξ j k → η k` for every `k`, `η` has mean one and variance
`σ² > 0`, the squares `k² ξ j k` are summable, and `sup_j ∑_{k > R} k² ξ j k → 0`. Then the
second factorial moments converge to `σ²` and `(m j - 1) / ρ j → σ² / 2`. -/
theorem tendsto_tsum_factorialMoment_and_sub_one_div_survival (ξ : ℕ → PMF ℕ) (η : PMF ℕ)
    (hm : ∀ j, 1 < ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal)
    (hm1 : Tendsto (fun j => ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal) atTop (𝓝 1))
    (hlim : ∀ k, Tendsto (fun j => (ξ j k).toReal) atTop (𝓝 (η k).toReal))
    (hmean : ∑' k : ℕ, (k : ℝ≥0∞) * η k = 1) {σ2 : ℝ}
    (hσ : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (η k).toReal) σ2) (hσ0 : 0 < σ2)
    (h2 : ∀ j, Summable fun k : ℕ => (k : ℝ) ^ 2 * (ξ j k).toReal)
    (hUI : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ j,
      ∑' k : ℕ, (if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0) ≤ ε) :
    Tendsto (fun j => ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ j k).toReal) atTop (𝓝 σ2) ∧
      Tendsto (fun j => (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) /
        (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) atTop
        (𝓝 (σ2 / 2)) ∧
      Tendsto (fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0})
        atTop (𝓝 0) := by
  set m := fun j => ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal with hm_def
  set b := fun j => ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ j k).toReal with hb_def
  set ρ := fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}
    with hρ_def
  set T := fun (R j : ℕ) => ∑' k : ℕ, (if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0)
    with hT_def
  have ha0 : ∀ j k, 0 ≤ (ξ j k).toReal := fun _ _ => ENNReal.toReal_nonneg
  have ha1 : ∀ j, HasSum (fun k => (ξ j k).toReal) 1 := fun j =>
    (summable_pmf_toReal (ξ j)).hasSum_iff.2 (tsum_pmf_toReal (ξ j))
  have hρpos : ∀ j, 0 < ρ j := fun j => measureReal_survival_pos (ξ j) (hm j)
  have hρle : ∀ j, ρ j ≤ 1 := fun j => measureReal_le_one
  have hfix : ∀ j, ∑' k, (ξ j k).toReal * (1 - ρ j) ^ k = 1 - ρ j := fun j =>
    tsum_mul_one_sub_survival_pow (ξ j)
  -- the limit law
  have hbη : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * (η k).toReal) σ2 :=
    hasSum_mul_sub_one_of_hasSum_variance η hmean hσ
  have haη0 : 0 < (η 0).toReal :=
    pmf_zero_pos_of_mean_le_one η hmean.le (apply_one_ne_one_of_hasSum η hbη hσ0)
  -- `ρ j → 0`
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have hup : Tendsto (fun j => (m j - 1) / (m j - 1 + (ξ j 0).toReal)) atTop
        (𝓝 ((1 - 1) / (1 - 1 + (η 0).toReal))) :=
      (hm1.sub_const 1).div ((hm1.sub_const 1).add (hlim 0))
        (by rw [sub_self, zero_add]; exact haη0.ne')
    rw [sub_self, zero_div] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j => (hρpos j).le) fun j => ?_
    have hmj : 0 < m j - 1 := sub_pos.2 (hm j)
    rw [le_div_iff₀ (by linarith [ha0 j 0])]
    have := mul_le_sub_one_of_fixedPoint (ha0 j) (ha1 j) (h2 j) (hρpos j) (hρle j) (hfix j)
    linarith
  -- `b j → σ²`
  have hbσ : Tendsto b atTop (𝓝 σ2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsη := hbη.summable
    obtain ⟨R, hR1, hR2⟩ := ((hUI (ε / 3) (by positivity)).and
      ((tendsto_tsum_ite_lt hsη).eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).exists
    have hfin : Tendsto (fun j => ∑ k ∈ Finset.range (R + 1), (k : ℝ) * (k - 1) * (ξ j k).toReal)
        atTop (𝓝 (∑ k ∈ Finset.range (R + 1), (k : ℝ) * (k - 1) * (η k).toReal)) :=
      tendsto_finsetSum _ fun k _ => (hlim k).const_mul _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hfin (ε / 3) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have hsj := summable_factorialMoment_of_summable_sq (ha0 j) (h2 j)
    have htail_nonneg : 0 ≤ ∑' k : ℕ, (if R < k then (k : ℝ) * (k - 1) * (ξ j k).toReal else 0) :=
      tsum_nonneg fun k => by
        split_ifs
        · exact mul_nonneg (natCast_mul_sub_one_nonneg k) (ha0 j k)
        · exact le_rfl
    have htail_le : ∑' k : ℕ, (if R < k then (k : ℝ) * (k - 1) * (ξ j k).toReal else 0) ≤ T R j :=
      (summable_ite_lt hsj R).tsum_le_tsum (fun k => by
        split_ifs
        · exact mul_le_mul_of_nonneg_right
            (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (ha0 j k)
        · exact le_rfl) (summable_ite_lt (h2 j) R)
    have htailη_nonneg :
        0 ≤ ∑' k : ℕ, (if R < k then (k : ℝ) * (k - 1) * (η k).toReal else 0) :=
      tsum_nonneg fun k => by
        split_ifs
        · exact mul_nonneg (natCast_mul_sub_one_nonneg k) ENNReal.toReal_nonneg
        · exact le_rfl
    have e1 := tsum_eq_sum_range_add_tsum_ite hsj R
    have e2 := tsum_eq_sum_range_add_tsum_ite hsη R
    rw [hbη.tsum_eq] at e2
    have hNj := hN j hj
    have hRj := hR1 j
    rw [Real.dist_eq] at hNj ⊢
    rw [abs_lt] at hNj ⊢
    simp only [hb_def, hT_def] at hRj htail_le ⊢
    constructor <;> linarith [hNj.1, hNj.2]
  -- `(m j - 1) / ρ j → σ² / 2`
  have hupper : ∀ j, (m j - 1) / ρ j ≤ b j / 2 := fun j => by
    rw [div_le_iff₀ (hρpos j)]
    exact sub_one_le_mul_of_fixedPoint (ha0 j) (ha1 j) (h2 j) (hρpos j) (hρle j) (hfix j)
  have hlower : ∀ R j, b j / 2 - T R j - (R : ℝ) ^ 3 * ρ j ≤ (m j - 1) / ρ j := fun R j => by
    rw [le_div_iff₀ (hρpos j)]
    exact mul_le_sub_one_of_fixedPoint_of_tail (ha0 j) (ha1 j) (h2 j) (hρpos j) (hρle j)
      (hfix j) R
  have hx : Tendsto (fun j => (m j - 1) / ρ j) atTop (𝓝 (σ2 / 2)) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · set ε := (σ2 / 2 - c) / 3 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨R, hR⟩ := (hUI ε hε0).exists
      have h1 := (hbσ.div_const 2).eventually (lt_mem_nhds (by linarith : σ2 / 2 - ε < σ2 / 2))
      have h2' := (hρ0.const_mul ((R : ℝ) ^ 3)).eventually
        (gt_mem_nhds (by rw [mul_zero]; exact hε0))
      filter_upwards [h1, h2'] with j hj1 hj2
      have := hlower R j
      have := hR j
      linarith
    · have h1 := (hbσ.div_const 2).eventually (gt_mem_nhds hc)
      filter_upwards [h1] with j hj
      exact (hupper j).trans_lt hj
  exact ⟨hbσ, hx, hρ0⟩

/-- If `d j / ρ j → σ² / 2` and `b j → σ² > 0`, with `ρ j, d j > 0`, then
`ρ j ∼ 2 d j / b j`. -/
theorem isEquivalent_two_mul_div_of_tendsto_div {ρ d b : ℕ → ℝ} {σ2 : ℝ} (hρ : ∀ j, 0 < ρ j)
    (hd : ∀ j, 0 < d j) (hσ0 : 0 < σ2) (hb : Tendsto b atTop (𝓝 σ2))
    (hx : Tendsto (fun j => d j / ρ j) atTop (𝓝 (σ2 / 2))) :
    ρ ~[atTop] fun j => 2 * d j / b j := by
  have h := hb.div (hx.const_mul 2) (by positivity)
  rw [show σ2 / (2 * (σ2 / 2)) = 1 by field_simp] at h
  refine isEquivalent_of_tendsto_one (h.congr fun j => ?_)
  have hρj := (hρ j).ne'
  have hdj := (hd j).ne'
  rcases eq_or_ne (b j) 0 with hbj | hbj
  · simp [hbj]
  · simp only [Pi.div_apply]
    field_simp

/-- Uniform integrability of the squares, `sup_j ∑_{k > R} k² ξ j k → 0` in `ℝ≥0∞`, gives
summable squares and the real form of the tail condition. -/
theorem summable_and_eventually_tsum_ite_le_of_tendsto_iSup (ξ : ℕ → PMF ℕ)
    (h : Tendsto (fun R : ℕ => ⨆ j, ∑' k : ℕ, if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0)
      atTop (𝓝 0)) :
    (∀ j, Summable fun k : ℕ => (k : ℝ) ^ 2 * (ξ j k).toReal) ∧
      ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ j,
        ∑' k : ℕ, (if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0) ≤ ε := by
  have hterm : ∀ R j k : ℕ, (if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0).toReal =
      if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0 := by
    intro R j k; split_ifs <;> simp [ENNReal.toReal_mul]
  have hfin : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ j : ℕ,
      ∑' k : ℕ, (if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0) < ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with R hR j
    exact (le_iSup (fun j => ∑' k : ℕ, if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0) j).trans_lt hR
  have hne : ∀ R j k : ℕ, (if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0) ≠ ⊤ := by
    intro R j k; split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
        (PMF.apply_ne_top _ _)
    · exact ENNReal.zero_ne_top
  have hreal : ∀ R j : ℕ, ∑' k : ℕ, (if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0) =
      (∑' k : ℕ, (if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0)).toReal := by
    intro R j
    rw [ENNReal.tsum_toReal_eq (hne R j)]
    exact tsum_congr fun k => (hterm R j k).symm
  refine ⟨fun j => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := (hfin 1 one_pos).exists
    have ht : Summable fun k : ℕ => (if R < k then (k : ℝ) ^ 2 * (ξ j k).toReal else 0) := by
      have := ENNReal.summable_toReal (ne_top_of_lt (hR j))
      simpa only [hterm] using this
    have hh : Summable fun k : ℕ => (if R < k then 0 else (k : ℝ) ^ 2 * (ξ j k).toReal) :=
      summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun k hk => by
        have : R < k := by simp only [Finset.mem_range] at hk; omega
        simp [this]
    refine (ht.add hh).congr fun k => ?_
    split_ifs <;> simp
  · filter_upwards [hfin ε hε] with R hR j
    rw [hreal]
    exact ENNReal.toReal_le_of_le_ofReal hε.le (hR j).le

/-- Convergence in law of laws on `ℕ` gives convergence of each point mass. -/
theorem tendsto_toReal_apply_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {ξ : ι → PMF ℕ} {η : PMF ℕ}
    (h : Tendsto (β := ProbabilityMeasure ℕ) (fun j => ⟨(ξ j).toMeasure, inferInstance⟩) L
      (𝓝 ⟨η.toMeasure, inferInstance⟩)) (k : ℕ) :
    Tendsto (fun j => (ξ j k).toReal) L (𝓝 (η k).toReal) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (isClopen_discrete {k})
  have h2 := (NNReal.continuous_coe.tendsto _).comp h1
  convert h2 using 1
  · funext j; simp [PMF.toMeasure_apply_singleton, ENNReal.coe_toNNReal_eq_toReal]
  · simp [PMF.toMeasure_apply_singleton, ENNReal.coe_toNNReal_eq_toReal]

section LawHypotheses

variable (ξ : ℕ → PMF ℕ) (η : PMF ℕ)
  (hm : ∀ j, 1 < ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal)
  (hm1 : Tendsto (fun j => ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal) atTop (𝓝 1))
  (hlaw : Tendsto (β := ProbabilityMeasure ℕ) (fun j => ⟨(ξ j).toMeasure, inferInstance⟩) atTop
    (𝓝 ⟨η.toMeasure, inferInstance⟩))
  (hmean : ∑' k : ℕ, (k : ℝ≥0∞) * η k = 1) {σ2 : ℝ}
  (hσ : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (η k).toReal) σ2) (hσ0 : 0 < σ2)
  (hUI : Tendsto (fun R : ℕ => ⨆ j, ∑' k : ℕ, if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0)
    atTop (𝓝 0))
include hm hm1 hlaw hmean hσ hσ0 hUI

/-- The near-critical limits under convergence in law and uniform integrability of the
squares: `b j → σ²`, `(m j - 1) / ρ j → σ² / 2` and `ρ j → 0`. -/
theorem tendsto_survival_of_tendsto_law :
    Tendsto (fun j => ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ j k).toReal) atTop (𝓝 σ2) ∧
      Tendsto (fun j => (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) /
        (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) atTop
        (𝓝 (σ2 / 2)) ∧
      Tendsto (fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0})
        atTop (𝓝 0) :=
  have hUI' := summable_and_eventually_tsum_ite_le_of_tendsto_iSup ξ hUI
  tendsto_tsum_factorialMoment_and_sub_one_div_survival ξ η hm hm1
    (tendsto_toReal_apply_of_tendsto_probabilityMeasure hlaw) hmean hσ hσ0 hUI'.1 hUI'.2

/-- **Near-critical survival**, first form: `ρ j ∼ 2 (m j - 1) / σ²`. -/
theorem isEquivalent_survival_of_tendsto_law :
    (fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) ~[atTop]
      fun j => 2 * (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) / σ2 :=
  isEquivalent_two_mul_div_of_tendsto_div (fun j => measureReal_survival_pos (ξ j) (hm j))
    (fun j => sub_pos.2 (hm j)) hσ0 tendsto_const_nhds
    (tendsto_survival_of_tendsto_law ξ η hm hm1 hlaw hmean hσ hσ0 hUI).2.1

/-- **Near-critical survival**, second form: `ρ j ∼ 2 (m j - 1) / E[ξ j (ξ j - 1)]`. -/
theorem isEquivalent_survival_factorialMoment_of_tendsto_law :
    (fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) ~[atTop]
      fun j => 2 * (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) /
        ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ j k).toReal :=
  have h := tendsto_survival_of_tendsto_law ξ η hm hm1 hlaw hmean hσ hσ0 hUI
  isEquivalent_two_mul_div_of_tendsto_div (fun j => measureReal_survival_pos (ξ j) (hm j))
    (fun j => sub_pos.2 (hm j)) hσ0 h.1 h.2.1

end LawHypotheses

/-! ### The two-point family `{1, j}` -/

/-- There is a law on `ℕ` with mass `1 / (j (j - 1))` at `j ≥ 2` and the rest at `1`. -/
theorem exists_pmf_twoPoint {j : ℕ} (hj : 2 ≤ j) :
    ∃ ξ : PMF ℕ, ∀ k, (ξ k).toReal = if k = j then 1 / ((j : ℝ) * (j - 1))
      else if k = 1 then 1 - 1 / ((j : ℝ) * (j - 1)) else 0 := by
  have hj1 : (1 : ℕ) ≠ j := by omega
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hc0 : 0 ≤ 1 / ((j : ℝ) * (j - 1)) := div_nonneg zero_le_one (by nlinarith)
  have hc1 : 1 / ((j : ℝ) * (j - 1)) ≤ 1 := by
    rw [div_le_one (by nlinarith)]; nlinarith
  set f : ℕ → ℝ := fun k => if k = j then 1 / ((j : ℝ) * (j - 1))
    else if k = 1 then 1 - 1 / ((j : ℝ) * (j - 1)) else 0 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]; split_ifs <;> linarith
  refine ⟨PMF.ofFinset (fun k => ENNReal.ofReal (f k)) {1, j} ?_ ?_, fun k => ?_⟩
  · rw [Finset.sum_pair hj1, ← ENNReal.ofReal_add (hf0 1) (hf0 j)]
    simp [hf, hj1]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hf, hk.1, hk.2]
  · rw [PMF.ofFinset_apply, ENNReal.toReal_ofReal (hf0 k)]

section TwoPoint

variable {j : ℕ} (hj : 2 ≤ j) (ξ : PMF ℕ)
  (hξ : ∀ k, (ξ k).toReal = if k = j then 1 / ((j : ℝ) * (j - 1))
    else if k = 1 then 1 - 1 / ((j : ℝ) * (j - 1)) else 0)
include hj hξ

/-- Expectations under the two-point law `{1, j}`. -/
theorem tsum_mul_twoPoint (g : ℕ → ℝ) : ∑' k : ℕ, g k * (ξ k).toReal =
    g 1 * (1 - 1 / ((j : ℝ) * (j - 1))) + g j * (1 / ((j : ℝ) * (j - 1))) := by
  have hj1 : (1 : ℕ) ≠ j := by omega
  have hz : ∀ k ∉ ({1, j} : Finset ℕ), g k * (ξ k).toReal = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hξ, hk.1, hk.2]
  rw [tsum_eq_sum hz, Finset.sum_pair hj1]
  simp [hξ, hj1]

/-- The two-point law `{1, j}` has mean `1 + 1/j`. -/
theorem tsum_natCast_mul_twoPoint : ∑' k : ℕ, (k : ℝ) * (ξ k).toReal = 1 + 1 / j := by
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (j : ℝ) ≠ 0 := by linarith
  have hj1' : (j : ℝ) - 1 ≠ 0 := by linarith
  rw [tsum_mul_twoPoint hj ξ hξ (fun k => (k : ℝ))]; field_simp; ring

/-- The two-point law `{1, j}` has second factorial moment `1`. -/
theorem tsum_factorialMoment_twoPoint :
    ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ k).toReal = 1 := by
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (j : ℝ) ≠ 0 := by linarith
  have hj1' : (j : ℝ) - 1 ≠ 0 := by linarith
  rw [tsum_mul_twoPoint hj ξ hξ (fun k => (k : ℝ) * (k - 1))]; field_simp; ring

/-- The two-point law `{1, j}` has second moment `2 + 1/j`. -/
theorem tsum_sq_mul_twoPoint : ∑' k : ℕ, (k : ℝ) ^ 2 * (ξ k).toReal = 2 + 1 / j := by
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (j : ℝ) ≠ 0 := by linarith
  have hj1' : (j : ℝ) - 1 ≠ 0 := by linarith
  rw [tsum_mul_twoPoint hj ξ hξ (fun k => (k : ℝ) ^ 2)]; field_simp; ring

/-- Under the two-point law `{1, j}` every individual has a child, so the process survives
almost surely. -/
theorem measureReal_survival_twoPoint :
    (galtonWatsonMeasure ξ).real {ω | ∀ n, generationSize n ω ≠ 0} = 1 := by
  have h0 : (ξ 0).toReal = 0 := by
    simp [hξ, show (0 : ℕ) ≠ j by omega]
  have hmem : (0 : ℝ) ∈ {r | r ∈ Icc (0 : ℝ) 1 ∧ ∑' k, (ξ k).toReal * r ^ k = r} := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [tsum_eq_single 0 fun k hk => by simp [hk]]
    simp [h0]
  have hq := (isLeast_galtonWatsonMeasure_extinction ξ).2 hmem
  rw [measureReal_survival_eq_one_sub_extinction]
  linarith [(ENNReal.toReal_nonneg :
    0 ≤ (galtonWatsonMeasure ξ {ω | ∃ n, generationSize n ω = 0}).toReal)]

end TwoPoint

end PercLib.Probability
