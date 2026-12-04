/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Relative entropy on a countable set

For probability mass functions, relative entropy is the weighted sum of the log
ratios when the first law is absolutely continuous and the sum is finite.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace PercLib.Probability

variable {S : Type*}

/-- The negative part of the log-ratio series is summable. -/
theorem summable_klTerm_negPart (μ ν : PMF S) :
    Summable (fun s => max 0 (-((μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)))) := by
  apply Summable.of_nonneg_of_le (fun _ => le_max_left _ _) _
    (ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top))
  intro s
  apply max_le ENNReal.toReal_nonneg
  by_cases hμ : (μ s).toReal = 0
  · simp [hμ]
  by_cases hν : (ν s).toReal = 0
  · simp [hν]
  have hp := ENNReal.toReal_nonneg (a := μ s)
  have hq := ENNReal.toReal_nonneg (a := ν s)
  have hp' := lt_of_le_of_ne hp (Ne.symm hμ)
  have hq' := lt_of_le_of_ne hq (Ne.symm hν)
  have h := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  have hlog : -Real.log ((μ s).toReal / (ν s).toReal) ≤ (ν s).toReal / (μ s).toReal - 1 := by
    rw [← Real.log_inv, inv_div]
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlog hp
  have hcancel : (μ s).toReal * ((ν s).toReal / (μ s).toReal) = (ν s).toReal := by
    rw [mul_comm, div_mul_cancel₀ _ hμ]
  rw [mul_sub, mul_one, hcancel] at hmul
  linarith

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem pmf_absolutelyContinuous_iff (μ ν : PMF S) :
    μ.toMeasure ≪ ν.toMeasure ↔ ∀ s, ν s = 0 → μ s = 0 := by
  constructor
  · intro h s hs
    simpa [PMF.toMeasure_apply_singleton] using
      h (s := {s}) (by simpa [PMF.toMeasure_apply_singleton] using hs)
  · intro h A hA
    rw [measure_null_iff_singleton (Set.to_countable A)] at hA ⊢
    intro s hs
    simpa [PMF.toMeasure_apply_singleton] using
      h s (by simpa [PMF.toMeasure_apply_singleton] using hA s hs)

private theorem llr_eq_log_pmf (μ ν : PMF S) (h : μ.toMeasure ≪ ν.toMeasure) :
    llr μ.toMeasure ν.toMeasure =ᵐ[μ.toMeasure]
      fun s => Real.log ((μ s).toReal / (ν s).toReal) := by
  rw [Filter.EventuallyEq, ae_iff_of_countable]
  intro s hs
  have hν : ν s ≠ 0 := fun hn => hs (by simpa [PMF.toMeasure_apply_singleton] using
    (pmf_absolutelyContinuous_iff μ ν).mp h s hn)
  have hderiv := Measure.setLIntegral_rnDeriv' h (MeasurableSet.singleton s)
  rw [lintegral_singleton] at hderiv
  have ha : μ.toMeasure.rnDeriv ν.toMeasure s * ν s = μ s := by
    simpa [PMF.toMeasure_apply_singleton] using hderiv
  have hr := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_mul] at hr
  have hν' : (ν s).toReal ≠ 0 := (ENNReal.toReal_pos hν (ν.apply_ne_top s)).ne'
  unfold llr
  rw [eq_div_iff hν' |>.mpr hr]

private theorem integrable_llr_pmf_iff (μ ν : PMF S) (h : μ.toMeasure ≪ ν.toMeasure) :
    Integrable (llr μ.toMeasure ν.toMeasure) μ.toMeasure ↔
      Summable (fun s => (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)) := by
  let f (s : S) := (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)
  let g (s : S) := Real.log ((μ s).toReal / (ν s).toReal)
  have hintegrable : Integrable g μ.toMeasure ↔ Summable (fun s => ‖f s‖) := by
    have hdirac : μ.toMeasure = Measure.sum (fun s => μ s • Measure.dirac s) := by
      simpa [PMF.toMeasure_apply_singleton] using (Measure.sum_smul_dirac μ.toMeasure).symm
    rw [hdirac, integrable_sum_dirac_iff (fun s => μ.apply_ne_top s)]
    simp only [f, g, norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [integrable_congr (llr_eq_log_pmf μ ν h), hintegrable]
  refine ⟨Summable.of_norm, fun hf => ?_⟩
  have hneg : Summable (fun s => max 0 (-f s)) := summable_klTerm_negPart μ ν
  refine (hf.add (hneg.mul_left 2)).congr fun s => ?_
  change f s + 2 * max 0 (-f s) = ‖f s‖
  rcases le_total 0 (f s) with hs | hs
  · simp [max_eq_left (neg_nonpos.mpr hs), Real.norm_eq_abs, abs_of_nonneg hs]
  · rw [max_eq_right (neg_nonneg.mpr hs), Real.norm_eq_abs, abs_of_nonpos hs]
    ring

/-- Relative entropy is infinite if the second law vanishes on an atom of the first. -/
theorem klDiv_toMeasure_eq_top_of_missing_atom (μ ν : PMF S)
    (h : ∃ s, μ s ≠ 0 ∧ ν s = 0) : klDiv μ.toMeasure ν.toMeasure = ⊤ := by
  obtain ⟨s, hμ, hν⟩ := h
  exact klDiv_of_not_ac fun hac => hμ ((pmf_absolutelyContinuous_iff μ ν).mp hac s hν)

open scoped Classical in
/-- The countable log-ratio formula with its two infinite cases. -/
theorem klDiv_toMeasure_eq (μ ν : PMF S) :
    klDiv μ.toMeasure ν.toMeasure =
      if (∃ s, μ s ≠ 0 ∧ ν s = 0) ∨
          ¬ Summable (fun s => (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)) then ⊤
      else ENNReal.ofReal (∑' s, (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)) := by
  classical
  by_cases hm : ∃ s, μ s ≠ 0 ∧ ν s = 0
  · simp [hm, klDiv_toMeasure_eq_top_of_missing_atom μ ν hm]
  have hac : μ.toMeasure ≪ ν.toMeasure := (pmf_absolutelyContinuous_iff μ ν).mpr
    fun s hs => not_not.mp fun h => hm ⟨s, h, hs⟩
  have hiff := integrable_llr_pmf_iff μ ν hac
  by_cases hi : Integrable (llr μ.toMeasure ν.toMeasure) μ.toMeasure
  · simp only [hm, hiff.mp hi, not_true_eq_false, or_self, ite_false]
    rw [klDiv_of_ac_of_integrable hac hi,
      show ν.toMeasure.real Set.univ = 1 by simp [measureReal_def],
      show μ.toMeasure.real Set.univ = 1 by simp [measureReal_def],
      add_sub_cancel_right, integral_congr_ae (llr_eq_log_pmf μ ν hac),
      PMF.integral_eq_tsum _ _ (hi.congr (llr_eq_log_pmf μ ν hac))]
    simp only [smul_eq_mul]
  · simp [hm, mt hiff.mpr hi, klDiv_of_not_integrable hi]

/-- The sum of the log ratios is nonnegative for a summable, supported pair. -/
theorem tsum_klTerm_nonneg (μ ν : PMF S)
    (h : ∀ s, ν s = 0 → μ s = 0)
    (hs : Summable (fun s => (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal))) :
    0 ≤ ∑' s, (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal) := by
  have hac := (pmf_absolutelyContinuous_iff μ ν).mpr h
  have hi := (integrable_llr_pmf_iff μ ν hac).mpr hs
  have hae := llr_eq_log_pmf μ ν hac
  rw [← show (∫ s, Real.log ((μ s).toReal / (ν s).toReal) ∂μ.toMeasure) =
      ∑' s, (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal) by
        simpa only [smul_eq_mul] using μ.integral_eq_tsum _ (hi.congr hae),
    ← integral_congr_ae hae]
  simpa [measureReal_def] using integral_llr_add_sub_measure_univ_nonneg hac hi

end PercLib.Probability
