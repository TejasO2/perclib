/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.ObservedKernel.Defs
public import PercLib.Probability.Superposition

/-!
# Conditioning a product law on a fixed coordinate set

The two restrictions are independent. Reassembling them therefore pushes the
product of their marginal laws forward to the original law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

variable {ι : Type*}

/-- The product of the two marginal laws assembles into the original product law. -/
theorem map_assembleObserved_prod (q : ι → unitInterval) (S : Set ι) :
    ((prodBernoulli (fun i : S => q i)).prod (prodBernoulli (fun i : ↥Sᶜ => q i))).map
      (fun p => assembleObserved S p.1 p.2) = prodBernoulli q := by
  have h := (prodBernoulli_indepFun_blocks q S Sᶜ disjoint_compl_right).map_prod_eq_prod_map_map
    (measurable_restrict_observed S).aemeasurable (measurable_restrict_observed Sᶜ).aemeasurable
  change (prodBernoulli q).map
    (fun ω => ((Subtype.val ⁻¹' ω : Set S), (Subtype.val ⁻¹' ω : Set ↥Sᶜ))) = _ at h
  rw [prodBernoulli_map_preimage_val, prodBernoulli_map_preimage_val] at h
  rw [← h, Measure.map_map (measurable_assembleObserved S)
    ((measurable_restrict_observed S).prodMk (measurable_restrict_observed Sᶜ))]
  simp only [Function.comp_def, assembleObserved_preimages, Measure.map_id']

/-- Integrating the resampling kernel over an observation event gives the joint probability. -/
theorem prodBernoulli_inter_restrict_preimage (q : ι → unitInterval) (S : Set ι)
    {A : Set (Set ι)} (hA : MeasurableSet A) {B : Set (Set S)} (hB : MeasurableSet B) :
    prodBernoulli q (A ∩ {ω | (Subtype.val ⁻¹' ω : Set S) ∈ B}) =
      ∫⁻ η in B, observedKernel q S η A ∂prodBernoulli (fun i : S => q i) := by
  let F (p : Set S × Set ↥Sᶜ) := assembleObserved S p.1 p.2
  have hm : Measurable F := measurable_assembleObserved S
  have hAB : MeasurableSet (A ∩ {ω | (Subtype.val ⁻¹' ω : Set S) ∈ B}) :=
    hA.inter (hB.preimage (measurable_restrict_observed S))
  rw [← map_assembleObserved_prod q S, Measure.map_apply hm hAB,
    Measure.prod_apply (hm hAB), ← lintegral_indicator hB]
  apply lintegral_congr
  intro η
  have hη : Measurable (assembleObserved S η) :=
    hm.comp (measurable_const.prodMk measurable_id)
  by_cases hb : η ∈ B
  · rw [indicator_of_mem hb, observedKernel_apply, Measure.map_apply hη hA]
    congr 1
    ext ξ
    simp [F, hb]
  · rw [indicator_of_notMem hb]
    have he : Prod.mk η ⁻¹' (F ⁻¹' (A ∩ {ω | (Subtype.val ⁻¹' ω : Set S) ∈ B})) = ∅ := by
      ext ξ
      simp [F, hb]
    rw [he, measure_empty]

theorem observedKernel_empty (q : ι → unitInterval) (η : Set (∅ : Set ι)) :
    observedKernel q ∅ η = prodBernoulli q := by
  have hη : Measurable (assembleObserved (∅ : Set ι) η) :=
    (measurable_assembleObserved ∅).comp (measurable_const.prodMk measurable_id)
  rw [observedKernel_apply, ← prodBernoulli_map_preimage_val q (∅ : Set ι)ᶜ,
    Measure.map_map hη (measurable_restrict_observed _)]
  have h : η = ∅ := by
    ext x
    exact False.elim x.2
  subst η
  have he : (fun ω : Set ι => assembleObserved ∅ ∅ (Subtype.val ⁻¹' ω)) = id := by
    funext ω
    change assembleObserved ∅ ∅ (Subtype.val ⁻¹' ω) = ω
    have hω : (Subtype.val ⁻¹' ω : Set (∅ : Set ι)) = ∅ := by
      ext x
      exact False.elim x.2
    calc
      _ = assembleObserved ∅ (Subtype.val ⁻¹' ω) (Subtype.val ⁻¹' ω) := by rw [hω]
      _ = ω := assembleObserved_preimages ∅ ω
  rw [show assembleObserved (∅ : Set ι) ∅ ∘
    (fun ω : Set ι => (Subtype.val ⁻¹' ω : Set ↥((∅ : Set ι)ᶜ))) = id from he,
    Measure.map_id]

theorem observedKernel_univ (q : ι → unitInterval) (η : Set (univ : Set ι)) :
    observedKernel q univ η = Measure.dirac (Subtype.val '' η) := by
  rw [observedKernel_apply]
  have h : assembleObserved (univ : Set ι) η = fun _ => Subtype.val '' η := by
    funext ξ
    have he : ξ = ∅ := by
      ext x
      exact (x.2 (mem_univ _)).elim
    simp [he, assembleObserved]
  rw [h, Measure.map_const, measure_univ, one_smul]

end PercLib.Probability
