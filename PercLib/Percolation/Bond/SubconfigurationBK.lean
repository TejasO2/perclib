/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New for this project. No upstream proof is copied.
-/
module

public import PercLib.Percolation.Bond.ClusterCorrelation.CovarianceGap
public import PercLib.Percolation.Bond.Susceptibility
public import PercLib.Probability.CountableBK
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Distinct clusters of a subconfiguration

Let `G ω` be a configuration with a product Bernoulli law and let `Ψ ω ⊆ G ω` be any measurable
smaller configuration built on the same probability space. Two distinct clusters of `Ψ ω`
contain disjoint open witnesses in `G ω`, so the van den Berg–Kesten inequality bounds the
weighted volume of two distinct clusters of `Ψ ω` by the product of the expected cluster volumes
under the law of `G ω`. No product-law assumption is made on `Ψ ω` itself.

## Main results

* `preimage_conn_inter_compl_conn_inter_conn_subset`: the joint connection event in the smaller
  configuration, with distinct roots, implies disjoint occurrence in the larger one.
* `lintegral_indicator_not_conn_encard_mul_le`: the BK bound
  `𝔼[|K_a(Ψ)| |K_b(Ψ)| 1{a ≁ b in Ψ}] ≤ 𝔼|K_a| 𝔼|K_b|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

open PercLib.Probability

variable {V Ω : Type*}

/-- If `Ψ ω ⊆ G ω`, the event that `a ↔ y` and `b ↔ z` in `Ψ ω` while `a ≁ b` in `Ψ ω` is
contained in the disjoint occurrence of `a ↔ y` and `b ↔ z` in `G ω`. -/
theorem preimage_conn_inter_compl_conn_inter_conn_subset (G Ψ : Ω → Config V)
    (hΨ : ∀ ω, Ψ ω ⊆ G ω) (a b y z : V) :
    Ψ ⁻¹' (conn a y ∩ (conn a b)ᶜ ∩ conn b z) ⊆
      G ⁻¹' disjointOccurrence (conn a y) (conn b z) := fun ω hω =>
  isUpperSet_disjointOccurrence (isUpperSet_conn a y) (isUpperSet_conn b z) (hΨ ω)
    (conn_inter_compl_conn_inter_conn_subset_disjointOccurrence a y b z hω)

/-- On the event `a ≁ b`, the product of the two cluster volumes is the double sum of the
indicators of `a ↔ y`, `a ≁ b`, `b ↔ z`. -/
theorem indicator_compl_conn_encard_mul_eq_tsum (η : Config V) (a b : V) :
    (conn a b)ᶜ.indicator (fun η => ((cluster η a).encard : ℝ≥0∞) * (cluster η b).encard) η =
      ∑' y, ∑' z, (conn a y ∩ (conn a b)ᶜ ∩ conn b z).indicator (fun _ => (1 : ℝ≥0∞)) η := by
  by_cases hab : η ∈ conn a b
  · simp [hab]
  · rw [indicator_of_mem hab, encard_cluster_eq_tsum, encard_cluster_eq_tsum,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    by_cases hy : η ∈ conn a y <;> by_cases hz : η ∈ conn b z <;> simp [indicator, hy, hz, hab]

variable [MeasurableSpace Ω] [Countable V]

/-- **BK for distinct clusters of a subconfiguration.** If `G ω` has a product Bernoulli law and
`Ψ ω ⊆ G ω` is measurable, then the expected product of the volumes of the clusters of `a` and
`b` in `Ψ ω`, on the event that they are distinct, is at most the product of the expected
cluster volumes of `a` and `b` under the law of `G ω`. -/
theorem lintegral_indicator_not_conn_encard_mul_le {μ : Measure Ω} (q : Sym2 V → unitInterval)
    {G Ψ : Ω → Config V} (hG : Measurable G) (hGμ : μ.map G = prodBernoulli q)
    (hΨm : Measurable Ψ) (hΨ : ∀ ω, Ψ ω ⊆ G ω) (a b : V) :
    ∫⁻ ω, (conn a b)ᶜ.indicator
        (fun η => ((cluster η a).encard : ℝ≥0∞) * (cluster η b).encard) (Ψ ω) ∂μ ≤
      (∫⁻ η, ((cluster η a).encard : ℝ≥0∞) ∂prodBernoulli q) *
        ∫⁻ η, ((cluster η b).encard : ℝ≥0∞) ∂prodBernoulli q := by
  have hmE : ∀ y z, MeasurableSet (conn a y ∩ (conn a b)ᶜ ∩ conn b z : Set (Config V)) :=
    fun y z => ((measurableSet_conn a y).inter (measurableSet_conn a b).compl).inter
      (measurableSet_conn b z)
  simp_rw [indicator_compl_conn_encard_mul_eq_tsum]
  rw [lintegral_tsum (f := fun y ω => ∑' z, (conn a y ∩ (conn a b)ᶜ ∩ conn b z).indicator
      (fun _ => (1 : ℝ≥0∞)) (Ψ ω)) fun y => (Measurable.tsum fun z =>
      (measurable_const.indicator (hmE y z)).comp hΨm).aemeasurable]
  simp_rw [encard_cluster_eq_tsum]
  rw [lintegral_tsum fun y => (measurable_const.indicator (measurableSet_conn a y)).aemeasurable,
    lintegral_tsum fun z => (measurable_const.indicator (measurableSet_conn b z)).aemeasurable,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [lintegral_tsum (f := fun z ω => (conn a y ∩ (conn a b)ᶜ ∩ conn b z).indicator
      (fun _ => (1 : ℝ≥0∞)) (Ψ ω)) fun z =>
      ((measurable_const.indicator (hmE y z)).comp hΨm).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [lintegral_indicator_const (measurableSet_conn a y),
    lintegral_indicator_const (measurableSet_conn b z), one_mul, one_mul]
  calc ∫⁻ ω, (conn a y ∩ (conn a b)ᶜ ∩ conn b z).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ ω) ∂μ
      = μ (Ψ ⁻¹' (conn a y ∩ (conn a b)ᶜ ∩ conn b z)) := by
        rw [lintegral_indicator_const_comp hΨm (hmE y z), one_mul]
    _ ≤ μ (G ⁻¹' disjointOccurrence (conn a y) (conn b z)) :=
        measure_mono (preimage_conn_inter_compl_conn_inter_conn_subset G Ψ hΨ a b y z)
    _ ≤ μ.map G (disjointOccurrence (conn a y) (conn b z)) :=
        Measure.le_map_apply hG.aemeasurable _
    _ ≤ prodBernoulli q (conn a y) * prodBernoulli q (conn b z) := by
        rw [hGμ]
        exact countable_profile_bk q (isUpperSet_conn a y) (isUpperSet_conn b z)

end PercLib.Percolation.Bond
