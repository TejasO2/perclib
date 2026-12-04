/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.ClusterMoments

/-!
# Mixed cluster moments and joint connections

## Main results

* `cluster_mixed_moment_expansions`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

/-- Finite-window volumes and their products expand into connection indicators.
On countable vertex sets, the finite-window and full mixed moments are sums of joint
connection probabilities under any probability law. -/
@[tag "6HJ9"]
theorem cluster_mixed_moment_expansions {V : Type*} (u v : V) (F D : Finset V) :
    (∀ ω : Config V,
      ((cluster ω u ∩ (F : Set V)).encard : ℝ≥0∞) =
        ∑ x ∈ F, (conn u x).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∧
    (∀ ω : Config V,
      ((cluster ω u ∩ (F : Set V)).encard : ℝ≥0∞) *
          ((cluster ω v ∩ (D : Set V)).encard : ℝ≥0∞) =
        ∑ x ∈ F, ∑ y ∈ D, (conn u x ∩ conn v y).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∧
    (∀ [Countable V] (μ : Measure (Config V)) [IsProbabilityMeasure μ],
      (∫⁻ ω, ((cluster ω u ∩ (F : Set V)).encard : ℝ≥0∞) *
        ((cluster ω v ∩ (D : Set V)).encard : ℝ≥0∞) ∂μ) =
        ∑ x ∈ F, ∑ y ∈ D, μ (conn u x ∩ conn v y)) ∧
    (∀ [Countable V] (μ : Measure (Config V)) [IsProbabilityMeasure μ],
      (∫⁻ ω, ((cluster ω u).encard : ℝ≥0∞) * ((cluster ω v).encard : ℝ≥0∞) ∂μ) =
        ∑' x, ∑' y, μ (conn u x ∩ conn v y)) :=
  ⟨fun ω => encard_cluster_inter_finset_eq_sum ω u F,
    fun ω => encard_cluster_inter_mul_eq_sum ω u v F D,
    fun _ μ _ => lintegral_cluster_inter_mul μ u v F D,
    fun _ μ _ => lintegral_cluster_mul μ u v⟩

end PercLib.Percolation.Bond
