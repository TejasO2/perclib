/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.ClusterMoments

/-!
# Cofinal observation windows for the cluster second moment

## Main results

* `lintegral_cluster_sq_eq_iSup_of_isProbabilityMeasure`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PercLib.Percolation.Bond

/-- Under any probability law, the full cluster second moment is the supremum of the
second moments of the cluster's intersections with a cofinal family of finite windows. -/
@[tag "NEM5"]
theorem lintegral_cluster_sq_eq_iSup_of_isProbabilityMeasure {V ι : Type*} [Countable V]
    (μ : Measure (Config V)) [IsProbabilityMeasure μ] (v : V) (F : ι → Finset V)
    (hF : ∀ s : Finset V, ∃ i, s ⊆ F i) :
    (∫⁻ ω, ((cluster ω v).encard : ℝ≥0∞) ^ 2 ∂μ) =
      ⨆ i, ∫⁻ ω, ((cluster ω v ∩ (F i : Set V)).encard : ℝ≥0∞) ^ 2 ∂μ :=
  lintegral_cluster_sq_eq_iSup μ v F hF

end PercLib.Percolation.Bond
