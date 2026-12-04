/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterPartition

/-!
# Cluster volume at a uniform root

## Main results

* `card_filter_connectedComponentMk_eq`: the number of roots belonging to a component is its size.
* `sum_ncard_cluster_div_eq`: the mean root-cluster volume is the normalised second moment of
  component sizes.
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace PercLib.Percolation.Bond

variable {V : Type*}

open Classical in
/-- A component's support is the fiber of the map assigning each vertex to its component. -/
theorem card_filter_connectedComponentMk_eq [Fintype V] (ω : Config V)
    (C : (openGraph ω).ConnectedComponent) :
    (Finset.univ.filter fun v => (openGraph ω).connectedComponentMk v = C).card = C.supp.ncard := by
  have h : (↑(Finset.univ.filter fun v => (openGraph ω).connectedComponentMk v = C) : Set V) =
      C.supp := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ConnectedComponent.mem_supp_iff]
  rw [← Set.ncard_coe_finset, h]

/-- The mean cluster size over all roots is the normalised sum of squared component sizes. -/
theorem sum_ncard_cluster_div_eq [Fintype V] (ω : Config V) :
    (∑ v, ((cluster ω v).ncard : ℝ)) / Fintype.card V =
      (∑' C : (openGraph ω).ConnectedComponent, (C.supp.ncard : ℝ) ^ 2) / Fintype.card V := by
  apply congrArg (fun n : ℝ => n / Fintype.card V)
  rw [← tsum_fintype (L := SummationFilter.unconditional V)
    (fun v : V => ((cluster ω v).ncard : ℝ))]
  simpa only [pow_two] using tsum_cluster_real_function ω (fun n => (n : ℝ))

end PercLib.Percolation.Bond
