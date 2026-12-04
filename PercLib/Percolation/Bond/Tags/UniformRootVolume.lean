/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.UniformRootVolume

/-!
# Cluster volume at a uniform root: correspondence

## Main results

* `uniform_root_component_proportions_and_volume`
-/

@[expose] public section

noncomputable section

namespace PercLib.Percolation.Bond

open Classical in
/-- A uniform root belongs to each component with probability proportional to its size.
The expected size of the root's cluster is the normalised second component moment. -/
@[tag "CY0D"]
theorem uniform_root_component_proportions_and_volume {V : Type*} [Fintype V] [Nonempty V]
    (ω : Config V) :
    (∀ C : (openGraph ω).ConnectedComponent,
      ((Finset.univ.filter fun v => (openGraph ω).connectedComponentMk v = C).card : ℝ) /
        Fintype.card V = (C.supp.ncard : ℝ) / Fintype.card V) ∧
    (∑ v, ((cluster ω v).ncard : ℝ)) / Fintype.card V =
      (∑' C : (openGraph ω).ConnectedComponent, (C.supp.ncard : ℝ) ^ 2) / Fintype.card V :=
  ⟨fun C => by rw [card_filter_connectedComponentMk_eq ω C], sum_ncard_cluster_div_eq ω⟩

end PercLib.Percolation.Bond
