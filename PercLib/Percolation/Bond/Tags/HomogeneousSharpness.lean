/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.HomogeneousSharpness

/-!
# Supercritical density bound in the homogeneous bond probability: correspondence

Correspondence wrapper for the lower bound `θ(p) ≥ (p - p_c)/(p(1 - p_c))` of homogeneous
bond percolation on a transitive graph, from
`PercLib/Percolation/Bond/HomogeneousSharpness.lean`. No new definitions.

## Main results

* `div_le_law_real_cluster_infinite_of_transitive`
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace PercLib.Percolation.Bond

variable {V : Type*}

open Classical in
/-- **Supercritical lower bound in the bond probability.** Let `G` be an infinite connected
locally finite vertex-transitive graph, let `θ(p)` be the probability that the open cluster of
`o` is infinite when every edge of `G` is open independently with probability `p`, and let
`p_c` be the infimum of the parameters in `[0,1]` with `θ > 0` (and `1` if there are none).
If `p_c < 1`, then `θ(p) ≥ (p - p_c)/(p(1 - p_c))` for every `p` with `p_c < p ≤ 1`. -/
@[tag "IU3W"]
theorem div_le_law_real_cluster_infinite_of_transitive (G : SimpleGraph V) [G.LocallyFinite]
    (_hinf : Infinite V) (hconn : G.Connected) (hT : ∀ x y : V, ∃ σ : G ≃g G, σ x = y) (o : V)
    (hpc : sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1}) < 1)
    (p : ℝ)
    (hp : sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1}) < p)
    (hp1 : p ≤ 1) :
    (p - sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1})) /
        (p * (1 - sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω o).Infinite}} ∪ {1}))) ≤
      (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
        {ω | (cluster ω o).Infinite} :=
  haveI := hconn.countable
  div_le_law_real_cluster_infinite_homogeneous G hT o hpc hp hp1

end PercLib.Percolation.Bond
