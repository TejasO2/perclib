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
bond percolation on a transitive graph, and for sharpness of nearest-neighbour percolation
on `ℤ^d` in the bond probability, from `PercLib/Percolation/Bond/HomogeneousSharpness.lean`.
No new definitions.

## Main results

* `div_le_law_real_cluster_infinite_of_transitive`
* `zdGraph_subcritical_decay_and_density_bound_and_chi_critical_eq_top`
-/

@[expose] public section
noncomputable section

open MeasureTheory Set PercLib.Models.Site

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

open Classical in
/-- **Sharpness of nearest-neighbour percolation on `ℤ^d` in the bond probability.** Let
`d ≥ 1`, let `θ(p)` be the probability that the cluster of the origin is infinite at edge
probability `p`, `χ(p)` its expected size, `a_N(p)` the probability that the origin is joined
to a vertex of sup-norm `N`, and `p_c` the infimum of the parameters in `[0,1]` with `θ > 0`
(and `1` if there are none). Then for `0 ≤ p < p_c` the susceptibility is finite and
`a_N(p) ≤ e^{-cN}` for all `N` with some `c > 0`; for `p_c < p < 1`,
`θ(p) ≥ (p - p_c)/(p(1 - p_c))`; and `χ(p_c) = ∞`. -/
@[tag "JQLC"]
theorem zdGraph_subcritical_decay_and_density_bound_and_chi_critical_eq_top (d : ℕ)
    (hd : 1 ≤ d) :
    (∀ p : ℝ, 0 ≤ p → p < sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω 0).Infinite}} ∪ {1}) →
      chi (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p)) 0 < ⊤ ∧
        ∃ c > 0, ∀ N : ℕ,
          (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | ∃ b : Fin d → ℤ, ‖b‖ = N ∧ ω ∈ conn 0 b} ≤ Real.exp (-(c * N))) ∧
    (∀ p : ℝ, sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω 0).Infinite}} ∪ {1}) < p → p < 1 →
      (p - sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω 0).Infinite}} ∪ {1})) / (p * (1 - sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω 0).Infinite}} ∪ {1}))) ≤
        (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω 0).Infinite}) ∧
    chi (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one (sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile (zdGraph d) (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω 0).Infinite}} ∪ {1})))) 0 = ⊤ :=
  ⟨fun _ hp0 hp => chi_lt_top_and_exists_arm_le_exp_of_lt_sInf_zdGraph hp0 hp,
    fun _ hp hp1 => div_le_law_real_cluster_infinite_zdGraph hp hp1,
    chi_homogeneousProfile_sInf_eq_top_zdGraph hd⟩

end PercLib.Percolation.Bond
