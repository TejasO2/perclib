/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Analysis.LatticePowerSums

/-! # Lattice power laws and box masses: correspondence -/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory WithLp
open scoped BigOperators Topology

namespace PercLib.Analysis

/-- Summing a pointwise power law over lattice boxes gives the corresponding
box-mass power law, in the two-sided, logarithmic, and exact asymptotic forms. -/
@[tag "J9YA"]
theorem lattice_power_box_mass {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαd : α < d) (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a) :
    let N (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖
    let A (R : ℝ) := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
    (a =Θ[cofinite] (fun x => N x ^ (-(d : ℝ) + α)) →
      A =Θ[atTop] (fun R => R ^ α)) ∧
    ((∀ᶠ x in cofinite, 0 < a x) →
      Tendsto (fun x => Real.log (a x) / Real.log (N x)) cofinite (𝓝 (-(d : ℝ) + α)) →
      Tendsto (fun R => Real.log (A R) / Real.log R) atTop (𝓝 α)) ∧
    (∀ c : ℝ, 0 < c →
      a ~[cofinite] (fun x => c * N x ^ (-(d : ℝ) + α)) →
      A ~[atTop] (fun R => c * R ^ α *
        ∫ u in Set.Icc (-1 : Fin d → ℝ) 1, ‖toLp 2 u‖ ^ (-(d : ℝ) + α))) :=
  ⟨isTheta_boxSum_of_isTheta hd hα hαd a ha, tendsto_log_boxSum_div_log hd hα hαd a ha,
    fun _ hc => isEquivalent_boxSum_of_isEquivalent hd hα hαd hc a ha⟩

end PercLib.Analysis
