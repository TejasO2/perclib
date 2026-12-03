/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the largest-component bounds under a uniform power tail at each root.
All mathematical inputs are proved in the imported modules.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.LargestClusterTail

/-!
# The largest component under a uniform root tail: correspondence

Wiki correspondence for the tail and moment bounds on the largest component of an arbitrary
random graph on finitely many vertices whose root clusters all have a uniform power tail.

## Main results

* `measure_maxClusterIntersection_univ_ge_le_and_lintegral_rpow_le`
* `law_le_maxClusterIntersection_univ_le_and_log_and_window`
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PercLib.Percolation.Bond
variable {V : Type*}

/-- Largest component under a uniform root tail: let `μ` be any probability law on the
configurations of a vertex set of size `N ≥ 1`, with no independence or symmetry assumed. If
for some `α > 0` and `C ≥ 1` every vertex `v` and every integer `k ≥ 1` satisfy
`μ(|K_v| ≥ k) ≤ C k^{-α}`, then the largest cluster `L₁ = max_v |K_v|` satisfies
`μ(L₁ ≥ A N^{1/(1+α)}) ≤ C A^{-(1+α)}` for all `A ≥ 1`, and
`E L₁^q ≤ (1 + qC/(1+α-q)) N^{q/(1+α)}` for all `0 < q < 1 + α`. -/
@[tag "JZ89"]
theorem measure_maxClusterIntersection_univ_ge_le_and_lintegral_rpow_le [Fintype V]
    [Nonempty V] (μ : Measure (Config V)) [IsProbabilityMeasure μ] {α C : ℝ} (hα : 0 < α)
    (hC : 1 ≤ C)
    (htail : ∀ (v : V) (k : ℕ), 1 ≤ k →
      μ {ω | k ≤ (cluster ω v).ncard} ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-α))) :
    (∀ A : ℝ, 1 ≤ A →
      μ {ω | A * (Fintype.card V : ℝ) ^ (1 / (1 + α)) ≤
          (maxClusterIntersection Finset.univ ω : ℝ)} ≤
        ENNReal.ofReal (C * A ^ (-(1 + α)))) ∧
    (∀ q : ℝ, 0 < q → q < 1 + α →
      ∫⁻ ω, ENNReal.ofReal ((maxClusterIntersection Finset.univ ω : ℝ) ^ q) ∂μ ≤
        ENNReal.ofReal ((1 + q * C / (1 + α - q)) * (Fintype.card V : ℝ) ^ (q / (1 + α)))) :=
  ⟨fun _ hA => measure_maxClusterIntersection_univ_ge_le μ hα (by linarith) htail hA,
    fun _ hq hqα =>
      lintegral_maxClusterIntersection_univ_rpow_le μ hα (by linarith) htail hq hqα⟩

/-- Largest component of independent bond percolation on a finite graph: with `N` vertices,
`M = max_v E|K_v|` and `L₁ = max_v |K_v|`, every real `k ≥ M²` satisfies
`P(L₁ ≥ k) ≤ √e N k^{-3/2} e^{-k/(2M²)}`; if `R = N/M³ ≥ √e`, then
`P(L₁ ≥ 2M² log R) ≤ √e (2 log R)^{-3/2}`; and if `M ≤ K N^{1/3}` for some `K > 0`, then
`P(L₁ ≥ A N^{2/3}) ≤ √e max(1, K³) A^{-3/2} e^{-A/(2K²)}` for every `A > 0`. -/
@[tag "3RIO"]
theorem law_le_maxClusterIntersection_univ_le_and_log_and_window [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval) :
    (∀ k : ℝ, (⨆ x, chi q x).toReal ^ 2 ≤ k →
      law q {ω | k ≤ (maxClusterIntersection Finset.univ ω : ℝ)} ≤
        ENNReal.ofReal (Real.sqrt (Real.exp 1) * Fintype.card V * k ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(k / (2 * (⨆ x, chi q x).toReal ^ 2))))) ∧
    (Real.sqrt (Real.exp 1) ≤ Fintype.card V / (⨆ x, chi q x).toReal ^ 3 →
      law q {ω | 2 * (⨆ x, chi q x).toReal ^ 2 *
          Real.log (Fintype.card V / (⨆ x, chi q x).toReal ^ 3) ≤
            (maxClusterIntersection Finset.univ ω : ℝ)} ≤
        ENNReal.ofReal (Real.sqrt (Real.exp 1) /
          (2 * Real.log (Fintype.card V / (⨆ x, chi q x).toReal ^ 3)) ^ (3 / 2 : ℝ))) ∧
    (∀ K : ℝ, 0 < K → (⨆ x, chi q x).toReal ≤ K * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) →
      ∀ A : ℝ, 0 < A →
        law q {ω | A * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
            (maxClusterIntersection Finset.univ ω : ℝ)} ≤
          ENNReal.ofReal (Real.sqrt (Real.exp 1) * max 1 (K ^ 3) * A ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(A / (2 * K ^ 2))))) :=
  ⟨fun _ hk => law_le_maxClusterIntersection_univ_le q hk,
    fun hR => law_le_maxClusterIntersection_univ_le_log q hR,
    fun _ hK hMK _ hA => law_le_maxClusterIntersection_univ_le_of_le_rpow q hK hMK hA⟩

end PercLib.Percolation.Bond
