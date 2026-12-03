/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the expected largest-cluster bound on a finite graph. All
mathematical inputs are proved in the imported modules.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.LargestClusterExpectation

/-!
# Expected size of the largest cluster: correspondence

Wiki correspondence for the logarithmic bound on the expected largest cluster of independent
bond percolation on a finite graph in terms of the maximal susceptibility.

## Main results

* `lintegral_maxCluster_le_two_mul_sq_mul_log`
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ENNReal

namespace PercLib.Percolation.Bond
variable {V : Type*}

/-- Logarithmic largest-cluster bound: for independent bonds with arbitrary probabilities on a
finite set of `N` vertices, with `M = max_x E|K_x|` and `L₁ = max_x |K_x|`, if
`R = N / M³ ≥ e⁶` then `E L₁ ≤ 2 M² log R`. -/
@[tag "WM3D"]
theorem lintegral_maxCluster_le_two_mul_sq_mul_log [Fintype V] (q : Sym2 V → unitInterval)
    (hR : exp 6 ≤ (Fintype.card V : ℝ) / (⨆ x, chi q x).toReal ^ 3) :
    ∫⁻ ω, (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ∂(law q) ≤
      ENNReal.ofReal (2 * (⨆ x, chi q x).toReal ^ 2 *
        log ((Fintype.card V : ℝ) / (⨆ x, chi q x).toReal ^ 3)) :=
  lintegral_maxClusterIntersection_univ_le_mul_log q hR

end PercLib.Percolation.Bond
