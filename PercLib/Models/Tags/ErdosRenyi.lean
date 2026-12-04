/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Models.ErdosRenyi

/-!
# Mean susceptibility of Erdős–Rényi graphs: correspondence

## Main results

* `erdosRenyi_mean_susceptibility_le`
-/

@[expose] public section

noncomputable section

open PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.Models

/-- In `G(n,p)`, if `(n - 1) p < 1`, the mean susceptibility is at most
`1 / (1 - (n - 1) p)`. The diagonal of the bond profile is arbitrary. -/
@[tag "MIQ7"]
theorem erdosRenyi_mean_susceptibility_le (n : ℕ) (q : Sym2 (Fin n) → unitInterval)
    (p : unitInterval) (hq : ∀ v w, v ≠ w → q s(v, w) = p)
    (hp : ((n - 1 : ℕ) : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) < 1) :
    (∑ x, chi q x) / n ≤ (1 - ((n - 1 : ℕ) : ℝ≥0∞) *
      (unitInterval.toNNReal p : ℝ≥0∞))⁻¹ :=
  sum_chi_div_le_of_completeGraph n q p hq hp

end PercLib.Models
