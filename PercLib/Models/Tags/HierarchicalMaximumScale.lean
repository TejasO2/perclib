/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Statements restating this library's theorems on the largest restricted cluster of an
ancestrally good block. No upstream code is copied and no definition is added. Mathematical
reference: T. Hutchcroft, *Sharp hierarchical upper bounds on the critical two-point function
for long-range percolation on ℤ^d*, arXiv:2202.07634v2, Proposition 2.4 (with the
level-dependent threshold `L^{sn}`).
-/
module

public import PercLib.Meta.Tag
public import PercLib.Models.HierarchicalComparison.MaximumScale

/-!
# Ancestrally good blocks have a bounded maximum-cluster scale (tagged statements)

Every statement is assembled from lemmas proved in the imported modules; no new mathematics.

## Main results

* `ancestrally_good_sq_blockScale_lt`: for `L` large, the quantile of the largest restricted
  cluster intersection with an ancestrally good level-`n` block satisfies
  `M_B² < A/(cβ) L^{sn}` below the critical intensity.
-/

@[expose] public section

open scoped ENNReal NNReal
open PercLib.Percolation.Bond

namespace PercLib.Models

/-- **Ancestrally good blocks have a bounded maximum-cluster scale.** Let `0 < α < d` and
`s = d + α`. There is `L₀`, depending on `d` and `α` only, such that for every integer `L ≥ L₀`
there is `A`, depending on `d`, `L` and `α` only, with the following property. Let `c > 0` and
let `J` be a translation-invariant kernel on `ℤ^d` with finite row sum and
`J(x, y) ≥ c ‖x - y‖_∞^{-s}` for `x ≠ y`. For every digit hierarchy `σ` with base `L`, every
intensity `0 < β < β_c` and every ancestrally good level-`n` block `B` (the level-`n` block of
`z`), the quantile `M_B` of the largest restricted intersection satisfies
`M_B² < A/(cβ) L^{sn}`. -/
@[tag "27T8"]
theorem ancestrally_good_sq_blockScale_lt {d : ℕ} {α : ℝ} (hα : 0 < α) (hαd : α < d) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ A : ℝ, ∀ (c : ℝ≥0) (J : Sym2 (Fin d → ℤ) → ℝ≥0), 0 < c →
      (∀ u v x : Fin d → ℤ, J s(u + x, v + x) = J s(u, v)) →
      ∑' x : Fin d → ℤ, (J s(0, x) : ℝ≥0∞) < ⊤ →
      (∀ x y : Fin d → ℤ, x ≠ y → (c : ℝ) * ‖x - y‖ ^ (-((d : ℝ) + α)) ≤ J s(x, y)) →
      ∀ (σ : DigitHierarchy d L) (β : ℝ≥0), 0 < β → (β : ℝ≥0∞) < globalCriticalIntensity J →
      ∀ (n : ℕ) (z : Fin d → ℤ), σ.IsAncestrallyGood J c ((d : ℝ) + α) β n z →
        (σ.blockScale J c ((d : ℝ) + α) β n z : ℝ) ^ 2 <
          A / ((c : ℝ) * β) * (L : ℝ) ^ (((d : ℝ) + α) * n) :=
  exists_sq_blockScale_lt hα hαd

end PercLib.Models
