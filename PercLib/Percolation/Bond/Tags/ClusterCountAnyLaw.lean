/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.ClusterCount

/-!
# Component counts under an arbitrary probability law

## Main results

* `card_connectedComponent_and_integral_eq_sum_inv`
-/

@[expose] public section

open MeasureTheory

namespace PercLib.Percolation.Bond

/-- On a finite vertex set, summing reciprocal cluster sizes counts the components.
Under any probability law, the expected component count is the sum of the expected
reciprocal cluster sizes. -/
@[tag "ZAIH"]
theorem card_connectedComponent_and_integral_eq_sum_inv {V : Type*} [Fintype V] :
    (∀ ω : Config V,
      (Nat.card (openGraph ω).ConnectedComponent : ℝ) =
        ∑ v, 1 / ((cluster ω v).ncard : ℝ)) ∧
    (∀ (μ : Measure (Config V)) [IsProbabilityMeasure μ],
      (∫ ω, (Nat.card (openGraph ω).ConnectedComponent : ℝ) ∂μ) =
        ∑ v, ∫ ω, 1 / ((cluster ω v).ncard : ℝ) ∂μ) :=
  ⟨card_connectedComponent_eq_sum_inv, fun μ _ => integral_card_connectedComponent μ⟩

end PercLib.Percolation.Bond
