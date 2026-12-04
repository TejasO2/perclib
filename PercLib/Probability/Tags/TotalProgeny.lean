/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.TotalProgeny

/-! # Total progeny of a Galton–Watson forest: correspondence -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PercLib.Probability

/-- Dwass's formula for a Galton–Watson forest represented by its breadth-first
queue. Total progeny is the first positive time the queue is empty, and is
infinite if the queue never empties. -/
@[tag "UPOZ"]
theorem dwass_totalProgeny {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℕ) (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {m : ℕ} (hm : 1 ≤ m) :
    let E (k : ℕ) : Set Ω := {ω | IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ t ∈ range j, ((ξ t ω : ℤ) - 1) = 0} k}
    (∀ k, m ≤ k → (P (E k)).toReal =
      (m / k : ℝ) * (P {ω | ∑ t ∈ range k, ξ t ω = k - m}).toReal) ∧
      (∀ k, k < m → P (E k) = 0) :=
  ⟨fun _ hk => measure_queue_empty_eq ξ hξ hind hid hm hk,
    fun _ hk => measure_queue_empty_before_eq_zero P ξ hk⟩

end PercLib.Probability
