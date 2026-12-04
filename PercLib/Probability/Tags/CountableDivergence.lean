/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.CountableDivergence

/-! # Countable relative entropy: correspondence -/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace PercLib.Probability

open scoped Classical in
/-- The countable log-ratio series computes relative entropy. Its negative part is
summable, and its sum is nonnegative when both terms are supported and the series converges. -/
@[tag "UVKE"]
theorem klDiv_toMeasure_countable_formula {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ ν : PMF S) :
    let f (s : S) := (μ s).toReal * Real.log ((μ s).toReal / (ν s).toReal)
    klDiv μ.toMeasure ν.toMeasure =
      (if (∃ s, μ s ≠ 0 ∧ ν s = 0) ∨ ¬ Summable f then ⊤
        else ENNReal.ofReal (∑' s, f s)) ∧
      Summable (fun s => max 0 (-f s)) ∧
      ((∀ s, ν s = 0 → μ s = 0) → Summable f → 0 ≤ ∑' s, f s) :=
  ⟨klDiv_toMeasure_eq μ ν, summable_klTerm_negPart μ ν, tsum_klTerm_nonneg μ ν⟩

end PercLib.Probability
