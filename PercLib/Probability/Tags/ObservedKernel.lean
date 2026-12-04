/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.ObservedKernel

/-! # Conditional resampling of unobserved coordinates: correspondence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

/-- Keeping the observed coordinates and resampling the complement gives a
version of the conditional configuration law given the observed restriction. -/
@[tag "D9KI"]
theorem observedKernel_conditionalLaw {ι : Type*} [Countable ι] (q : ι → unitInterval)
    (S : Set ι) :
    IsMarkovKernel (observedKernel q S) ∧
      (∀ (A : Set (Set ι)) (B : Set (Set S)), MeasurableSet A → MeasurableSet B →
        prodBernoulli q (A ∩ {ω | (Subtype.val ⁻¹' ω : Set S) ∈ B}) =
          ∫⁻ η in B, observedKernel q S η A ∂prodBernoulli (fun i : S => q i)) :=
  ⟨inferInstance, fun _ _ hA hB => prodBernoulli_inter_restrict_preimage q S hA hB⟩

end PercLib.Probability
