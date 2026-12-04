/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.Exploration.Transcript

/-! # Sampling and the closed product: correspondence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

/-- Coordinate sampling, independence of disjoint blocks, and the closed product. -/
@[tag "QH7Q"]
theorem prodBernoulli_sampling_blocks_closed_product {I B J : Type*} (q : I → unitInterval) :
    (∀ e : J → I, Function.Injective e →
      Measurable (fun ω : Set I => e ⁻¹' ω) ∧
        (prodBernoulli q).map (fun ω => e ⁻¹' ω) = prodBernoulli (q ∘ e)) ∧
    (∀ S : B → Set I, Pairwise (fun b c => Disjoint (S b) (S c)) →
      iIndepFun (fun b (ω : Set I) => (Subtype.val : S b → I) ⁻¹' ω) (prodBernoulli q)) ∧
    (∀ (T : Set I) [Countable T], prodBernoulli q {ω | ω ∩ T = ∅} =
      ∏' i : T, ((1 : ℝ≥0∞) - unitInterval.toNNReal (q i))) ∧
    (∀ (T : Set I) [Countable T] (β : ℝ) (w : T → ℝ), 0 ≤ β → (∀ i, 0 ≤ w i) →
      Summable w → (∀ i : T, (q i : ℝ) = 1 - Real.exp (-β * w i)) →
        prodBernoulli q {ω | ω ∩ T = ∅} = ENNReal.ofReal (Real.exp (-β * ∑' i, w i))) :=
  ⟨fun _ he => prodBernoulli_sample q he, iIndepFun_prodBernoulli_blocks q,
    prodBernoulli_inter_eq_empty q, fun T _ β w _ _ => prodBernoulli_inter_eq_empty_exp q T β w⟩

end PercLib.Probability
