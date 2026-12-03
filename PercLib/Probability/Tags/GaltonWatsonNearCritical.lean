/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrappers for the near-critical survival probability of a varying family of
Galton–Watson offspring laws, proved in `PercLib.Probability.GaltonWatson.NearCritical`.
Mathematical reference: K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
Chapter I. No new definitions.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.GaltonWatson.NearCritical

/-!
# Near-critical survival for varying offspring laws

## Main results

* `PercLib.Probability.survival_isEquivalent_of_uniformIntegrable_sq`: offspring laws `ξ j` with
  means `m j > 1`, `m j → 1`, converging in law to a law of mean one and variance
  `σ² ∈ (0, ∞)`, with uniformly integrable squares, have survival probabilities
  `ρ j ∼ 2 (m j - 1) / σ² ∼ 2 (m j - 1) / E[ξ j (ξ j - 1)]`.
* `PercLib.Probability.twoPoint_moments_and_survival_eq_one`: the two-point laws on `{1, j}`
  have `m = 1 + 1/j`, `E[ξ(ξ - 1)] = 1`, `E[ξ²] = 2 + 1/j` and survival probability one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

namespace PercLib.Probability

/-- **Near-critical survival with uniformly integrable squared offspring.** Let `ξ j` be
offspring laws with means `m j = ∑ₖ k ξ j k > 1` tending to one, converging in law to `η`,
where `η` has mean one and variance `σ² = ∑ₖ (k - 1)² η k ∈ (0, ∞)`, and suppose
`lim_{R → ∞} sup_j E[ξ_j² ; ξ_j > R] = 0`. If `ρ j` is the survival probability of the
Galton–Watson process with offspring law `ξ j`, then `ρ j ∼ 2 (m j - 1) / σ²` and
`ρ j ∼ 2 (m j - 1) / E[ξ j (ξ j - 1)]`. -/
@[tag "N9P5"]
theorem survival_isEquivalent_of_uniformIntegrable_sq (ξ : ℕ → PMF ℕ) (η : PMF ℕ)
    (hm : ∀ j, 1 < ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal)
    (hm1 : Tendsto (fun j => ∑' k : ℕ, (k : ℝ) * (ξ j k).toReal) atTop (𝓝 1))
    (hlaw : Tendsto (β := ProbabilityMeasure ℕ) (fun j => ⟨(ξ j).toMeasure, inferInstance⟩)
      atTop (𝓝 ⟨η.toMeasure, inferInstance⟩))
    (hmean : ∑' k : ℕ, (k : ℝ≥0∞) * η k = 1) {σ2 : ℝ}
    (hσ : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (η k).toReal) σ2) (hσ0 : 0 < σ2)
    (hUI : Tendsto (fun R : ℕ => ⨆ j, ∑' k : ℕ, if R < k then (k : ℝ≥0∞) ^ 2 * ξ j k else 0)
      atTop (𝓝 0)) :
    ((fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) ~[atTop]
      fun j => 2 * (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) / σ2) ∧
    ((fun j => (galtonWatsonMeasure (ξ j)).real {ω | ∀ n, generationSize n ω ≠ 0}) ~[atTop]
      fun j => 2 * (∑' k : ℕ, (k : ℝ) * (ξ j k).toReal - 1) /
        ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ j k).toReal) :=
  ⟨isEquivalent_survival_of_tendsto_law ξ η hm hm1 hlaw hmean hσ hσ0 hUI,
    isEquivalent_survival_factorialMoment_of_tendsto_law ξ η hm hm1 hlaw hmean hσ hσ0 hUI⟩

/-- **Finite second moments alone do not give the near-critical asymptotic.** For `j ≥ 2` let
`ξ` put mass `1 / (j (j - 1))` at `j` and the rest at `1`. Then `m = 1 + 1/j`,
`E[ξ(ξ - 1)] = 1`, `E[ξ²] = 2 + 1/j`, and the survival probability is `1`. -/
@[tag "Q4NA"]
theorem twoPoint_moments_and_survival_eq_one {j : ℕ} (hj : 2 ≤ j) (ξ : PMF ℕ)
    (hξ : ∀ k, (ξ k).toReal = if k = j then 1 / ((j : ℝ) * (j - 1))
      else if k = 1 then 1 - 1 / ((j : ℝ) * (j - 1)) else 0) :
    ∑' k : ℕ, (k : ℝ) * (ξ k).toReal = 1 + 1 / j ∧
      ∑' k : ℕ, (k : ℝ) * (k - 1) * (ξ k).toReal = 1 ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * (ξ k).toReal = 2 + 1 / j ∧
      (galtonWatsonMeasure ξ).real {ω | ∀ n, generationSize n ω ≠ 0} = 1 :=
  ⟨tsum_natCast_mul_twoPoint hj ξ hξ, tsum_factorialMoment_twoPoint hj ξ hξ,
    tsum_sq_mul_twoPoint hj ξ hξ, measureReal_survival_twoPoint hj ξ hξ⟩

end PercLib.Probability
