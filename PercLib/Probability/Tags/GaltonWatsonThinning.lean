/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the near-critical survival probability of a Galton–Watson process
with binomially thinned offspring, proved in `PercLib.Probability.GaltonWatson.Thinning`.
Mathematical reference: K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
Chapter I. No new definitions.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.GaltonWatson.Thinning

/-!
# Galton–Watson process with thinned offspring: near-critical survival

## Main results

* `PercLib.Probability.thinned_survival_threshold_and_asymptotic`: for an offspring law with
  mean `μ > 1` and finite second moment, thinned binomially with retention probability `p`,
  the second factorial moment `ν` is finite and positive, survival has probability zero for
  `p ≤ 1/μ` and positive probability for `p > 1/μ`, and `ρ(p) ∼ 2μ³/ν · (p - 1/μ)` as
  `p ↓ 1/μ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PercLib.Probability

/-- **Near-critical survival under independent offspring thinning.** Let `η` be an offspring
law with mean `μ = ∑ₙ n η(n) > 1` and `∑ₙ n² η(n) < ∞`, and put `ν = ∑ₙ n (n - 1) η(n)`. For
`p ∈ [0, 1]` let `ξ p` be the law of the number of children kept when each of the `η` children
is kept independently with probability `p`, so that `ξ p` assigns `k` the mass
`∑ₙ η(n) (n choose k) pᵏ (1 - p)ⁿ⁻ᵏ`, and let `ρ(p)` be the survival probability of the
Galton–Watson process with offspring law `ξ p`. Then `ν` is finite and positive, `ρ(p) = 0`
for `p ≤ 1/μ`, `ρ(p) > 0` for `p > 1/μ`, and `ρ(p) / (p - 1/μ) → 2μ³/ν` as `p ↓ 1/μ`. -/
@[tag "XXQK"]
theorem thinned_survival_threshold_and_asymptotic (η : PMF ℕ) (ξ : ℝ → PMF ℕ)
    (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k))) :
    (Summable (fun n : ℕ => (n : ℝ) * (n - 1) * (η n).toReal) ∧
        0 < ∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal) ∧
      (∀ p ∈ Icc 0 (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal),
        (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0} = 0) ∧
      (∀ p ∈ Ioc (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal) 1,
        0 < (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0}) ∧
      Tendsto (fun p => (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0} /
          (p - 1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal))
        (𝓝[>] (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal))
        (𝓝 (2 * (∑' n : ℕ, (n : ℝ) * (η n).toReal) ^ 3 /
          ∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal)) :=
  ⟨⟨summable_factorialMoment h2, factorialMoment_pos hμ h2⟩,
    fun _ hp => thinned_survival_eq_zero hξ hμ h2 hp,
    fun _ hp => thinned_survival_pos hξ hμ h2 hp,
    tendsto_thinned_survival_div hξ hμ h2⟩

end PercLib.Probability
