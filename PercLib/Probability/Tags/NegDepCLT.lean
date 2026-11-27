/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the central limit theorem for ordered negatively dependent sums. All
mathematical inputs come from the imported modules; no source proof is copied.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.NegDepCLT

/-!
# Gaussian limits for ordered negatively dependent sums: correspondence

Wiki correspondence for the central limit theorem for triangular arrays in which each summand is
negatively quadrant dependent with the sum of the preceding ones, under the Lindeberg condition
and a negligible variance deficit. Each row may live on its own probability space.

## Main results

* `ProbabilityTheory.negDep_sum_tight_and_unifIntegrable_and_convexOrder_and_tendsto`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset PercLib.Probability
open scoped Topology

namespace ProbabilityTheory

/-- For each `n` let `Z n 0, …, Z n (k n - 1)` be square-integrable real random variables on a
probability space `(Ω n, μ n)`, each negatively quadrant dependent with the sum of the preceding
ones. Put `D n = ∑ i (Z n i - E Z n i)` and `V n = ∑ i Var (Z n i) > 0`, and assume the Lindeberg
condition `V n⁻¹ ∑ i E[(Z n i - E Z n i)² ; |Z n i - E Z n i| > ε √(V n)] → 0` for every
`ε > 0`. Then the laws of `D n / √(V n)` are tight, their squares are uniformly integrable, and
every subsequential weak limit is below the standard Gaussian in the convex order. If moreover
`Var (D n) / V n → 1`, then `D n / √(V n)` converges in distribution to a standard Gaussian,
`Var (D n) > 0` for all large `n`, the same convergence holds for `D n / √(Var (D n))`, and for
`0 < r ≤ 2` the absolute `r`-th moments of both normalised sums converge to the Gaussian
ones. -/
@[tag "25Z0"]
theorem negDep_sum_tight_and_unifIntegrable_and_convexOrder_and_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {k : ℕ → ℕ} {Z : ∀ n, ℕ → Ω n → ℝ}
    (hmeas : ∀ n, ∀ i < k n, Measurable (Z n i)) (h2 : ∀ n, ∀ i < k n, MemLp (Z n i) 2 (μ n))
    (hnqd : ∀ n, ∀ i < k n, ∀ u v,
      (μ n).real ({ω | u ≤ ∑ j ∈ range i, Z n j ω} ∩ {ω | v ≤ Z n i ω}) ≤
        (μ n).real {ω | u ≤ ∑ j ∈ range i, Z n j ω} * (μ n).real {ω | v ≤ Z n i ω})
    (hV : ∀ n, 0 < ∑ i ∈ range (k n), variance (Z n i) (μ n))
    (hL : ∀ ε > 0, Tendsto (fun n =>
      (∑ i ∈ range (k n), ∫ ω in {ω | ε * √(∑ i ∈ range (k n), variance (Z n i) (μ n)) <
          |Z n i ω - ∫ ω', Z n i ω' ∂μ n|}, (Z n i ω - ∫ ω', Z n i ω' ∂μ n) ^ 2 ∂μ n) /
        ∑ i ∈ range (k n), variance (Z n i) (μ n)) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n => (μ n).map fun ω =>
        (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
          √(∑ i ∈ range (k n), variance (Z n i) (μ n))) ∧
      UnifIntegrableAlong (fun x : ℝ => x ^ 2) (fun n => (μ n).map fun ω =>
        (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
          √(∑ i ∈ range (k n), variance (Z n i) (μ n))) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(μ (φ n)).map fun ω =>
          (∑ i ∈ range (k (φ n)), (Z (φ n) i ω - ∫ ω', Z (φ n) i ω' ∂μ (φ n))) /
            √(∑ i ∈ range (k (φ n)), variance (Z (φ n) i) (μ (φ n))), inferInstance⟩) atTop
            (𝓝 ν) →
        ConvexOrder ν (gaussianReal 0 1)) ∧
      (Tendsto (fun n =>
          variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n) /
            ∑ i ∈ range (k n), variance (Z n i) (μ n)) atTop (𝓝 1) →
        TendstoInDistribution (fun n ω => (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
            √(∑ i ∈ range (k n), variance (Z n i) (μ n))) atTop id μ (gaussianReal 0 1) ∧
          (∀ᶠ n in atTop,
            0 < variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n)) ∧
          TendstoInDistribution (fun n ω =>
            (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
              √(variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n)))
            atTop id μ (gaussianReal 0 1) ∧
          ∀ r : ℝ, 0 < r → r ≤ 2 →
            Tendsto (fun n => ∫ ω, |(∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
              √(∑ i ∈ range (k n), variance (Z n i) (μ n))| ^ r ∂μ n) atTop
              (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) ∧
            Tendsto (fun n => ∫ ω, |(∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
              √(variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n))| ^
                r ∂μ n) atTop (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1))) :=
  ⟨isTightMeasureSet_negDep_sum hmeas h2 hnqd hV hL,
    unifIntegrableAlong_sq_negDep_sum hmeas h2 hnqd hV hL,
    fun _ hφ _ hlim => convexOrder_gaussian_of_tendsto_negDep_sum hmeas h2 hnqd hV hL hφ hlim,
    fun hvar => tendstoInDistribution_negDep_sum hmeas h2 hnqd hV hL hvar⟩

end ProbabilityTheory
