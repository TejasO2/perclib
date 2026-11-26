/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the exact small-field asymptotics of the ghost transform of an
`ℕ∞`-valued random variable. Every statement is assembled from lemmas proved in the imported
module; no new definition is introduced.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.GhostAsymptotics

/-!
# Ghost-field asymptotics: statement form

Restates, as one conjunction, results proved under their own names in
`PercLib.Probability.GhostAsymptotics`.

## Main results

* `ghost_field_asymptotics`
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PercLib.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ∞}

/-- For `m(γ) = E[1 - (1-γ)^T]`, written as `E[1 - e^{-hT}]` with `h = -log(1-γ)` and
`e^{-h·∞} = 0`: if `P(T ≥ n) ~ A n^{-α}` with `A, α > 0`, then `T` is almost surely finite
and, as `γ ↓ 0`, `m(γ)` is asymptotic to `A Γ(1-α) γ^α` when `α < 1`, to `A γ log(1/γ)`
when `α = 1`, and to `γ E T` with `E T` finite when `α > 1`. If only
`log P(T ≥ n) / log n → -α`, then `log m(γ) / log γ → min(α, 1)`. -/
@[tag "FZQQ"]
theorem ghost_field_asymptotics (hT : Measurable T) {α : ℝ} (hα : 0 < α) :
    (∀ A : ℝ, 0 < A →
      Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-α)))
        atTop (𝓝 1) →
      μ {ω | T ω = ⊤} = 0 ∧
      (α < 1 → Tendsto (fun γ : ℝ =>
        (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
          ∂μ).toReal / (A * Real.Gamma (1 - α) * γ ^ α)) (𝓝[>] 0) (𝓝 1)) ∧
      (α = 1 → Tendsto (fun γ : ℝ =>
        (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
          ∂μ).toReal / (A * γ * Real.log (1 / γ))) (𝓝[>] 0) (𝓝 1)) ∧
      (1 < α → ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ ⊤ ∧ Tendsto (fun γ : ℝ =>
        (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
          ∂μ).toReal / (γ * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal)) (𝓝[>] 0) (𝓝 1))) ∧
    (Tendsto (fun n : ℕ => Real.log (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / Real.log n)
        atTop (𝓝 (-α)) →
      Tendsto (fun γ : ℝ => Real.log
        (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
          ∂μ).toReal / Real.log γ) (𝓝[>] 0) (𝓝 (min α 1))) :=
  ⟨fun _ hA htail =>
    ⟨measure_eq_top_eq_zero_of_tendsto_div_rpow hA hα htail,
      fun hα1 => tendsto_ghost_neg_log_div_gamma hT hA hα hα1 htail,
      fun hα1 => by subst hα1; exact tendsto_ghost_neg_log_div_of_eq_one hT hA htail,
      fun hα1 => ⟨(lintegral_enat_ne_top_and_ne_zero hT hA hα1 htail).1,
        tendsto_ghost_neg_log_div_mean hT (lintegral_enat_ne_top_and_ne_zero hT hA hα1 htail).1
          (lintegral_enat_ne_top_and_ne_zero hT hA hα1 htail).2⟩⟩,
    fun htail => tendsto_log_ghost_neg_log_div_log hT hα htail⟩

end PercLib.Probability
