/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Mathematical reference: K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
Chapter I (extinction criterion and the fixed-point characterisation of the extinction
probability). The near-critical expansion is an elementary second-order Taylor argument.
-/
module

public import PercLib.Probability.GaltonWatson
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Galton–Watson processes with binomially thinned offspring

Let `η` be an offspring law with mean `μ > 1` and finite second moment, and let `ξ p` be the
law obtained by keeping each child independently with probability `p`, so that conditionally
on `η = n` the thinned number of children is `Binomial(n, p)`. We show that the survival
probability `ρ(p)` of the Galton–Watson process with offspring law `ξ p` vanishes for
`p ≤ 1/μ`, is positive for `p > 1/μ`, and satisfies `ρ(p) ∼ 2μ³/ν · (p - 1/μ)` as `p ↓ 1/μ`,
where `ν = E[η(η - 1)]`.

The thinned law enters only through its point masses, so the results take any family
`ξ : ℝ → PMF ℕ` with `ξ p k = ∑ₙ η(n) (n choose k) pᵏ (1 - p)ⁿ⁻ᵏ` for `p ∈ [0, 1]`.

## Main results

* `PercLib.Probability.one_sub_pow_eq_quadratic`: `(1 - u)ⁿ = 1 - n u + u² dₙ(u)` with the
  explicit polynomial `dₙ(u) = ∑_{j<n} ∑_{i<j} (1 - u)ⁱ`.
* `PercLib.Probability.exists_thinned`: the thinned family exists.
* `PercLib.Probability.thinned_genFun`, `PercLib.Probability.thinned_mean`: the generating
  function of the thinned law is `φ(1 - p + p s)`, and its mean is `p μ`.
* `PercLib.Probability.thinned_survival_eq_zero`,
  `PercLib.Probability.thinned_survival_pos`: the threshold is `1/μ`.
* `PercLib.Probability.tendsto_thinned_survival_div`: `ρ(p) / (p - 1/μ) → 2μ³/ν` as
  `p ↓ 1/μ`.
-/

@[expose] public section

open MeasureTheory Set Filter Finset Topology
open scoped ENNReal

namespace PercLib.Probability

/-! ### A quadratic remainder for `(1 - u)ⁿ` -/

/-- **Second-order expansion of `(1 - u)ⁿ`** with an explicit polynomial remainder:
`(1 - u)ⁿ = 1 - n u + u² ∑_{j<n} ∑_{i<j} (1 - u)ⁱ`. -/
theorem one_sub_pow_eq_quadratic (u : ℝ) (n : ℕ) :
    (1 - u) ^ n = 1 - n * u + u ^ 2 * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := geom_sum_mul (1 - u) n
    rw [pow_succ, sum_range_succ]
    push_cast
    linear_combination (1 - u) * ih + u * h + u * ih

/-- The remainder `∑_{j<n} ∑_{i<j} (1 - u)ⁱ` is nonnegative for `u ≤ 1`. -/
theorem sum_sum_one_sub_pow_nonneg {u : ℝ} (h1 : u ≤ 1) (n : ℕ) :
    0 ≤ ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.2 h1) _

/-- The remainder is at most its value `n (n - 1) / 2` at `u = 0`, for `u ∈ [0, 1]`. -/
theorem sum_sum_one_sub_pow_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i ≤ n * (n - 1) / 2 := by
  have hle : ∀ j : ℕ, ∑ i ∈ range j, (1 - u) ^ i ≤ j := fun j => by
    calc ∑ i ∈ range j, (1 - u) ^ i ≤ ∑ _i ∈ range j, (1 : ℝ) :=
          sum_le_sum fun _ _ => pow_le_one₀ (sub_nonneg.2 h1) (by linarith)
      _ = j := by simp
  refine (sum_le_sum fun j _ => hle j).trans_eq ?_
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- At `u = 0` the remainder equals `n (n - 1) / 2`. -/
theorem sum_sum_one_sub_zero_pow (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, (1 - (0 : ℝ)) ^ i = n * (n - 1) / 2 := by
  simp only [sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The remainder is at least `n - 1` for `u ∈ [0, 1]`. -/
theorem sub_one_le_sum_sum_one_sub_pow {u : ℝ} (h1 : u ≤ 1) (n : ℕ) :
    (n : ℝ) - 1 ≤ ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i := by
  rcases n with _ | n
  · simp
  rw [sum_range_succ']
  have h : ∀ j ∈ range n, (1 : ℝ) ≤ ∑ i ∈ range (j + 1), (1 - u) ^ i := fun j _ => by
    rw [sum_range_succ']
    simp only [pow_zero, le_add_iff_nonneg_left]
    exact sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.2 h1) _
  have := sum_le_sum h
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
  simp only [range_zero, sum_empty, add_zero]
  push_cast
  linarith

/-! ### Binomial sums -/

/-- The binomial generating function: `∑_{k ≤ n} (n choose k) pᵏ (1 - p)ⁿ⁻ᵏ sᵏ = (1 - p + p s)ⁿ`. -/
theorem sum_choose_mul_pow_mul_pow (p s : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k * p ^ k * (1 - p) ^ (n - k)) * s ^ k =
      (1 - p + p * s) ^ n := by
  rw [show 1 - p + p * s = p * s + (1 - p) by ring, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow]; ring

/-- The binomial mean: `∑_{k ≤ n} k (n choose k) pᵏ (1 - p)ⁿ⁻ᵏ = n p`. -/
theorem sum_mul_choose_mul_pow_mul_pow (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * (n.choose k * p ^ k * (1 - p) ^ (n - k)) = n * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul (R := ℝ) n)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, mul_assoc] using h

/-- A binomial weight lies in `[0, 1]`. -/
theorem choose_mul_pow_mul_pow_le_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n k : ℕ) :
    (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) ≤ 1 := by
  have h0 : ∀ k, 0 ≤ (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) := fun k => by
    have := sub_nonneg.2 hp.2; have := hp.1; positivity
  rcases le_or_gt k n with hk | hk
  · have h := sum_choose_mul_pow_mul_pow p 1 n
    simp only [mul_one, one_pow, sub_add_cancel] at h
    exact (single_le_sum (f := fun k => (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ))
      (fun k _ => h0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans_eq h
  · simp [Nat.choose_eq_zero_of_lt hk]

/-! ### The thinned offspring law -/

variable {η : PMF ℕ} {ξ : ℝ → PMF ℕ}

/-- The point masses of the thinned law as an extended-real mixture of binomial weights. -/
theorem thinned_apply_eq_tsum
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ξ p k = ∑' n, η n * ENNReal.ofReal (n.choose k * p ^ k * (1 - p) ^ (n - k)) := by
  have hb0 : ∀ n : ℕ, 0 ≤ (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) := fun n => by
    have := sub_nonneg.2 hp.2; have := hp.1; positivity
  have hs : Summable fun n => (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)) :=
    (ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
      (fun n => mul_nonneg ENNReal.toReal_nonneg (hb0 n))
      (fun n => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (choose_mul_pow_mul_pow_le_one hp n k))
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ k), hξ p hp k,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ENNReal.toReal_nonneg (hb0 n)) hs]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- The binomial weight vanishes beyond `n`, so a `k`-series of weights is a finite sum. -/
theorem tsum_ofReal_choose_mul (p : ℝ) (n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    ∑' k, ENNReal.ofReal (g k * (n.choose k * p ^ k * (1 - p) ^ (n - k))) =
      ENNReal.ofReal (∑ k ∈ range (n + 1), g k * (n.choose k * p ^ k * (1 - p) ^ (n - k))) := by
  have hb0 : ∀ k : ℕ, 0 ≤ (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) := fun k => by
    have := sub_nonneg.2 hp.2; have := hp.1; positivity
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hg k) (hb0 k)]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]

/-- **Generating function of the thinned law**: `∑ₖ ξ_p(k) sᵏ = ∑ₙ η(n) (1 - p + p s)ⁿ`. -/
theorem thinned_genFun
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑' k, ξ p k * ENNReal.ofReal s ^ k = ∑' n, η n * ENNReal.ofReal ((1 - p + p * s) ^ n) := by
  simp_rw [thinned_apply_eq_tsum hξ hp, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  have := tsum_ofReal_choose_mul p n (fun k => s ^ k) (fun k => pow_nonneg hs k) hp
  simp_rw [mul_comm (s ^ _)] at this
  rw [← sum_choose_mul_pow_mul_pow, ← this]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_pow hs,
    ← ENNReal.ofReal_mul (by have := sub_nonneg.2 hp.2; have := hp.1; positivity)]
  ring_nf

/-- **Mean of the thinned law**: `∑ₖ k ξ_p(k) = p ∑ₙ n η(n)`. -/
theorem thinned_mean
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * ξ p k = ENNReal.ofReal p * ∑' n : ℕ, (n : ℝ≥0∞) * η n := by
  simp_rw [thinned_apply_eq_tsum hξ hp, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  simp_rw [mul_left_comm (_ : ℝ≥0∞) (η n), ENNReal.tsum_mul_left]
  rw [mul_comm (n : ℝ≥0∞), ← mul_assoc, mul_comm _ (η n), mul_assoc]
  congr 1
  have := tsum_ofReal_choose_mul p n (fun k => (k : ℝ)) (fun k => Nat.cast_nonneg k) hp
  rw [sum_mul_choose_mul_pow_mul_pow] at this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp.1, mul_comm p, ← this]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

omit ξ in
/-- **The thinned law exists**: for every offspring law `η` there is a family `ξ` of laws with
`ξ p k = ∑ₙ η(n) (n choose k) pᵏ (1 - p)ⁿ⁻ᵏ` for every `p ∈ [0, 1]`. -/
theorem exists_thinned (η : PMF ℕ) :
    ∃ ξ : ℝ → PMF ℕ, ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)) := by
  classical
  have key : ∀ p ∈ Icc (0 : ℝ) 1, HasSum (fun k => ∑' n,
      η n * ENNReal.ofReal (n.choose k * p ^ k * (1 - p) ^ (n - k))) 1 := fun p hp => by
    rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    have h1 : ∀ n : ℕ, ∑' k, ENNReal.ofReal (n.choose k * p ^ k * (1 - p) ^ (n - k)) = 1 :=
      fun n => by
        have h := tsum_ofReal_choose_mul p n (fun _ => 1) (fun _ => zero_le_one) hp
        have hs := sum_choose_mul_pow_mul_pow p 1 n
        simp only [one_mul, mul_one, one_pow, sub_add_cancel] at h hs
        rw [h, hs, ENNReal.ofReal_one]
    simp [h1, η.tsum_coe]
  refine ⟨fun p => if hp : p ∈ Icc (0 : ℝ) 1 then ⟨_, key p hp⟩ else η, fun p hp k => ?_⟩
  simp only [hp, ↓reduceDIte]
  change (∑' n, η n * ENNReal.ofReal (n.choose k * p ^ k * (1 - p) ^ (n - k))).toReal = _
  have hb0 : ∀ n : ℕ, 0 ≤ (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) := fun n => by
    have := sub_nonneg.2 hp.2; have := hp.1; positivity
  rw [ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 _)]

/-! ### Moments of the offspring law -/

omit ξ in
/-- A finite second moment gives a finite mean. -/
theorem summable_natCast_mul_toReal (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) :
    Summable fun n : ℕ => (n : ℝ) * (η n).toReal :=
  h2.of_nonneg_of_le (fun n => mul_nonneg n.cast_nonneg ENNReal.toReal_nonneg) fun n =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero n)
      ENNReal.toReal_nonneg

omit ξ in
/-- The extended mean of `η` is the real mean when the latter is summable. -/
theorem tsum_natCast_mul_eq_ofReal (h1 : Summable fun n : ℕ => (n : ℝ) * (η n).toReal) :
    ∑' n : ℕ, (n : ℝ≥0∞) * η n = ENNReal.ofReal (∑' n : ℕ, (n : ℝ) * (η n).toReal) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg n.cast_nonneg ENNReal.toReal_nonneg) h1]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

omit ξ in
/-- The second factorial moment `ν = ∑ₙ n (n - 1) η(n)` is summable. -/
theorem summable_factorialMoment (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) :
    Summable fun n : ℕ => (n : ℝ) * (n - 1) * (η n).toReal := by
  refine h2.of_nonneg_of_le (fun n => mul_nonneg ?_ ENNReal.toReal_nonneg) fun n =>
    mul_le_mul_of_nonneg_right (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      ENNReal.toReal_nonneg
  rcases n with _ | n
  · simp
  · push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

omit ξ in
/-- The remainder series `D(u) = ∑ₙ η(n) dₙ(u)` is summable for `u ∈ [0, 1]`. -/
theorem summable_mul_sum_sum_one_sub_pow
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Summable fun n : ℕ => (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i := by
  refine h2.of_nonneg_of_le
    (fun n => mul_nonneg ENNReal.toReal_nonneg (sum_sum_one_sub_pow_nonneg h1 n)) fun n => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sum_sum_one_sub_pow_le h0 h1 n).trans ?_)
    ENNReal.toReal_nonneg
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

omit ξ in
/-- **Second-order expansion of the generating function at `1`**: for `u ∈ [0, 1]`,
`φ(1 - u) = 1 - μ u + u² D(u)` with `D(u) = ∑ₙ η(n) ∑_{j<n} ∑_{i<j} (1 - u)ⁱ`. -/
theorem tsum_mul_one_sub_pow_eq (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∑' n, (η n).toReal * (1 - u) ^ n =
      1 - (∑' n : ℕ, (n : ℝ) * (η n).toReal) * u +
        u ^ 2 * ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i := by
  have hs0 : Summable fun n => (η n).toReal :=
    ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' n, (η n).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (PMF.apply_ne_top η), η.tsum_coe, ENNReal.toReal_one]
  have hs1 := summable_natCast_mul_toReal h2
  have hs2 := summable_mul_sum_sum_one_sub_pow h2 h0 h1
  have H := (hs0.hasSum.sub (hs1.hasSum.mul_right u)).add (hs2.hasSum.mul_left (u ^ 2))
  rw [hsum1] at H
  refine HasSum.tsum_eq (H.congr_fun fun n => ?_)
  linear_combination (η n).toReal * one_sub_pow_eq_quadratic u n

omit ξ in
/-- The remainder series is at least `μ - 1` on `[0, 1]`. -/
theorem sub_one_le_tsum_mul_sum_sum (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (∑' n : ℕ, (n : ℝ) * (η n).toReal) - 1 ≤
      ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i := by
  have hs0 : Summable fun n => (η n).toReal :=
    ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' n, (η n).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (PMF.apply_ne_top η), η.tsum_coe, ENNReal.toReal_one]
  have hs1 := summable_natCast_mul_toReal h2
  have he : (∑' n : ℕ, (n : ℝ) * (η n).toReal) - 1 =
      ∑' n : ℕ, ((n : ℝ) * (η n).toReal - (η n).toReal) := by
    rw [hs1.tsum_sub hs0, hsum1]
  rw [he]
  refine (hs1.sub hs0).tsum_le_tsum (fun n => ?_) (summable_mul_sum_sum_one_sub_pow h2 h0 h1)
  rw [← sub_one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_one_le_sum_sum_one_sub_pow h1 n) ENNReal.toReal_nonneg

/-! ### Survival of the thinned process -/

/-- Survival probability as one minus the extinction probability. -/
theorem measureReal_survival_eq (q : PMF ℕ) :
    (galtonWatsonMeasure q).real {ω | ∀ n, generationSize n ω ≠ 0} =
      1 - (galtonWatsonMeasure q {ω | ∃ n, generationSize n ω = 0}).toReal := by
  have hE : MeasurableSet {ω : ℕ → ℕ → ℕ | ∃ n, generationSize n ω = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_eq_fun (measurable_generationSize n) measurable_const
  have hc : {ω : ℕ → ℕ → ℕ | ∀ n, generationSize n ω ≠ 0} =
      {ω | ∃ n, generationSize n ω = 0}ᶜ := by
    ext ω; simp
  rw [hc, measureReal_def, prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **Subcritical and critical thinning**: for `p ≤ 1/μ` the thinned process dies out almost
surely. -/
theorem thinned_survival_eq_zero
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    {p : ℝ} (hp : p ∈ Icc 0 (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal)) :
    (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0} = 0 := by
  set μ := ∑' n : ℕ, (n : ℝ) * (η n).toReal with hμdef
  have hμ0 : 0 < μ := by linarith
  have hpc : 1 / μ < 1 := (div_lt_one hμ0).2 hμ
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hpc.le⟩
  have hpμ : p * μ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp.2 hμ0.le; rwa [one_div_mul_cancel hμ0.ne'] at this
  have hmean : ∑' k : ℕ, (k : ℝ≥0∞) * ξ p k = ENNReal.ofReal (p * μ) := by
    rw [thinned_mean hξ hp1, tsum_natCast_mul_eq_ofReal (summable_natCast_mul_toReal h2),
      ← ENNReal.ofReal_mul hp1.1]
  rw [measureReal_survival_eq]
  rcases hpμ.lt_or_eq with hlt | heq
  · rw [galtonWatsonMeasure_extinction_eq_one_of_mean_lt_one _
      (by rw [hmean]; exact ENNReal.ofReal_lt_one.2 hlt)]
    simp
  · refine sub_eq_zero.2 ?_
    rw [galtonWatsonMeasure_extinction_eq_one_of_mean_eq_one _ (by rw [hmean, heq]; simp)]
    · simp
    intro h1
    have hlt1 : p < 1 := lt_of_le_of_lt hp.2 hpc
    have h0 : ξ p 0 ≠ 0 := by
      rw [thinned_apply_eq_tsum hξ hp1 0]
      intro h
      have hz := ENNReal.tsum_eq_zero.1 h
      have : ∀ n, η n = 0 := fun n => by
        have := hz n
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.2 (pow_pos (sub_pos.2 hlt1) n),
          or_false] at this
        exact this
      have h1' := η.tsum_coe
      simp [this] at h1'
    have hle := ENNReal.sum_le_tsum (f := fun k => ξ p k) ({0, 1} : Finset ℕ)
    rw [(ξ p).tsum_coe, sum_pair zero_ne_one, h1] at hle
    exact h0 (le_antisymm (by
      have : ξ p 0 + 1 ≤ 0 + 1 := by simpa using hle
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 this) bot_le)

/-- **Supercritical thinning**: for `p > 1/μ` the thinned process survives with positive
probability. -/
theorem thinned_survival_pos
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    {p : ℝ} (hp : p ∈ Ioc (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal) 1) :
    0 < (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0} := by
  set μ := ∑' n : ℕ, (n : ℝ) * (η n).toReal with hμdef
  have hμ0 : 0 < μ := by linarith
  have hp0 : 0 < p := lt_trans (by positivity) hp.1
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, hp.2⟩
  have hpμ : 1 < p * μ := by
    have := mul_lt_mul_of_pos_right hp.1 hμ0; rwa [one_div_mul_cancel hμ0.ne'] at this
  have hmean : ∑' k : ℕ, (k : ℝ≥0∞) * ξ p k = ENNReal.ofReal (p * μ) := by
    rw [thinned_mean hξ hp1, tsum_natCast_mul_eq_ofReal (summable_natCast_mul_toReal h2),
      ← ENNReal.ofReal_mul hp1.1]
  have := galtonWatsonMeasure_survival_pos_of_one_lt_mean (ξ p)
    (by rw [hmean]; exact (ENNReal.one_lt_ofReal).2 hpμ)
  exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)

/-- **The fixed-point equation near criticality**: for `p > 1/μ`, with `ρ` the survival
probability and `u = p ρ`, one has `p u D(u) = μ p - 1`. -/
theorem thinned_survival_fixedPoint
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    {p : ℝ} (hp : p ∈ Ioc (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal) 1) :
    let ρ := (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0}
    p * (p * ρ * ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - p * ρ) ^ i) =
      (∑' n : ℕ, (n : ℝ) * (η n).toReal) * p - 1 := by
  intro ρ
  have hp0 : 0 < p := lt_trans (one_div_pos.2 (by linarith)) hp.1
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, hp.2⟩
  have hρ0 : 0 < ρ := thinned_survival_pos hξ hμ h2 hp
  obtain ⟨⟨hr0, hr1⟩, hfix⟩ := (isLeast_galtonWatsonMeasure_extinction (ξ p)).1
  set r := (galtonWatsonMeasure (ξ p) {ω | ∃ n, generationSize n ω = 0}).toReal with hrdef
  have hρr : ρ = 1 - r := measureReal_survival_eq (ξ p)
  have hgen := toReal_genFun_ennreal (ξ p) (s := ENNReal.ofReal r) (ENNReal.ofReal_le_one.2 hr1)
  rw [ENNReal.toReal_ofReal hr0, hfix, thinned_genFun hξ hp1 hr0,
    ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.ofReal_ne_top] at hgen
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (pow_nonneg (by nlinarith [hp1.2] : (0 : ℝ) ≤ 1 - p + p * r) _)] at hgen
  have hu : 1 - p + p * r = 1 - p * ρ := by rw [hρr]; ring
  have hu0 : 0 ≤ p * ρ := by positivity
  have hu1 : p * ρ ≤ 1 := by
    rw [hρr]; nlinarith [hp1.2]
  rw [hu, tsum_mul_one_sub_pow_eq h2 hu0 hu1] at hgen
  set D := ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - p * ρ) ^ i
  have hr : r = 1 - ρ := by rw [hρr]; ring
  rw [hr] at hgen
  have : ρ * ((∑' n : ℕ, (n : ℝ) * (η n).toReal) * p - 1 - p * (p * ρ * D)) = 0 := by
    linear_combination -hgen
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hρ0.ne'
  · linarith

omit ξ in
/-- The remainder series `D` is continuous on `[0, 1]`. -/
theorem continuousOn_tsum_mul_sum_sum (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) :
    ContinuousOn (fun u : ℝ => ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i)
      (Icc 0 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal)
    (fun n => by fun_prop) h2 fun n u hu => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (sum_sum_one_sub_pow_nonneg hu.2 n)), mul_comm]
  exact mul_le_mul_of_nonneg_right ((sum_sum_one_sub_pow_le hu.1 hu.2 n).trans
    (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) ENNReal.toReal_nonneg

omit ξ in
/-- At `u = 0` the remainder series is half the second factorial moment. -/
theorem tsum_mul_sum_sum_one_sub_zero_pow :
    ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - (0 : ℝ)) ^ i =
      (∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal) / 2 := by
  rw [← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [sum_sum_one_sub_zero_pow]; ring

omit ξ in
/-- **The second factorial moment is positive in the supercritical case**:
`ν ≥ 2 (μ - 1) > 0`. -/
theorem factorialMoment_pos (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) :
    0 < ∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal := by
  have := sub_one_le_tsum_mul_sum_sum h2 le_rfl zero_le_one
  rw [tsum_mul_sum_sum_one_sub_zero_pow] at this
  linarith

/-- **Near-critical survival of the thinned process**: with `ν = ∑ₙ n (n - 1) η(n)`,
`ρ(p) / (p - 1/μ) → 2 μ³ / ν` as `p ↓ 1/μ`. -/
theorem tendsto_thinned_survival_div
    (hξ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ k, (ξ p k).toReal =
      ∑' n, (η n).toReal * (n.choose k * p ^ k * (1 - p) ^ (n - k)))
    (hμ : 1 < ∑' n : ℕ, (n : ℝ) * (η n).toReal)
    (h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * (η n).toReal) :
    Tendsto (fun p => (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0} /
        (p - 1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal))
      (𝓝[>] (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal))
      (𝓝 (2 * (∑' n : ℕ, (n : ℝ) * (η n).toReal) ^ 3 /
        ∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal)) := by
  have hfix := fun p (hp : p ∈ Ioc (1 / ∑' n : ℕ, (n : ℝ) * (η n).toReal) 1) =>
    thinned_survival_fixedPoint hξ hμ h2 hp
  have hν0 := factorialMoment_pos hμ h2
  have hD0 := tsum_mul_sum_sum_one_sub_zero_pow (η := η)
  have hcont := continuousOn_tsum_mul_sum_sum h2
  set μ := ∑' n : ℕ, (n : ℝ) * (η n).toReal with hμdef
  set ν := ∑' n : ℕ, (n : ℝ) * (n - 1) * (η n).toReal with hνdef
  set D : ℝ → ℝ := fun u => ∑' n, (η n).toReal * ∑ j ∈ range n, ∑ i ∈ range j, (1 - u) ^ i
    with hDdef
  set ρ : ℝ → ℝ := fun p => (galtonWatsonMeasure (ξ p)).real {ω | ∀ n, generationSize n ω ≠ 0}
    with hρdef
  have hμ0 : 0 < μ := by linarith
  have hpc0 : 0 < 1 / μ := one_div_pos.2 hμ0
  have hpc : 1 / μ < 1 := (div_lt_one hμ0).2 hμ
  have hev : ∀ᶠ p in 𝓝[>] (1 / μ), p ∈ Ioc (1 / μ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT hpc] with p hp using ⟨hp.1, hp.2.le⟩
  have hu01 : ∀ p ∈ Ioc (1 / μ) 1, p * ρ p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨mul_nonneg (hpc0.trans hp.1).le measureReal_nonneg,
      (mul_le_mul hp.2 measureReal_le_one measureReal_nonneg zero_le_one).trans_eq (one_mul 1)⟩
  have hDlow : ∀ p ∈ Ioc (1 / μ) 1, μ - 1 ≤ D (p * ρ p) := fun p hp =>
    sub_one_le_tsum_mul_sum_sum h2 (hu01 p hp).1 (hu01 p hp).2
  have hupper : ∀ p ∈ Ioc (1 / μ) 1, p * ρ p ≤ (μ * p - 1) / (p * (μ - 1)) := fun p hp => by
    have hp0 : 0 < p := hpc0.trans hp.1
    rw [le_div_iff₀ (mul_pos hp0 (by linarith))]
    calc p * ρ p * (p * (μ - 1)) = p * (p * ρ p * (μ - 1)) := by ring
      _ ≤ p * (p * ρ p * D (p * ρ p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDlow p hp) (hu01 p hp).1)
            hp0.le
      _ = μ * p - 1 := hfix p hp
  have hbound : Tendsto (fun p => (μ * p - 1) / (p * (μ - 1))) (𝓝[>] (1 / μ)) (𝓝 0) := by
    have hc : ContinuousAt (fun p => (μ * p - 1) / (p * (μ - 1))) (1 / μ) :=
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        (continuousAt_id.mul continuousAt_const) (mul_pos hpc0 (by linarith)).ne'
    have h0 : (μ * (1 / μ) - 1) / (1 / μ * (μ - 1)) = 0 := by
      rw [mul_one_div_cancel hμ0.ne', sub_self, zero_div]
    exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun p => p * ρ p) (𝓝[>] (1 / μ)) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards [hev] with p hp using (hu01 p hp).1
      · filter_upwards [hev] with p hp using hupper p hp
    · filter_upwards [hev] with p hp using hu01 p hp
  have hDt : Tendsto (fun p => D (p * ρ p)) (𝓝[>] (1 / μ)) (𝓝 (ν / 2)) := by
    have := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hu
    simp only [hDdef] at this ⊢
    rwa [hD0] at this
  have hlim : Tendsto (fun p => μ / (p ^ 2 * D (p * ρ p))) (𝓝[>] (1 / μ))
      (𝓝 (μ / ((1 / μ) ^ 2 * (ν / 2)))) :=
    tendsto_const_nhds.div (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul hDt)
      (by positivity)
  have hval : μ / ((1 / μ) ^ 2 * (ν / 2)) = 2 * μ ^ 3 / ν := by
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with p hp
  have hp0 : 0 < p := hpc0.trans hp.1
  have hD : 0 < D (p * ρ p) := by linarith [hDlow p hp]
  rw [div_eq_div_iff (by positivity) (sub_pos.2 hp.1).ne', mul_sub, mul_one_div_cancel hμ0.ne']
  linear_combination -(hfix p hp)

end PercLib.Probability
