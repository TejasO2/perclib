/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-11-27. Reference: M. Dwass, *The total progeny in a branching
process and a related random walk*, J. Appl. Probab. 6 (1969) 682–686, applied to the
offspring law with mass one half at zero and at two; the asymptotics use Stirling's formula
through the central binomial coefficients. No upstream code is copied.
-/
module

public import PercLib.Probability.GaltonWatson.Dwass
public import PercLib.Models.BinaryTreeAsymptotics

/-!
# Galton–Watson process with zero or two offspring

For the offspring law `P(ξ = 0) = P(ξ = 2) = 1/2`, Dwass's formula gives the law of the total
progeny `T` in closed form: `T` is odd almost surely, `P(T = 2k + 1) = Cat(k) 2^{-(2k+1)}`, and
the tail is a central binomial coefficient, `P(T ≥ n) = C(2K, K) 4^{-K}` with `K = ⌊n / 2⌋`.
Stirling's formula then gives the local equivalent along odd sizes and the tail equivalent
along all sizes.

## Main results

* `PercLib.Probability.natCast_add_one_le_totalProgeny_of_lt`: the total progeny is
  integer-valued, in the sense that `n < T` forces `n + 1 ≤ T`.
* `PercLib.Probability.coeff_one_add_X_sq_pow`: coefficients of `(1 + X²)ⁿ`.
* `PercLib.Probability.galtonWatsonMeasure_real_totalProgeny_eq_two_mul_add_one_of_zero_two`
  and `PercLib.Probability.galtonWatsonMeasure_totalProgeny_eq_two_mul_add_two_of_zero_two`:
  the exact law.
* `PercLib.Probability.galtonWatsonMeasure_real_natCast_le_totalProgeny_of_zero_two`: the exact
  tail.
* `PercLib.Probability.galtonWatsonMeasure_real_totalProgeny_odd_isEquivalent_of_zero_two`:
  `P(T = n) ~ √(2/π) n^{-3/2}` along odd `n`.
* `PercLib.Probability.galtonWatsonMeasure_real_natCast_le_totalProgeny_isEquivalent_of_zero_two`:
  `P(T ≥ n) ~ √(2/π) n^{-1/2}` along all `n`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Asymptotics PowerSeries Real
open scoped ENNReal

namespace PercLib.Probability

/-! ### Integrality of the total progeny -/

/-- The total progeny is a natural number or `∞`: if it exceeds `n` it is at least `n + 1`. -/
theorem natCast_add_one_le_totalProgeny_of_lt {n : ℕ} {ω : ℕ → ℕ → ℕ}
    (h : (n : ℝ≥0∞) < totalProgeny ω) : ((n + 1 : ℕ) : ℝ≥0∞) ≤ totalProgeny ω := by
  rw [totalProgeny, ENNReal.tsum_eq_iSup_nat] at h ⊢
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 h
  rw [← Nat.cast_sum] at hN
  refine le_iSup_of_le N ?_
  rw [← Nat.cast_sum]
  have : n < ∑ i ∈ Finset.range N, generationSize i ω := by exact_mod_cast hN
  exact_mod_cast Nat.succ_le_of_lt this

/-- `{n ≤ T}` splits as `{T = n} ∪ {n + 1 ≤ T}`. -/
theorem setOf_natCast_le_totalProgeny_eq_union (n : ℕ) :
    {ω | (n : ℝ≥0∞) ≤ totalProgeny ω} =
      {ω | totalProgeny ω = n} ∪ {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ totalProgeny ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro h
    rcases h.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (natCast_add_one_le_totalProgeny_of_lt h)
  · rintro (h | h)
    · exact h.ge
    · exact le_trans (by exact_mod_cast Nat.le_succ n) h

/-- For every law, `P(n ≤ T) = P(T = n) + P(n + 1 ≤ T)`. -/
theorem galtonWatsonMeasure_real_natCast_le_totalProgeny_eq_add (p : PMF ℕ) (n : ℕ) :
    (galtonWatsonMeasure p).real {ω | (n : ℝ≥0∞) ≤ totalProgeny ω} =
      (galtonWatsonMeasure p).real {ω | totalProgeny ω = n} +
        (galtonWatsonMeasure p).real {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ totalProgeny ω} := by
  rw [setOf_natCast_le_totalProgeny_eq_union]
  refine measureReal_union ?_ (measurableSet_le measurable_const measurable_totalProgeny)
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  simp only [Set.mem_ofPred_eq] at h1 h2
  rw [h1] at h2
  exact absurd (Nat.cast_le.1 h2) (by omega)

/-! ### Coefficients -/

/-- The coefficient of `X^m` in `(1 + X²)ⁿ` is `C(n, m/2)` for even `m` and `0` for odd `m`. -/
theorem coeff_one_add_X_sq_pow {R : Type*} [CommSemiring R] (n m : ℕ) :
    coeff m ((1 + X ^ 2 : R⟦X⟧) ^ n) = if 2 ∣ m then (n.choose (m / 2) : R) else 0 := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      coeff m ((X ^ 2 : R⟦X⟧) ^ j * 1 ^ (n - j) * (n.choose j : R⟦X⟧)) =
        if m = 2 * j then (n.choose j : R) else 0 := by
    intro j _
    rw [one_pow, mul_one, ← pow_mul, ← map_natCast (C (R := R)), coeff_mul_C, coeff_X_pow]
    split_ifs <;> simp only [one_mul, zero_mul]
  rw [add_comm, add_pow, map_sum, Finset.sum_congr rfl hterm, Finset.sum_eq_single (m / 2)]
  · split_ifs <;> first | rfl | (exfalso; omega)
  · intro j _ hj
    have : ¬ m = 2 * j := by omega
    simp only [this, ↓reduceIte]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : n < m / 2)]

/-! ### The offspring law with mass one half at zero and at two -/

variable {p : PMF ℕ}

/-- A law with mass `1/2` at `0` and at `2` has no other atoms. -/
theorem PMF.apply_eq_zero_of_apply_zero_two (h0 : p 0 = 2⁻¹) (h2 : p 2 = 2⁻¹) {j : ℕ}
    (hj0 : j ≠ 0) (hj2 : j ≠ 2) : p j = 0 := by
  have hle : ∑ i ∈ ({0, 2, j} : Finset ℕ), p i ≤ ∑' i, p i := sum_le_tsum _
  rw [PMF.tsum_coe, Finset.sum_insert (by simp [hj0.symm]),
    Finset.sum_insert (by simp [hj2.symm]), Finset.sum_singleton, h0, h2, ← add_assoc,
    ENNReal.inv_two_add_inv_two] at hle
  exact nonpos_iff_eq_zero.1
    (ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (by rwa [add_zero]))

/-- The offspring generating function of the zero-or-two law is `(1 + X²)/2`. -/
theorem mk_apply_eq_of_zero_two (h0 : p 0 = 2⁻¹) (h2 : p 2 = 2⁻¹) :
    PowerSeries.mk (fun j => p j) = C (2⁻¹ : ℝ≥0∞) * (1 + X ^ 2) := by
  ext j
  rw [coeff_mk, coeff_C_mul, map_add, coeff_one, coeff_X_pow]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [h0]
  rcases eq_or_ne j 2 with rfl | hj2
  · simp [h2]
  simp [hj0, hj2, PMF.apply_eq_zero_of_apply_zero_two h0 h2 hj0 hj2]

/-- Dwass's formula for the zero-or-two law:
`n P(T = n) = 2^{-n} C(n, (n-1)/2)` if `n - 1` is even, and `0` otherwise. -/
theorem natCast_mul_galtonWatsonMeasure_totalProgeny_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * galtonWatsonMeasure p {ω | totalProgeny ω = n} =
      2⁻¹ ^ n * if 2 ∣ (n - 1) then (n.choose ((n - 1) / 2) : ℝ≥0∞) else 0 := by
  have h := natCast_mul_galtonWatsonMeasure_totalProgenyFrom p n 1 le_rfl hn
  simp only [totalProgenyFrom_one, Nat.cast_one, one_mul] at h
  rw [h, mk_apply_eq_of_zero_two h0 h2, mul_pow, ← map_pow, coeff_C_mul,
    coeff_one_add_X_sq_pow]

/-- For the zero-or-two law, `P(T = 2k + 2) = 0`. -/
theorem galtonWatsonMeasure_totalProgeny_eq_two_mul_add_two_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) (k : ℕ) :
    galtonWatsonMeasure p {ω | totalProgeny ω = (2 * k + 2 : ℕ)} = 0 := by
  have h := natCast_mul_galtonWatsonMeasure_totalProgeny_of_zero_two h0 h2
    (n := 2 * k + 2) (by omega)
  have hodd : ¬ 2 ∣ (2 * k + 2 - 1) := by omega
  simp only [hodd, ↓reduceIte, mul_zero, mul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- For the zero-or-two law, `P(T = 2k) = 0` for every `k`. -/
theorem galtonWatsonMeasure_totalProgeny_eq_two_mul_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) (k : ℕ) :
    galtonWatsonMeasure p {ω | totalProgeny ω = (2 * k : ℕ)} = 0 := by
  rcases k with _ | k
  · convert measure_empty (μ := galtonWatsonMeasure p) using 2
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := one_le_totalProgeny ω
    rw [h] at this
    simp at this
  · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    exact galtonWatsonMeasure_totalProgeny_eq_two_mul_add_two_of_zero_two h0 h2 k

/-- For the zero-or-two law, `P(T = 2k + 1) = (k + 1)⁻¹ C(2k, k) 2^{-(2k+1)}`. -/
theorem galtonWatsonMeasure_real_totalProgeny_eq_two_mul_add_one_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) (k : ℕ) :
    (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)} =
      ((k : ℝ) + 1)⁻¹ * ((2 * k).choose k : ℝ) * 2⁻¹ ^ (2 * k + 1) := by
  have h := natCast_mul_galtonWatsonMeasure_totalProgeny_of_zero_two h0 h2
    (n := 2 * k + 1) (by omega)
  have hev : 2 ∣ (2 * k + 1 - 1) := by omega
  simp only [hev, ↓reduceIte, show (2 * k + 1 - 1) / 2 = k by omega] at h
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, ← measureReal_def] at hr
  have hc : ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose k : ℝ) =
      ((2 * k + 1).choose k : ℝ) * ((k : ℝ) + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * k) k
    rw [Nat.choose_symm_half] at this
    exact_mod_cast this
  have h21 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hC : ((2 * k + 1).choose k : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose k : ℝ) *
      ((k : ℝ) + 1)⁻¹ := by
    rw [hc]; field_simp
  calc (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)}
      = (((2 * k + 1 : ℕ) : ℝ) * (galtonWatsonMeasure p).real
          {ω | totalProgeny ω = (2 * k + 1 : ℕ)}) / ((2 * k + 1 : ℕ) : ℝ) := by field_simp
    _ = _ := by rw [hr, hC]; field_simp

/-- The same probability in Catalan form: `P(T = 2k + 1) = Cat(k)/4^k / 2`. -/
theorem galtonWatsonMeasure_real_totalProgeny_eq_catalan_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) (k : ℕ) :
    (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)} =
      (catalan k : ℝ) / 4 ^ k / 2 := by
  rw [galtonWatsonMeasure_real_totalProgeny_eq_two_mul_add_one_of_zero_two h0 h2]
  have h := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℝ) + 1) * catalan k = ((2 * k).choose k : ℝ) := by exact_mod_cast h
  rw [← h', pow_succ, pow_mul]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- The exact tail of the zero-or-two law: `P(n ≤ T) = C(2K, K)/4^K` with `K = ⌊n/2⌋`. -/
theorem galtonWatsonMeasure_real_natCast_le_totalProgeny_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) (n : ℕ) :
    (galtonWatsonMeasure p).real {ω | (n : ℝ≥0∞) ≤ totalProgeny ω} =
      ((n / 2).centralBinom : ℝ) / 4 ^ (n / 2) := by
  set f : ℕ → ℝ := fun n => (galtonWatsonMeasure p).real {ω | (n : ℝ≥0∞) ≤ totalProgeny ω}
    with hf
  have step := galtonWatsonMeasure_real_natCast_le_totalProgeny_eq_add p
  have key : ∀ k : ℕ, f (2 * k) = (k.centralBinom : ℝ) / 4 ^ k ∧
      f (2 * k + 1) = (k.centralBinom : ℝ) / 4 ^ k := by
    have hodd : ∀ k, f (2 * k) = f (2 * k + 1) := fun k => by
      simp only [hf]
      rw [step, measureReal_def, galtonWatsonMeasure_totalProgeny_eq_two_mul_of_zero_two h0 h2,
        ENNReal.toReal_zero, zero_add]
    intro k
    induction k with
    | zero =>
      have h1 : f 0 = 1 := by simp [hf]
      refine ⟨by simpa using h1, ?_⟩
      rw [← hodd 0]
      simpa using h1
    | succ k ih =>
      have heven : f (2 * (k + 1)) = ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) := by
        have hs := step (2 * k + 1)
        rw [galtonWatsonMeasure_real_totalProgeny_eq_catalan_of_zero_two h0 h2,
          show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at hs
        have hcat := PercLib.Models.catalan_div_four_pow_eq_sub k
        change f (2 * k + 1) = _ + f (2 * (k + 1)) at hs
        linarith [ih.2]
      exact ⟨heven, (hodd _).symm.trans heven⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k / 2 = k by omega]
    exact (key k).1
  · rw [show (2 * k + 1) / 2 = k by omega]
    exact (key k).2

/-! ### Asymptotics -/

/-- `x^{-3/2} = 1/(x √x)` for `x > 0`. -/
private theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = 1 / (x * √x) := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]
  norm_num

/-- Along odd sizes, `P(T = 2k + 1) ~ √(2/π) (2k + 1)^{-3/2}` for the zero-or-two law. -/
theorem galtonWatsonMeasure_real_totalProgeny_odd_isEquivalent_of_zero_two (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) :
    (fun k : ℕ => (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)})
      ~[atTop] fun k : ℕ => √(2 / π) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  simp_rw [galtonWatsonMeasure_real_totalProgeny_eq_catalan_of_zero_two h0 h2]
  have h1 : (fun k : ℕ => (catalan k : ℝ) / 4 ^ k / 2) ~[atTop]
      fun k : ℕ => (k : ℝ) ^ (-(3 / 2 : ℝ)) / √π / 2 :=
    PercLib.Models.catalan_div_four_pow_isEquivalent.div IsEquivalent.refl
  refine h1.trans (isEquivalent_of_tendsto_one ?_)
  -- the ratio is `s √s` with `s = (2k + 1)/(2k) → 1`
  have hs : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) / (2 * k)) atTop (𝓝 1) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at this
    have h' : Tendsto (fun k : ℕ => 1 + 1 / 2 * (1 / (k : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add this
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    push_cast
    field_simp
  have hlim : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) / (2 * k) *
      √(((2 * k + 1 : ℕ) : ℝ) / (2 * k))) atTop (𝓝 1) := by
    simpa using hs.mul hs.sqrt
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  simp only [Pi.div_apply]
  rw [rpow_neg_three_halves hk0, rpow_neg_three_halves hn0,
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * k), Real.sqrt_div' _ Real.pi_pos.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2' : 0 < √(2 : ℝ) := by positivity
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsn : 0 < √((2 * k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hn0
  field_simp

/-- Over all sizes, `P(n ≤ T) ~ √(2/π) n^{-1/2}` for the zero-or-two law. -/
theorem galtonWatsonMeasure_real_natCast_le_totalProgeny_isEquivalent_of_zero_two
    (h0 : p 0 = 2⁻¹) (h2 : p 2 = 2⁻¹) :
    (fun n : ℕ => (galtonWatsonMeasure p).real {ω | (n : ℝ≥0∞) ≤ totalProgeny ω})
      ~[atTop] fun n : ℕ => √(2 / π) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  simp_rw [galtonWatsonMeasure_real_natCast_le_totalProgeny_of_zero_two h0 h2]
  refine isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  have hg := PercLib.Models.centralBinom_div_four_pow_mul_sqrt_tendsto.comp hdiv
  -- `r n = 2 ⌊n/2⌋ / n → 1`
  have hr : Tendsto (fun n : ℕ => (2 * ((n / 2 : ℕ) : ℝ)) / n) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      rw [one_sub_div hn0.ne', div_le_div_iff_of_pos_right hn0]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      rw [div_le_one hn0]
      exact hle
  have hlim := (hg.const_mul √π).div hr.sqrt (by simp)
  rw [show √π * (1 / √π) / √1 = 1 by
    have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp; simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hn0.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ Real.pi_pos.le]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2' : 0 < √(2 : ℝ) := by positivity
  have hsK : 0 < √((n / 2 : ℕ) : ℝ) := Real.sqrt_pos.2 hK
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  field_simp

end PercLib.Probability
