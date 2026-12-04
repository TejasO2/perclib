/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Box sums of lattice power laws

Finite exceptions to a pointwise estimate contribute a bounded amount to any
box sum. Box cardinalities and Euclidean norm bounds give the estimates for
the reference power law.
-/

@[expose] public section

open Asymptotics Filter Finset WithLp
open scoped BigOperators

namespace PercLib.Analysis

private theorem exists_sum_le_of_isBigO_cofinite {ι : Type*}
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a =O[cofinite] b) :
    ∃ C > 0, ∃ D : ℝ, ∀ s : Finset ι, (∑ x ∈ s, a x) ≤ C * (∑ x ∈ s, b x) + D := by
  classical
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  have hev : ∀ᶠ x in cofinite, a x ≤ C * b x := hbound.bound.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x), abs_of_nonneg (hb x)] using hx
  let bad := (eventually_cofinite.mp hev).toFinset
  refine ⟨C, hC, ∑ x ∈ bad, a x, fun s => ?_⟩
  have hpoint (x : ι) : a x ≤ C * b x + if x ∈ bad then a x else 0 := by
    by_cases hx : x ∈ bad
    · simpa only [hx, ite_true, le_add_iff_nonneg_left] using mul_nonneg hC.le (hb x)
    · have hh : a x ≤ C * b x := by
        simpa [bad, Set.Finite.mem_toFinset] using hx
      simpa only [hx, ite_false, add_zero] using hh
  calc
    _ ≤ ∑ x ∈ s, (C * b x + if x ∈ bad then a x else 0) :=
      sum_le_sum fun x _ => hpoint x
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      gcongr
      exact sum_le_sum_of_subset_of_nonneg
        (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => ha x)

/-- A cofinite upper bound transfers to sums when the reference sums diverge. -/
theorem isBigO_sum_of_cofinite {ι R : Type*} (l : Filter R) (s : R → Finset ι)
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a =O[cofinite] b)
    (hdiv : Tendsto (fun r => ∑ x ∈ s r, b x) l atTop) :
    (fun r => ∑ x ∈ s r, a x) =O[l] (fun r => ∑ x ∈ s r, b x) := by
  obtain ⟨C, _, D, hsum⟩ := exists_sum_le_of_isBigO_cofinite ha hb h
  apply IsBigO.of_bound (C + 1)
  filter_upwards [tendsto_atTop.mp hdiv D] with r hr
  have hA : 0 ≤ ∑ x ∈ s r, a x := sum_nonneg fun x _ => ha x
  have hB : 0 ≤ ∑ x ∈ s r, b x := sum_nonneg fun x _ => hb x
  rw [Real.norm_eq_abs, abs_of_nonneg hA, Real.norm_eq_abs, abs_of_nonneg hB]
  calc
    _ ≤ _ := hsum (s r)
    _ ≤ _ := by rw [add_mul, one_mul]; linarith

/-- Divergence of the sums transfers through a cofinite lower bound. -/
theorem tendsto_sum_atTop_of_isBigO_cofinite {ι R : Type*} (l : Filter R)
    (s : R → Finset ι) {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a =O[cofinite] b) (hdiv : Tendsto (fun r => ∑ x ∈ s r, a x) l atTop) :
    Tendsto (fun r => ∑ x ∈ s r, b x) l atTop := by
  obtain ⟨C, hC, D, hsum⟩ := exists_sum_le_of_isBigO_cofinite ha hb h
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [tendsto_atTop.mp hdiv (C * M + D)] with r hr
  exact le_of_mul_le_mul_left (by linarith [hsum (s r)]) hC

/-- The coordinate description of the integer points of a real box. -/
theorem mem_lattice_box_iff {d : ℕ} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋) ↔ ∀ i, |(x i : ℝ)| ≤ R := by
  simp only [mem_Icc, Pi.le_def, ← forall_and]
  apply forall_congr'
  intro i
  rw [abs_le, neg_le, ← Int.cast_neg, ← Int.le_floor, ← Int.le_floor]
  exact ⟨fun h => ⟨neg_le.mp h.1, h.2⟩, fun h => ⟨neg_le.mpr h.1, h.2⟩⟩

/-- The box of integer radius `n` contains `(2n+1)^d` points. -/
theorem card_lattice_box (d n : ℕ) :
    (Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ))).card = (2 * n + 1) ^ d := by
  rw [Pi.card_Icc]
  have h : (Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [h]

/-- The number of points in the new shell when the integer radius grows by one. -/
theorem card_lattice_box_shell (d n : ℕ) :
    (Icc (fun _ : Fin d => -((n + 1 : ℕ) : ℤ)) (fun _ => ((n + 1 : ℕ) : ℤ)) \
      Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ))).card =
      (2 * (n + 1) + 1) ^ d - (2 * n + 1) ^ d := by
  have hs : Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)) ⊆
      Icc (fun _ : Fin d => -((n + 1 : ℕ) : ℤ)) (fun _ => ((n + 1 : ℕ) : ℤ)) := by
    apply Icc_subset_Icc
    · intro i
      simp
    · intro i
      simp
  rw [card_sdiff_of_subset hs, card_lattice_box, card_lattice_box]

/-- A coordinate of a real lattice vector is bounded by its Euclidean norm. -/
theorem abs_coord_le_lattice_norm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    |(x i : ℝ)| ≤ ‖toLp 2 (fun j => (x j : ℝ))‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toLp 2 (fun j => (x j : ℝ))) i

/-- If every coordinate is within `R`, the Euclidean norm is at most
`sqrt d * R`. -/
theorem lattice_norm_le_of_mem_box {d : ℕ} {x : Fin d → ℤ} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ∈ Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋)) :
    ‖toLp 2 (fun j => (x j : ℝ))‖ ≤ Real.sqrt d * R := by
  have h := mem_lattice_box_iff.mp hx
  have hsq : ‖toLp 2 (fun j => (x j : ℝ))‖ ^ 2 ≤ (Real.sqrt d * R) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ j : Fin d, R ^ 2 := by
        apply sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        gcongr
        exact h j
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith [norm_nonneg (toLp 2 (fun j => (x j : ℝ))), Real.sqrt_nonneg (d : ℝ)]

private theorem sum_succ_rpow_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (α - 1)) ≤
      max 1 α⁻¹ * (n : ℝ) ^ α := by
  by_cases h : 1 ≤ α
  · have hb : (∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (α - 1)) ≤
        ∑ _ ∈ range n, (n : ℝ) ^ (α - 1) := by
      apply sum_le_sum
      intro k hk
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)) (by linarith)
    refine hb.trans ?_
    by_cases hn : n = 0
    · simp [hn]
    rw [sum_const, card_range, nsmul_eq_mul]
    calc
      (n : ℝ) * (n : ℝ) ^ (α - 1) = (n : ℝ) ^ 1 * (n : ℝ) ^ (α - 1) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ α := by
        rw [← Real.rpow_add (by positivity), show (1 : ℝ) + (α - 1) = α by ring]
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 α⁻¹) (Real.rpow_nonneg (by positivity) _)

  · have hin : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) MeasureTheory.volume 0 n :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hanti : AntitoneOn (fun x : ℝ => x ^ (α - 1)) (Set.Ioc 0 (0 + (n : ℝ))) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)
    have hb := hanti.sum_le_integral_of_integrableOn
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp hin)
    simp only [zero_add] at hb
    have hi : (∫ x in (0 : ℝ)..n, x ^ (α - 1)) = (n : ℝ) ^ α / α := by
      rw [integral_rpow (Or.inl (by linarith)),
        show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]
    refine hb.trans ?_
    rw [hi, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 α⁻¹) (Real.rpow_nonneg (by positivity) _)

/-- The sum of the model power over the integer box has an upper bound of
order `n ^ α`. -/
theorem sum_lattice_rpow_box_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (hαd : α < d) (n : ℕ) :
    (∑ x ∈ Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)),
      ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) ≤
      (2 * d * 3 ^ (d - 1) * max 1 α⁻¹) * (n : ℝ) ^ α := by
  classical
  let B (k : ℕ) := Icc (fun _ : Fin d => -(k : ℤ)) (fun _ => (k : ℤ))
  let f (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  let C : ℝ := 2 * d * 3 ^ (d - 1)
  have hp : -(d : ℝ) + α < 0 := by linarith
  have hmono {k l : ℕ} (hkl : k ≤ l) : B k ⊆ B l :=
    Icc_subset_Icc (fun _ => by exact_mod_cast (neg_le_neg (Int.ofNat_le.mpr hkl)))
      (fun _ => by exact_mod_cast hkl)
  have hzero : B 0 = {0} := by ext x; simp [B, funext_iff]
  have hcard (k : ℕ) :
      ((B (k + 1) \ B k).card : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) ^ (d - 1) := by
    have hle : (2 * k + 1) ^ d ≤ (2 * (k + 1) + 1) ^ d := by gcongr; omega
    rw [show (B (k + 1) \ B k).card =
      (2 * (k + 1) + 1) ^ d - (2 * k + 1) ^ d from card_lattice_box_shell d k,
      Nat.cast_sub hle]
    push_cast
    have hdiff := abs_pow_sub_pow_le (α := ℝ)
      (a := 2 * ((k : ℝ) + 1) + 1) (b := 2 * (k : ℝ) + 1) (n := d)
    have hmax : max |2 * ((k : ℝ) + 1) + 1| |2 * (k : ℝ) + 1| =
        2 * ((k : ℝ) + 1) + 1 := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), max_eq_left (by linarith)]
    have h₂ : 2 * ((k : ℝ) + 1) + 1 - (2 * (k : ℝ) + 1) = 2 := by ring
    rw [hmax, h₂, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hdiff
    calc
      _ ≤ _ := (le_abs_self _).trans hdiff
      _ ≤ _ := by
        dsimp [C]
        rw [mul_assoc, ← mul_pow]
        gcongr
        linarith
  have hshell (k : ℕ) (x : Fin d → ℤ) (hx : x ∈ B (k + 1) \ B k) :
      f x ≤ ((k + 1 : ℕ) : ℝ) ^ (-(d : ℝ) + α) := by
    have hx₀ : x ∉ B k := (mem_sdiff.mp hx).2
    have hcoord : ∃ i, (k : ℤ) < |x i| := by
      by_contra! hn
      exact hx₀ (mem_Icc.mpr
        ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩)
    obtain ⟨i, hi⟩ := hcoord
    have hlow : ((k + 1 : ℕ) : ℝ) ≤ |(x i : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (k : ℤ) + 1 ≤ |x i| by omega)
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (hlow.trans (abs_coord_le_lattice_norm x i)) hp.le
  change (∑ x ∈ B n, f x) ≤ _
  calc
    _ = ∑ k ∈ range n, ∑ x ∈ B (k + 1) \ B k, f x := by
      simp [Finset.sum_eq_sum_range_sdiff _ @hmono, hzero, f, hp.ne]
    _ ≤ ∑ k ∈ range n, (C * ((k + 1 : ℕ) : ℝ) ^ (d - 1)) *
        ((k + 1 : ℕ) : ℝ) ^ (-(d : ℝ) + α) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ x ∈ B (k + 1) \ B k, ((k + 1 : ℕ) : ℝ) ^ (-(d : ℝ) + α) :=
          sum_le_sum (hshell k)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hcard k) (by positivity)
    _ = C * ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (α - 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), Nat.cast_sub hd]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_succ_rpow_le hα n) (by positivity)

/-- The positive-coordinate subbox gives a lower bound of order `n ^ α`. -/
theorem le_sum_lattice_rpow_box {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hαd : α < d)
    {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt d) ^ (-(d : ℝ) + α) * (n : ℝ) ^ α ≤
      ∑ x ∈ Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)),
        ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α) := by
  let B := Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ))
  let P := Icc (fun _ : Fin d => (1 : ℤ)) (fun _ => (n : ℤ))
  let f (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  have hP : P ⊆ B := Icc_subset_Icc (fun _ => by simp) le_rfl
  have hcard : P.card = n ^ d := by
    rw [show P = Icc (fun _ : Fin d => (1 : ℤ)) (fun _ => (n : ℤ)) from rfl, Pi.card_Icc]
    simp [Int.card_Icc]
  have hb (x : Fin d → ℤ) (hx : x ∈ P) : (Real.sqrt d * n) ^ (-(d : ℝ) + α) ≤ f x := by
    have hnrm : 0 < ‖toLp 2 (fun j => (x j : ℝ))‖ := by
      let i : Fin d := ⟨0, hd⟩
      have hi : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast (mem_Icc.mp hx).1 i
      have h := abs_coord_le_lattice_norm x i
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hx' : x ∈ Icc (fun _ : Fin d => -⌊(n : ℝ)⌋) (fun _ => ⌊(n : ℝ)⌋) := by
      simpa [B] using hP hx
    have hub := lattice_norm_le_of_mem_box (by positivity) hx'
    exact Real.rpow_le_rpow_of_nonpos hnrm hub (by linarith)
  change _ ≤ ∑ x ∈ B, f x
  calc
    _ = ∑ _ ∈ P, (Real.sqrt d * n) ^ (-(d : ℝ) + α) := by
      rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
        Real.mul_rpow (by positivity) (by positivity)]
      rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      congr 2
      ring
    _ ≤ ∑ x ∈ P, f x := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by dsimp [f]; positivity)

private theorem isTheta_latticePower_boxSum {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαd : α < d) :
    (fun R : ℝ => ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋),
      ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) =Θ[atTop]
      (fun R : ℝ => R ^ α) := by
  let F (R : ℝ) :=
    ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋),
      ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  let U : ℝ := 2 * d * 3 ^ (d - 1) * max 1 α⁻¹
  let L : ℝ := (Real.sqrt d) ^ (-(d : ℝ) + α) * (1 / 2) ^ α
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hF (R : ℝ) : 0 ≤ F R := sum_nonneg fun _ _ => by positivity
  have hbounds : ∀ᶠ R : ℝ in atTop, L * R ^ α ≤ F R ∧ F R ≤ U * R ^ α := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    let n := (⌊R⌋ : ℤ).toNat
    have hcast : (n : ℤ) = ⌊R⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    have hlo : R / 2 ≤ (n : ℝ) := by
      have hfloor := Int.lt_floor_add_one R
      have hn : (n : ℝ) = (⌊R⌋ : ℤ) := by exact_mod_cast hcast
      linarith
    have hup : (n : ℝ) ≤ R := by exact_mod_cast (hcast ▸ Int.floor_le R)
    have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    have hF' : F R = ∑ x ∈ Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)),
        ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α) := by simp only [F, hcast]
    constructor
    · rw [hF']
      refine le_trans ?_ (le_sum_lattice_rpow_box hd hαd hn)
      dsimp [L]
      rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hα.le) (by positivity)
    · rw [hF']
      exact (sum_lattice_rpow_box_le hd hα hαd n).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hup hα.le) hU)
  refine ⟨IsBigO.of_bound U ?_, IsBigO.of_bound L⁻¹ ?_⟩
  · filter_upwards [hbounds, eventually_ge_atTop (0 : ℝ)] with R h hR
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF R),
      abs_of_nonneg (Real.rpow_nonneg hR _)] using h.2
  · filter_upwards [hbounds, eventually_ge_atTop (0 : ℝ)] with R h hR
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR _), Real.norm_eq_abs,
      abs_of_nonneg (hF R), le_inv_mul_iff₀ hL]
    exact h.1

/-- A pointwise two-sided lattice power law gives the two-sided box-mass power law. -/
theorem isTheta_boxSum_of_isTheta {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαd : α < d) (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a)
    (h : a =Θ[cofinite] fun x => ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) :
    (fun R : ℝ => ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x) =Θ[atTop]
      (fun R : ℝ => R ^ α) := by
  let s (R : ℝ) := Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)
  let b (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  have hb : 0 ≤ b := fun _ => by dsimp [b]; positivity
  have hmodel := isTheta_latticePower_boxSum hd hα hαd
  have hpower : Tendsto (fun R : ℝ => R ^ α) atTop atTop := Real.tendsto_rpow_atTop hα
  have hbdiv : Tendsto (fun R => ∑ x ∈ s R, b x) atTop atTop := by
    obtain ⟨C, hC, hbound⟩ := hmodel.2.exists_pos
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hpower.eventually_ge_atTop (C * M), hbound.bound,
      eventually_ge_atTop (0 : ℝ)] with R hR hc hp
    have hnonneg : 0 ≤ ∑ x ∈ s R, b x := sum_nonneg fun x _ => hb x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp _), Real.norm_eq_abs,
      abs_of_nonneg hnonneg] at hc
    exact le_of_mul_le_mul_left (hR.trans hc) hC
  have hadiv := tendsto_sum_atTop_of_isBigO_cofinite atTop s hb ha h.2 hbdiv
  exact (show (fun R => ∑ x ∈ s R, a x) =Θ[atTop] (fun R => ∑ x ∈ s R, b x) from
    ⟨isBigO_sum_of_cofinite atTop s ha hb h.1 hbdiv,
      isBigO_sum_of_cofinite atTop s hb ha h.2 hadiv⟩).trans hmodel

end PercLib.Analysis
