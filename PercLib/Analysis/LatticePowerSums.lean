/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Box sums of lattice power laws

Finite exceptions to a pointwise estimate contribute a bounded amount to any
box sum. Box cardinalities and Euclidean norm bounds give the estimates for
the reference power law.
-/

@[expose] public section

open Asymptotics Filter Finset WithLp
open scoped BigOperators Topology ENNReal

namespace PercLib.Analysis

private theorem exists_sum_le_add_of_cofinite {ι : Type*}
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {C : ℝ} (hC : 0 ≤ C)
    (hev : ∀ᶠ x in cofinite, a x ≤ C * b x) :
    ∃ D : ℝ, ∀ s : Finset ι, (∑ x ∈ s, a x) ≤ C * (∑ x ∈ s, b x) + D := by
  classical
  let bad := (eventually_cofinite.mp hev).toFinset
  refine ⟨∑ x ∈ bad, a x, fun s => ?_⟩
  have hpoint (x : ι) : a x ≤ C * b x + if x ∈ bad then a x else 0 := by
    by_cases hx : x ∈ bad
    · simpa only [hx, ite_true, le_add_iff_nonneg_left] using mul_nonneg hC (hb x)
    · have hh : a x ≤ C * b x := by
        simpa [bad, Set.Finite.mem_toFinset] using hx
      simpa only [hx, ite_false, add_zero] using hh
  calc
    _ ≤ ∑ x ∈ s, (C * b x + if x ∈ bad then a x else 0) :=
      sum_le_sum fun x _ => hpoint x
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      exact add_le_add_right (sum_le_sum_of_subset_of_nonneg
        (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => ha x)) _

private theorem exists_sum_le_of_isBigO_cofinite {ι : Type*}
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a =O[cofinite] b) :
    ∃ C > 0, ∃ D : ℝ, ∀ s : Finset ι, (∑ x ∈ s, a x) ≤ C * (∑ x ∈ s, b x) + D := by
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  refine ⟨C, hC, exists_sum_le_add_of_cofinite ha hb hC.le ?_⟩
  exact hbound.bound.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x), abs_of_nonneg (hb x)] using hx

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
  rw [abs_le]
  constructor
  · intro h
    have hl : -(⌊R⌋ : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h.1
    exact ⟨(neg_le_neg (Int.floor_le R)).trans hl,
      (Int.le_floor.mp h.2)⟩
  · intro h
    have hl : -(x i) ≤ ⌊R⌋ := Int.le_floor.mpr (by exact_mod_cast (neg_le.mp h.1))
    exact ⟨neg_le.mp hl, Int.le_floor.mpr h.2⟩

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
        exact (sq_le_sq₀ (abs_nonneg _) hR).2 (h j)
      _ = _ := by simp [nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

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
    · simp [hn, Real.zero_rpow hα.ne']
    rw [sum_const, card_range, nsmul_eq_mul]
    calc
      (n : ℝ) * (n : ℝ) ^ (α - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α - 1) := by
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
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
        (by simpa only [zero_add] using hin))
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
        rw [mul_assoc (2 * (d : ℝ)), ← mul_pow]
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
      have hcast : (fun j : Fin d => ((0 : Fin d → ℤ) j : ℝ)) = 0 := by
        ext j
        simp
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        rw [hcast, toLp_zero, norm_zero, Real.zero_rpow hp.ne]
      simp [Finset.sum_eq_sum_range_sdiff _ @hmono, hzero, hf0]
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
    _ ≤ C * (max 1 α⁻¹ * (n : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left (sum_succ_rpow_le hα n) (show 0 ≤ C by positivity)
    _ = _ := by
      simp only [C]
      ring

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
    have hup : (n : ℝ) ≤ R := by
      have hncast : (n : ℝ) = (⌊R⌋ : ℤ) := by exact_mod_cast hcast
      rw [hncast]
      exact Int.floor_le R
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
    exact (show ‖F R‖ ≤ U * ‖R ^ α‖ from by
      rw [Real.norm_of_nonneg (hF R), Real.norm_of_nonneg (Real.rpow_nonneg hR _)]
      exact h.2)
  · filter_upwards [hbounds, eventually_ge_atTop (0 : ℝ)] with R h hR
    change ‖R ^ α‖ ≤ L⁻¹ * ‖F R‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR _), Real.norm_eq_abs,
      abs_of_nonneg (hF R), le_inv_mul_iff₀ hL]
    exact h.1

private theorem tendsto_latticePower_boxSum_atTop {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαd : α < d) :
    Tendsto (fun R : ℝ => ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋),
      ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) atTop atTop := by
  let F (R : ℝ) := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋),
    ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  have hpower : Tendsto (fun R : ℝ => R ^ α) atTop atTop := tendsto_rpow_atTop hα
  obtain ⟨C, hC, hbound⟩ := (isTheta_latticePower_boxSum hd hα hαd).2.exists_pos
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hpower.eventually_ge_atTop (C * M), hbound.bound,
    eventually_ge_atTop (0 : ℝ)] with R hR hc hp
  have hnonneg : 0 ≤ F R := sum_nonneg fun _ _ => by positivity
  change ‖R ^ α‖ ≤ C * ‖F R‖ at hc
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp _), Real.norm_eq_abs,
    abs_of_nonneg hnonneg] at hc
  exact le_of_mul_le_mul_left (hR.trans hc) hC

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
  have hbdiv := tendsto_latticePower_boxSum_atTop hd hα hαd
  have hadiv := tendsto_sum_atTop_of_isBigO_cofinite atTop s hb ha h.2 hbdiv
  exact (show (fun R => ∑ x ∈ s R, a x) =Θ[atTop] (fun R => ∑ x ∈ s R, b x) from
    ⟨isBigO_sum_of_cofinite atTop s ha hb h.1 hbdiv,
      isBigO_sum_of_cofinite atTop s hb ha h.2 hadiv⟩).trans hmodel

private theorem tendsto_lattice_norm_cofinite (d : ℕ) :
    Tendsto (fun x : Fin d → ℤ => ‖toLp 2 (fun j => (x j : ℝ))‖) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro R
  rw [eventually_cofinite]
  refine (Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)).finite_toSet.subset ?_
  intro x hx
  apply mem_lattice_box_iff.mpr
  intro i
  exact (abs_coord_le_lattice_norm x i).trans (le_of_lt (lt_of_not_ge hx))

/-- A pointwise logarithmic lattice exponent gives the logarithmic box-mass exponent. -/
theorem tendsto_log_boxSum_div_log {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαd : α < d) (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a)
    (hpos : ∀ᶠ x in cofinite, 0 < a x)
    (h : Tendsto (fun x => Real.log (a x) / Real.log ‖toLp 2 (fun j => (x j : ℝ))‖)
      cofinite (𝓝 (-(d : ℝ) + α))) :
    Tendsto (fun R : ℝ =>
      Real.log (∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x) / Real.log R)
      atTop (𝓝 α) := by
  let s (R : ℝ) := Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)
  let F (R : ℝ) := ∑ x ∈ s R, a x
  let b (p : ℝ) (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + p)
  have hb (p : ℝ) : 0 ≤ b p := fun _ => by dsimp [b]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε / 3) (min (α / 2) ((d - α) / 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  have hδlo : δ ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδhi : δ ≤ (d - α) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbnds : ∀ᶠ x in cofinite, b (α - δ) x ≤ a x ∧ a x ≤ b (α + δ) x := by
    filter_upwards [hpos, (tendsto_lattice_norm_cofinite d).eventually_gt_atTop 1,
      Metric.tendsto_nhds.mp h δ hδ] with x hx hnx hlim
    let N := ‖toLp 2 (fun j => (x j : ℝ))‖
    have hN : 0 < N := zero_lt_one.trans hnx
    have hlogN : 0 < Real.log N := Real.log_pos hnx
    rw [Real.dist_eq, abs_lt] at hlim
    have hlo : -(d : ℝ) + α - δ < Real.log (a x) / Real.log N := by linarith [hlim.1]
    have hhi : Real.log (a x) / Real.log N < -(d : ℝ) + α + δ := by linarith [hlim.2]
    refine ⟨(Real.log_le_log_iff (Real.rpow_pos_of_pos hN _) hx).mp ?_,
      (Real.log_le_log_iff hx (Real.rpow_pos_of_pos hN _)).mp ?_⟩
    · rw [Real.log_rpow hN]
      linarith [(lt_div_iff₀ hlogN).mp hlo]
    · rw [Real.log_rpow hN]
      linarith [(div_lt_iff₀ hlogN).mp hhi]
  have hlow : b (α - δ) =O[cofinite] a := IsBigO.of_bound' <|
    hbnds.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x), abs_of_nonneg (hb _ x)] using hx.1
  have hupp : a =O[cofinite] b (α + δ) := IsBigO.of_bound' <|
    hbnds.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x), abs_of_nonneg (hb _ x)] using hx.2
  have hdiv := tendsto_sum_atTop_of_isBigO_cofinite atTop s (hb _) ha hlow
    (tendsto_latticePower_boxSum_atTop hd (by linarith : 0 < α - δ) (by linarith))
  have hlow' : (fun R : ℝ => R ^ (α - δ)) =O[atTop] F :=
    (isTheta_latticePower_boxSum hd (by linarith : 0 < α - δ) (by linarith)).2.trans
      (isBigO_sum_of_cofinite atTop s (hb _) ha hlow hdiv)
  have hupp' : F =O[atTop] (fun R : ℝ => R ^ (α + δ)) :=
    (isBigO_sum_of_cofinite atTop s ha (hb _) hupp
      (tendsto_latticePower_boxSum_atTop hd (by linarith : 0 < α + δ) (by linarith))).trans
      (isTheta_latticePower_boxSum hd (by linarith : 0 < α + δ) (by linarith)).1
  obtain ⟨C, hC, hupper⟩ := hupp'.exists_pos
  obtain ⟨D, hD, hlower⟩ := hlow'.exists_pos
  filter_upwards [hupper.bound, hlower.bound, eventually_gt_atTop (1 : ℝ),
    hdiv.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (Real.log C) (Real.log D) / δ)] with
    R hRU hRL hR hFR hlog
  have hp : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  change 0 < F R at hFR
  have hu : F R ≤ C * R ^ (α + δ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hFR.le,
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using hRU
  have hl : R ^ (α - δ) ≤ D * F R := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hFR.le,
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using hRL
  have hlogU := Real.log_le_log hFR hu
  have hlogL := Real.log_le_log (Real.rpow_pos_of_pos hp _) hl
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at hlogU
  rw [Real.log_mul hD.ne' hFR.ne', Real.log_rpow hp] at hlogL
  have hconst := (div_le_iff₀ hδ).mp hlog
  have hlogC := (le_max_left (Real.log C) (Real.log D)).trans hconst
  have hlogD := (le_max_right (Real.log C) (Real.log D)).trans hconst
  change dist (Real.log (F R) / Real.log R) α < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh : α - 2 * δ ≤ Real.log (F R) / Real.log R := by
      apply (le_div_iff₀ hlogR).mpr
      nlinarith
    linarith
  · have hh : Real.log (F R) / Real.log R ≤ α + 2 * δ := by
      apply (div_le_iff₀ hlogR).mpr
      nlinarith
    linarith

/-- Cofinite asymptotic equivalence transfers to finite sums of a divergent
nonnegative reference function. -/
theorem isEquivalent_sum_of_cofinite {ι R : Type*} (l : Filter R) (s : R → Finset ι)
    {a b : ι → ℝ} (hb : 0 ≤ b) (h : a ~[cofinite] b)
    (hdiv : Tendsto (fun r => ∑ x ∈ s r, b x) l atTop) :
    (fun r => ∑ x ∈ s r, a x) ~[l] (fun r => ∑ x ∈ s r, b x) := by
  change ((fun r => ∑ x ∈ s r, a x) - (fun r => ∑ x ∈ s r, b x)) =o[l]
    (fun r => ∑ x ∈ s r, b x)
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨D, hD⟩ := exists_sum_le_add_of_cofinite
    (a := fun x => ‖a x - b x‖) (fun _ => norm_nonneg _) hb (by positivity : 0 ≤ ε / 2)
    ((h.isLittleO.bound (show 0 < ε / 2 by positivity)).mono fun x hx => by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hb x)] using hx)
  filter_upwards [hdiv.eventually_ge_atTop (D / (ε / 2))] with r hr
  have hB : 0 ≤ ∑ x ∈ s r, b x := sum_nonneg fun x _ => hb x
  rw [Pi.sub_apply, ← sum_sub_distrib, Real.norm_of_nonneg hB]
  calc
    _ ≤ ∑ x ∈ s r, ‖a x - b x‖ := norm_sum_le _ _
    _ ≤ ε / 2 * (∑ x ∈ s r, b x) + D := hD (s r)
    _ ≤ _ := by
      have hD' := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hr
      linarith

open MeasureTheory Metric in
/-- The radial singularity of the reference power is locally integrable when
the box-mass exponent is positive. -/
private theorem integrableOn_euclidean_norm_rpow_ball {d : ℕ} (hd : 1 ≤ d)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ (-(d : ℝ) + α))
      (ball 0 r) volume := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [integrableOn_fun_norm_addHaar (f := fun t : ℝ => t ^ (-(d : ℝ) + α)) volume]
  apply (integrableOn_congr_fun (g := fun t : ℝ => t ^ (α - 1)) ?_
    measurableSet_Ioo).mpr ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith))
  intro t ht
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, Nat.cast_sub hd]
  push_cast
  rw [show (d : ℝ) - 1 + (-(d : ℝ) + α) = α - 1 by ring]

open MeasureTheory in
private theorem measurable_lattice_rounding {d : ℕ} (R : ℝ) :
    Measurable (fun (u : Fin d → ℝ) (j : Fin d) => ⌊R * u j + 1 / 2⌋) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Int.measurable_floor.comp ((measurable_const.mul (measurable_pi_apply j)).add_const _)

private theorem lattice_rounding_fiber {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) :
    {u : Fin d → ℝ | (fun j => ⌊R * u j + 1 / 2⌋) = x} =
      Set.univ.pi (fun j => Set.Ico (((x j : ℝ) - 1 / 2) / R) (((x j : ℝ) + 1 / 2) / R)) := by
  ext u
  simp only [Set.mem_ofPred_eq, funext_iff, Int.floor_eq_iff, Set.mem_univ_pi, Set.mem_Ico]
  apply forall_congr'
  intro j
  rw [div_le_iff₀ hR, lt_div_iff₀ hR]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

open MeasureTheory in
/-- Each cell of the centered lattice rounding map has volume `R⁻ᵈ`. -/
private theorem volume_lattice_rounding_fiber {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) :
    (volume {u : Fin d → ℝ | (fun j => ⌊R * u j + 1 / 2⌋) = x}).toReal = (R⁻¹) ^ d := by
  rw [lattice_rounding_fiber hR, Real.volume_pi_Ico_toReal (fun i =>
    div_le_div_of_nonneg_right (by linarith : (x i : ℝ) - 1 / 2 ≤ (x i : ℝ) + 1 / 2) hR.le)]
  calc
    _ = ∏ _ : Fin d, R⁻¹ := by
      apply prod_congr rfl
      intro i _
      rw [← sub_div, show (x i : ℝ) + 1 / 2 - ((x i : ℝ) - 1 / 2) = 1 by ring, one_div]
    _ = _ := by simp

private theorem rounded_coordinate_sub_le {R u : ℝ} (hR : 0 < R) :
    |(⌊R * u + 1 / 2⌋ : ℤ) / R - u| ≤ (2 * R)⁻¹ := by
  have hf₁ := Int.floor_le (R * u + 1 / 2)
  have hf₂ := Int.lt_floor_add_one (R * u + 1 / 2)
  rw [show (⌊R * u + 1 / 2⌋ : ℤ) / R - u =
      ((⌊R * u + 1 / 2⌋ : ℤ) - R * u) / R by field_simp,
    abs_div, abs_of_pos hR, show (2 * R)⁻¹ = (1 / 2) / R by field_simp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hR.le

private theorem norm_lattice_rounding_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (u : Fin d → ℝ) :
    ‖toLp 2 (fun j => (⌊R * u j + 1 / 2⌋ : ℤ) / R) - toLp 2 u‖ ≤
      Real.sqrt d * (2 * R)⁻¹ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin d, ((2 * R)⁻¹) ^ 2 := by
      apply sum_le_sum
      intro j _
      change ‖(⌊R * u j + 1 / 2⌋ : ℤ) / R - u j‖ ^ 2 ≤ ((2 * R)⁻¹) ^ 2
      rw [Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (rounded_coordinate_sub_le hR)
    _ = _ := by simp [nsmul_eq_mul]

private theorem tendsto_lattice_rounding {d : ℕ} (u : Fin d → ℝ) :
    Tendsto (fun R : ℝ => toLp 2 (fun j => (⌊R * u j + 1 / 2⌋ : ℤ) / R))
      atTop (𝓝 (toLp 2 u : EuclideanSpace ℝ (Fin d))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (Real.sqrt (d : ℝ) / (2 * ε)))] with R hR
  have hR₀ : 0 < R := (le_max_left _ _).trans_lt hR
  have hR₁ : Real.sqrt (d : ℝ) < R * (2 * ε) :=
    (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp ((le_max_right _ _).trans_lt hR)
  rw [dist_eq_norm]
  refine (norm_lattice_rounding_sub_le hR₀ u).trans_lt ?_
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

open MeasureTheory in
private theorem integral_lattice_rounding {d : ℕ} {R : ℝ} (hR : 0 < R)
    (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) :
    (∫ u : Fin d → ℝ, if (fun j => ⌊R * u j + 1 / 2⌋) ∈ s
      then g (fun j => ⌊R * u j + 1 / 2⌋) else 0) =
      (R⁻¹) ^ d * ∑ x ∈ s, g x := by
  classical
  let Q (u : Fin d → ℝ) (j : Fin d) := ⌊R * u j + 1 / 2⌋
  let A (x : Fin d → ℤ) : Set (Fin d → ℝ) := {u | Q u = x}
  have hA (x : Fin d → ℤ) : MeasurableSet (A x) :=
    (measurableSet_singleton x).preimage (measurable_lattice_rounding R)
  have hfin (x : Fin d → ℤ) : volume (A x) ≠ ∞ := by
    change volume {u : Fin d → ℝ | (fun j => ⌊R * u j + 1 / 2⌋) = x} ≠ ∞
    rw [lattice_rounding_fiber hR, Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hg (x : Fin d → ℤ) : Integrable ((A x).indicator (fun _ => g x)) :=
    (integrable_indicator_iff (hA x)).mpr (integrableOn_const (hfin x))
  have hfun (u : Fin d → ℝ) :
      (if Q u ∈ s then g (Q u) else 0) = ∑ x ∈ s, (A x).indicator (fun _ => g x) u := by
    by_cases h : Q u ∈ s
    · rw [ite_eq_left h, sum_eq_single (Q u)]
      · simp [A]
      · intro x _ hx
        simp [A, Ne.symm hx]
      · exact fun hn => (hn h).elim
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro x hx
      have hne : Q u ≠ x := fun e => h (e.symm ▸ hx)
      simp [A, hne]
  change (∫ u : Fin d → ℝ, if Q u ∈ s then g (Q u) else 0) = _
  simp_rw [hfun]
  rw [integral_finsetSum s (fun x _ => hg x), mul_sum]
  apply sum_congr rfl
  intro x _
  rw [integral_indicator_const _ (hA x), smul_eq_mul, measureReal_def]
  exact congrArg (fun r : ℝ => r * g x) (volume_lattice_rounding_fiber hR x)

private theorem tendsto_lattice_rounding_power {d : ℕ} (p : ℝ) (u : Fin d → ℝ)
    (hu : u ≠ 0) (hbd : ∀ j, |u j| ≠ 1) :
    Tendsto (fun R : ℝ =>
      if (fun j => ⌊R * u j + 1 / 2⌋) ∈ Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋) then
        ‖toLp 2 (fun j => (⌊R * u j + 1 / 2⌋ : ℤ) / R)‖ ^ p else 0)
      atTop (𝓝 ((Set.Icc (-1 : Fin d → ℝ) 1).indicator
        (fun v => ‖toLp 2 v‖ ^ p) u)) := by
  classical
  let V (R : ℝ) : EuclideanSpace ℝ (Fin d) :=
    toLp 2 (fun j => (⌊R * u j + 1 / 2⌋ : ℤ) / R)
  let Q (R : ℝ) (j : Fin d) := ⌊R * u j + 1 / 2⌋
  let B (R : ℝ) := Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)
  have hV : Tendsto V atTop (𝓝 (toLp 2 u)) := tendsto_lattice_rounding u
  have hcoord (j : Fin d) : Tendsto (fun R => |V R j|) atTop (𝓝 |u j|) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).continuousAt.tendsto.comp
      hV
  have hmem (R : ℝ) (hR : 0 < R) : Q R ∈ B R ↔ ∀ j, |V R j| ≤ 1 := by
    rw [mem_lattice_box_iff]
    apply forall_congr'
    intro j
    change |(Q R j : ℝ)| ≤ R ↔ |(Q R j : ℝ) / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
  have hu' : ‖toLp 2 u‖ ≠ 0 := fun he => hu ((toLp_eq_zero 2).mp (norm_eq_zero.mp he))
  by_cases hin : u ∈ Set.Icc (-1 : Fin d → ℝ) 1
  · rw [Set.indicator_of_mem hin]
    have hlt (j : Fin d) : |u j| < 1 :=
      lt_of_le_of_ne (abs_le.mpr ⟨hin.1 j, hin.2 j⟩) (hbd j)
    have hm : ∀ᶠ R in atTop, Q R ∈ B R := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_all.mpr (fun j => (hcoord j).eventually (eventually_lt_nhds (hlt j)))]
        with R hR hh
      exact (hmem R hR).mpr fun j => (hh j).le
    have hpow : Tendsto (fun R => ‖V R‖ ^ p) atTop (𝓝 (‖toLp 2 u‖ ^ p)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hu')).tendsto.comp hV.norm
    refine hpow.congr' ?_
    exact hm.mono fun R hR => by
      change ‖V R‖ ^ p = if Q R ∈ B R then ‖V R‖ ^ p else 0
      rw [ite_eq_left hR]
  · rw [Set.indicator_of_notMem hin]
    have hj : ∃ j, 1 < |u j| := by
      by_contra! h
      exact hin ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩
    obtain ⟨j, hj⟩ := hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), (hcoord j).eventually (eventually_gt_nhds hj)]
      with R hR hRJ
    change 0 = if Q R ∈ B R then ‖V R‖ ^ p else 0
    rw [ite_eq_right fun h => hRJ.not_ge ((hmem R hR).mp h j)]

private theorem norm_lattice_div {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) :
    ‖toLp 2 (fun j => (x j : ℝ) / R)‖ = R⁻¹ * ‖toLp 2 (fun j => (x j : ℝ))‖ := by
  have he : toLp 2 (fun j => (x j : ℝ) / R) = R⁻¹ • toLp 2 (fun j => (x j : ℝ)) := by
    ext j
    change (x j : ℝ) / R = R⁻¹ * x j
    rw [div_eq_mul_inv, mul_comm]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]

private theorem one_le_lattice_norm {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) :
    1 ≤ ‖toLp 2 (fun j => (x j : ℝ))‖ := by
  have hex : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ := hex
  have hj' : (1 : ℤ) ≤ |x j| := by
    have := abs_pos.mpr hj
    omega
  exact (show (1 : ℝ) ≤ |(x j : ℝ)| by exact_mod_cast hj').trans
    (abs_coord_le_lattice_norm x j)

open MeasureTheory Metric in
private theorem tendsto_scaled_latticePower_boxSum {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α) (hαd : α < d) :
    Tendsto (fun R : ℝ => R ^ (-α) * ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋),
      ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) atTop
      (𝓝 (∫ u in Set.Icc (-1 : Fin d → ℝ) 1, ‖toLp 2 u‖ ^ (-(d : ℝ) + α))) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let p := -(d : ℝ) + α
  have hp : p < 0 := by dsimp [p]; linarith
  let S (R : ℝ) := Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)
  let Q (R : ℝ) (u : Fin d → ℝ) (j : Fin d) := ⌊R * u j + 1 / 2⌋
  let V (R : ℝ) (u : Fin d → ℝ) := toLp 2 (fun j => (Q R u j : ℝ) / R)
  let F (R : ℝ) (u : Fin d → ℝ) := if Q R u ∈ S R then ‖V R u‖ ^ p else 0
  let E := Set.Icc (-1 : Fin d → ℝ) 1
  let f (u : Fin d → ℝ) := E.indicator (fun v => ‖toLp 2 v‖ ^ p) u
  let C : ℝ := 1 + Real.sqrt d / 2
  let r : ℝ := 2 * Real.sqrt d + 1
  let G (u : EuclideanSpace ℝ (Fin d)) :=
    (ball 0 r).indicator (fun v => C ^ (-p) * ‖v‖ ^ p) u
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hG : Integrable G := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact (integrableOn_euclidean_norm_rpow_ball hd hα hr).const_mul _
  have hm (R : ℝ) : Measurable (F R) := by
    have hQ : Measurable (Q R) := measurable_lattice_rounding R
    have hi : MeasurableSet {x : Fin d → ℤ | x ∈ S R} := (S R).finite_toSet.measurableSet
    exact ((measurable_of_countable (fun x : Fin d → ℤ =>
      ‖toLp 2 (fun j => (x j : ℝ) / R)‖ ^ p)).comp hQ).ite (hi.preimage hQ) measurable_const
  have hz : ∀ᵐ u : Fin d → ℝ ∂volume, u ≠ 0 := by
    change ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ))ᶜ ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton (0 : Fin d → ℝ))
  have hbd : ∀ᵐ u : Fin d → ℝ ∂volume, ∀ j, |u j| ≠ 1 := by
    rw [volume_pi]
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin d => volume) j (1 : ℝ),
      Measure.ae_eval_ne (fun _ : Fin d => volume) j (-1 : ℝ)] with u h₁ h₂
    intro he
    rcases abs_choice (u j) with h | h
    · exact h₁ (h.symm.trans he)
    · exact h₂ (by linarith)
  have hdom : ∀ᶠ R in atTop, ∀ᵐ u : Fin d → ℝ ∂volume, ‖F R u‖ ≤ G (toLp 2 u) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    filter_upwards [hz] with u hu
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hu₀ : 0 < ‖toLp 2 u‖ := norm_pos_iff.mpr (fun h => hu ((toLp_eq_zero 2).mp h))
    have hnonneg : 0 ≤ G (toLp 2 u) := by
      dsimp [G]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hbox : Q R u ∈ S R
    · by_cases hQ : Q R u = 0
      · have hV : V R u = 0 := by simp [V, hQ, Pi.zero_def]
        simpa [F, hbox, hV, Real.zero_rpow hp.ne] using hnonneg
      have hVnorm : ‖V R u‖ = R⁻¹ * ‖toLp 2 (fun j => (Q R u j : ℝ))‖ :=
        norm_lattice_div hR₀ _
      have hVlo : R⁻¹ ≤ ‖V R u‖ := by
        rw [hVnorm]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (one_le_lattice_norm hQ) (inv_nonneg.mpr hR₀.le)
      have hVhi : ‖V R u‖ ≤ Real.sqrt d := by
        rw [hVnorm]
        have hh := lattice_norm_le_of_mem_box hR₀.le hbox
        calc
          _ ≤ R⁻¹ * (Real.sqrt d * R) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by field_simp
      have herr : ‖toLp 2 u - V R u‖ ≤ Real.sqrt d * (2 * R)⁻¹ := by
        rw [norm_sub_rev]
        exact norm_lattice_rounding_sub_le hR₀ u
      have htri : ‖toLp 2 u‖ ≤ ‖toLp 2 u - V R u‖ + ‖V R u‖ := by
        simpa only [sub_add_cancel] using norm_add_le (toLp 2 u - V R u) (V R u)
      have hscale : ‖toLp 2 u‖ ≤ C * ‖V R u‖ := by
        have hb : Real.sqrt d * (2 * R)⁻¹ ≤ (Real.sqrt d / 2) * ‖V R u‖ := by
          calc
            _ = (Real.sqrt d / 2) * R⁻¹ := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hVlo (by positivity)
        dsimp only [C]
        rw [add_mul, one_mul]
        linarith
      have hball : toLp 2 u ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [mem_ball_zero_iff]
        have hinv : (2 * R)⁻¹ ≤ 1 / 2 := by
          simpa only [one_div] using one_div_le_one_div_of_le
            (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 2 * R by linarith)
        have hh := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg (d : ℝ))
        dsimp [r]
        linarith [Real.sqrt_nonneg (d : ℝ)]
      change ‖if Q R u ∈ S R then ‖V R u‖ ^ p else 0‖ ≤
        (ball 0 r).indicator (fun v => C ^ (-p) * ‖v‖ ^ p) (toLp 2 u)
      rw [ite_eq_left hbox, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Set.indicator_of_mem hball]
      have hsub : ‖toLp 2 u‖ / C ≤ ‖V R u‖ :=
        (div_le_iff₀ hC).mpr (mul_comm C ‖V R u‖ ▸ hscale)
      have hb := Real.rpow_le_rpow_of_nonpos (div_pos hu₀ hC) hsub hp.le
      rwa [div_eq_mul_inv, Real.mul_rpow hu₀.le (inv_nonneg.mpr hC.le),
        ← Real.rpow_neg_eq_inv_rpow, mul_comm] at hb
    · simpa [F, hbox] using hnonneg
  have hF := tendsto_integral_filter_of_dominated_convergence (G ∘ toLp 2)
    (Eventually.of_forall fun R => (hm R).aestronglyMeasurable) hdom
    (((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr hG)
    (by
      filter_upwards [hz, hbd] with u hu hu'
      exact tendsto_lattice_rounding_power p u hu hu')
  rw [show (∫ u, f u) = ∫ u in E, ‖toLp 2 u‖ ^ p from
    integral_indicator (f := fun u => ‖toLp 2 u‖ ^ p) measurableSet_Icc] at hF
  refine hF.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  change (∫ u, F R u) = R ^ (-α) *
    ∑ x ∈ S R, ‖toLp 2 (fun j => (x j : ℝ))‖ ^ p
  have hround : (∫ u, F R u) = R⁻¹ ^ d *
      ∑ x ∈ S R, ‖toLp 2 (fun j => (x j : ℝ) / R)‖ ^ p :=
    integral_lattice_rounding hR (S R) (fun x => ‖toLp 2 (fun j => (x j : ℝ) / R)‖ ^ p)
  rw [hround, mul_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [norm_lattice_div hR, Real.mul_rpow (by positivity) (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_natCast, ← Real.rpow_add (by positivity), ← Real.rpow_neg_eq_inv_rpow]
  congr 2
  dsimp [p]
  ring

open MeasureTheory in
/-- The exact power-law constant is the integral of the model power over the
unit box. -/
theorem isEquivalent_boxSum_of_isEquivalent {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hα : 0 < α) (hαd : α < d) (hc : 0 < c)
    (a : (Fin d → ℤ) → ℝ) (_ha : 0 ≤ a)
    (h : a ~[cofinite] fun x => c * ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)) :
    (fun R : ℝ => ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x) ~[atTop]
      (fun R : ℝ => c * R ^ α *
        ∫ u in Set.Icc (-1 : Fin d → ℝ) 1, ‖toLp 2 u‖ ^ (-(d : ℝ) + α)) := by
  let B (R : ℝ) := Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋)
  let b (x : Fin d → ℤ) := ‖toLp 2 (fun j => (x j : ℝ))‖ ^ (-(d : ℝ) + α)
  let F (R : ℝ) := ∑ x ∈ B R, b x
  let K := ∫ u in Set.Icc (-1 : Fin d → ℝ) 1, ‖toLp 2 u‖ ^ (-(d : ℝ) + α)
  have hlim : Tendsto (fun R => R ^ (-α) * F R) atTop (𝓝 K) :=
    tendsto_scaled_latticePower_boxSum hd hα hαd
  obtain ⟨D, hD, hbound⟩ := (isTheta_latticePower_boxSum hd hα hαd).2.exists_pos
  have hK : 0 < K := by
    have hge : D⁻¹ ≤ K := ge_of_tendsto hlim (by
      filter_upwards [hbound.bound, eventually_gt_atTop (0 : ℝ)] with R hB hR
      have hF : 0 ≤ F R := sum_nonneg fun _ _ => by dsimp [b]; positivity
      change ‖R ^ α‖ ≤ D * ‖F R‖ at hB
      have hb : R ^ α ≤ D * F R := by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.norm_of_nonneg hF]
          using hB
      rw [Real.rpow_neg hR.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hR α)]
      rw [mul_comm _ D⁻¹]
      exact (inv_mul_le_iff₀ hD).mpr hb)
    exact (inv_pos.mpr hD).trans_le hge
  have hequiv : F ~[atTop] (fun R : ℝ => R ^ α * K) := by
    apply (isEquivalent_iff_tendsto_one ?_).mpr
    · have hdiv := hlim.div_const K
      rw [div_self hK.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      change R ^ (-α) * F R / K = F R / (R ^ α * K)
      rw [Real.rpow_neg hR.le]
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact mul_ne_zero (Real.rpow_pos_of_pos hR _).ne' hK.ne'
  have hdiv : Tendsto (fun R => c * F R) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_latticePower_boxSum_atTop hd hα hαd)
  have hdiv' : Tendsto (fun R => ∑ x ∈ B R, c * b x) atTop atTop := by
    simpa only [F, mul_sum] using hdiv
  have hsum := isEquivalent_sum_of_cofinite atTop B
    (b := fun x => c * b x) (fun x => by dsimp [b]; positivity) h hdiv'
  have hs : (fun R => ∑ x ∈ B R, a x) ~[atTop] (fun R => c * F R) := by
    simpa only [F, mul_sum] using hsum
  have hcRefl : (fun _ : ℝ => c) ~[atTop] (fun _ => c) := IsEquivalent.refl
  have ht := hs.trans (hcRefl.mul hequiv)
  change (fun R => ∑ x ∈ B R, a x) ~[atTop] (fun R => c * (R ^ α * K)) at ht
  simpa only [mul_assoc, K, B] using ht

end PercLib.Analysis
