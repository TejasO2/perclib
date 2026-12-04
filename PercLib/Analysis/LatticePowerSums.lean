/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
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

/-- A pointwise upper bound outside a finite set transfers to finite sums when
the sums of the nonnegative reference function tend to infinity. -/
theorem isBigO_sum_of_cofinite {ι R : Type*} (l : Filter R) (s : R → Finset ι)
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a =O[cofinite] b)
    (hdiv : Tendsto (fun r => ∑ x ∈ s r, b x) l atTop) :
    (fun r => ∑ x ∈ s r, a x) =O[l] (fun r => ∑ x ∈ s r, b x) := by
  classical
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  have hev : ∀ᶠ x in cofinite, a x ≤ C * b x := hbound.bound.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x), abs_of_nonneg (hb x)] using hx
  let bad := (eventually_cofinite.mp hev).toFinset
  let D := ∑ x ∈ bad, a x
  have hpoint (x : ι) : a x ≤ C * b x + if x ∈ bad then a x else 0 := by
    by_cases hx : x ∈ bad
    · simpa only [hx, ite_true, le_add_iff_nonneg_left] using mul_nonneg hC.le (hb x)
    · have hh : a x ≤ C * b x := by
        simpa [bad, Set.Finite.mem_toFinset] using hx
      simpa only [hx, ite_false, add_zero] using hh
  apply IsBigO.of_bound (C + 1)
  filter_upwards [tendsto_atTop.mp hdiv D] with r hr
  have hA : 0 ≤ ∑ x ∈ s r, a x := sum_nonneg fun x _ => ha x
  have hB : 0 ≤ ∑ x ∈ s r, b x := sum_nonneg fun x _ => hb x
  rw [Real.norm_eq_abs, abs_of_nonneg hA, Real.norm_eq_abs, abs_of_nonneg hB]
  calc
    _ ≤ ∑ x ∈ s r, (C * b x + if x ∈ bad then a x else 0) :=
      sum_le_sum fun x _ => hpoint x
    _ ≤ C * (∑ x ∈ s r, b x) + D := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      gcongr
      exact sum_le_sum_of_subset_of_nonneg
        (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => ha x)
    _ ≤ _ := by rw [add_mul, one_mul]; linarith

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

end PercLib.Analysis
