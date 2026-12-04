/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Tactic.Ring

/-!
# The cycle count for a Galton–Watson exploration queue

A walk with steps at least minus one and a drop of `m` over a period has
exactly `m` starting points per period whose first descent of size `m`
takes the whole period.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PercLib.Probability

/-- Count the starting points whose endpoint is strictly below the previous window.
For a walk that drops by `m` each period, this is the cycle lemma: the moving
minimum drops by one at each such point and by `m` over a period. -/
theorem sum_cycle_firstDescent (X : ℕ → ℤ) {k : ℕ} {m : ℤ}
    (hk : 0 < k) (hm : 0 < m)
    (hperiod : ∀ i, X (i + k) = X i - m)
    (hstep : ∀ i, X i - 1 ≤ X (i + 1)) :
    (∑ i ∈ range k, if ∀ j < k, X (i + k) < X (i + j) then (1 : ℤ) else 0) = m := by
  classical
  let W (i : ℕ) := (range k).image (fun j => X (i + j))
  have hW (i : ℕ) : (W i).Nonempty :=
    ⟨X (i + 0), mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩⟩
  let M (i : ℕ) := (W i).min' (hW i)
  have hMle (i j : ℕ) (hj : j < k) : M i ≤ X (i + j) :=
    min'_le _ _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)
  have hMattain (i : ℕ) : ∃ j < k, X (i + j) = M i := by
    obtain ⟨j, hj, h⟩ := mem_image.mp (min'_mem (W i) (hW i))
    exact ⟨j, mem_range.mp hj, h⟩
  have hMperiod : M k = M 0 - m := by
    obtain ⟨j, hj, hj₀⟩ := hMattain 0
    obtain ⟨l, hl, hlₖ⟩ := hMattain k
    apply le_antisymm
    · have h₁ := hMle k j hj
      rw [Nat.add_comm k j, hperiod] at h₁
      simp only [zero_add] at hj₀
      omega
    · have h₂ := hMle 0 l hl
      rw [Nat.add_comm k l, hperiod] at hlₖ
      simp only [zero_add] at h₂
      omega
  have hmove (i : ℕ) : M (i + 1) = min (M i) (X (i + k)) := by
    have hend : M (i + 1) ≤ X (i + k) := by
      have h := hMle (i + 1) (k - 1) (by omega)
      rwa [show i + 1 + (k - 1) = i + k by omega] at h
    apply le_antisymm
    · apply le_min _ hend
      obtain ⟨j, hj, he⟩ := hMattain i
      cases j with
      | zero => simp only [Nat.add_zero] at he; rw [hperiod] at hend; omega
      | succ j =>
        have h := hMle (i + 1) j (by omega)
        rwa [show i + 1 + j = i + (j + 1) by omega, he] at h
    · obtain ⟨j, hj, he⟩ := hMattain (i + 1)
      rcases lt_or_ge (j + 1) k with hj' | hj'
      · exact (min_le_left _ _).trans ((hMle i (j + 1) hj').trans_eq
          (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using he))
      · have : i + 1 + j = i + k := by omega
        rw [this] at he
        exact (min_le_right _ _).trans_eq he
  have hdrop (i : ℕ) :
      (if ∀ j < k, X (i + k) < X (i + j) then (1 : ℤ) else 0) =
        M i - M (i + 1) := by
    have hiff : (∀ j < k, X (i + k) < X (i + j)) ↔ X (i + k) < M i := by
      constructor
      · intro h
        obtain ⟨j, hj, he⟩ := hMattain i
        exact (h j hj).trans_eq he
      · exact fun h j hj => h.trans_le (hMle i j hj)
    rw [hiff, hmove]
    split_ifs with h
    · rw [min_eq_right h.le]
      have h₁ := hMle i (k - 1) (by omega)
      have h₂ := hstep (i + (k - 1))
      rw [show i + (k - 1) + 1 = i + k by omega] at h₂
      omega
    · rw [min_eq_left (le_of_not_gt h), sub_self]
  simp_rw [hdrop]
  have htel (n : ℕ) : (∑ i ∈ range n, (M i - M (i + 1))) = M 0 - M n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [htel, hMperiod]
  ring

/-- An exploration queue with `m` initial individuals cannot empty before step `m`. -/
theorem measure_queue_empty_before_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℕ → Ω → ℕ) {m k : ℕ} (hk : k < m) :
    P {ω | IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ i ∈ range j, ((ξ i ω : ℤ) - 1) = 0} k} = 0 := by
  have he : {ω | IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ i ∈ range j, ((ξ i ω : ℤ) - 1) = 0} k} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hq := hω.1.2
    rw [sum_sub_distrib] at hq
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hq
    have hnonneg : 0 ≤ ∑ i ∈ range k, (ξ i ω : ℤ) := sum_nonneg fun _ _ => by positivity
    omega
  rw [he, measure_empty]

end PercLib.Probability
