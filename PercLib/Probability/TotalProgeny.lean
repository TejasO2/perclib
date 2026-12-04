/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Tactic.Ring
public import TauCeti.Probability.Exchangeability.IID

/-!
# The cycle count for a Galton–Watson exploration queue

A walk with steps at least minus one and a drop of `m` over a period has
exactly `m` starting points per period whose first descent of size `m`
takes the whole period.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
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
    simp only [hiff, hmove]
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

/-- Positive partial queues characterize the first empty time for a walk that
can decrease by at most one in a step. -/
private theorem isLeast_queue_zero_iff (Q : ℕ → ℤ) {k : ℕ}
    (hk : 0 < k) (hQ₀ : 0 < Q 0) (hstep : ∀ n, Q n - 1 ≤ Q (n + 1)) :
    IsLeast {j : ℕ | 1 ≤ j ∧ Q j = 0} k ↔ Q k = 0 ∧ ∀ j < k, 0 < Q j := by
  refine ⟨fun h => ⟨h.1.2, ?_⟩, ?_⟩
  · intro j hj
    induction j with
    | zero => exact hQ₀
    | succ j ih =>
      have hj' : 0 < Q j := ih (by omega)
      have h₁ := hstep j
      have h₂ : Q (j + 1) ≠ 0 := fun he => by
        have := h.2 (show j + 1 ∈ {n : ℕ | 1 ≤ n ∧ Q n = 0} from ⟨by omega, he⟩)
        omega
      omega
  · rintro ⟨hzero, hpos⟩
    refine ⟨⟨by omega, hzero⟩, ?_⟩
    intro j hj
    by_contra hn
    exact (hpos j (by omega)).ne' hj.2

/-- A sum over a complete period is independent of the starting index. -/
private theorem sum_range_periodic_shift (z : ℕ → ℤ) (k i : ℕ)
    (hperiod : ∀ i, z (i + k) = z i) :
    (∑ j ∈ range k, z (i + j)) = ∑ j ∈ range k, z j := by
  let X (n : ℕ) : ℤ := ∑ t ∈ range n, z t
  have hstep (n : ℕ) : X (n + 1) = X n + z n := sum_range_succ _ _
  have hadd (n j : ℕ) : X (n + j) = X n + ∑ t ∈ range j, z (n + t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + (j + 1) = n + j + 1 by omega, hstep, ih, sum_range_succ]
      ring
  have hshift (n : ℕ) : X (n + k) = X n + X k := by
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [show n + 1 + k = n + k + 1 by omega, hstep, hstep, ih, hperiod]
      ring
  have h := (hadd i k).symm.trans (hshift i)
  exact add_left_cancel h

open Classical in
/-- The cycle count in terms of periodic increments of the exploration queue. -/
theorem sum_cycle_queue_empty (z : ℕ → ℤ) {k : ℕ} {m : ℤ}
    (hk : 0 < k) (hm : 0 < m)
    (hperiod : ∀ i, z (i + k) = z i) (hz : ∀ i, -1 ≤ z i)
    (hsum : (∑ j ∈ range k, z j) = -m) :
    (∑ i ∈ range k, if IsLeast {j : ℕ | 1 ≤ j ∧
      m + ∑ t ∈ range j, z (i + t) = 0} k then (1 : ℤ) else 0) = m := by
  classical
  let X (n : ℕ) : ℤ := ∑ t ∈ range n, z t
  have hXstep (i : ℕ) : X (i + 1) = X i + z i := sum_range_succ _ _
  have hXadd (i j : ℕ) : X (i + j) = X i + ∑ t ∈ range j, z (i + t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show i + (j + 1) = i + j + 1 by omega, hXstep, ih, sum_range_succ]
      ring
  have hXperiod (i : ℕ) : X (i + k) = X i - m := by
    rw [hXadd, sum_range_periodic_shift z k i hperiod, hsum, sub_eq_add_neg]
  refine Eq.trans ?_ (sum_cycle_firstDescent X hk hm hXperiod (fun i => by
    rw [hXstep]
    have := hz i
    omega))
  apply sum_congr rfl
  intro i _
  congr 1
  apply propext
  let Q (j : ℕ) := m + ∑ t ∈ range j, z (i + t)
  have hQ₀ : 0 < Q 0 := by simpa [Q] using hm
  have hQstep (j : ℕ) : Q j - 1 ≤ Q (j + 1) := by
    dsimp only [Q]
    rw [sum_range_succ]
    have := hz (i + j)
    omega
  change IsLeast {j : ℕ | 1 ≤ j ∧ Q j = 0} k ↔ _
  rw [isLeast_queue_zero_iff Q hk hQ₀ hQstep]
  have hzero : Q k = 0 := by dsimp only [Q]; have := hXadd i k; rw [hXperiod] at this; omega
  simp only [hzero, true_and]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  have h := hXadd i j
  rw [hXperiod]
  dsimp only [Q]
  omega

open Classical in
private theorem sum_cycle_offspring (x : ℕ → ℕ) {m k : ℕ}
    (hm : 0 < m) (hk : m ≤ k) :
    (∑ i ∈ range k, if IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ t ∈ range j, ((x ((i + t) % k) : ℤ) - 1) = 0} k
        then (1 : ℕ) else 0) =
      if (∑ j ∈ range k, x j) = k - m then m else 0 := by
  classical
  have hk' : 0 < k := hm.trans_le hk
  let z (i : ℕ) : ℤ := (x (i % k) : ℤ) - 1
  have hperiod (i : ℕ) : z (i + k) = z i := by simp [z]
  have hz (i : ℕ) : -1 ≤ z i := by dsimp [z]; omega
  have hsum : (∑ j ∈ range k, z j) = ((∑ j ∈ range k, x j : ℕ) : ℤ) - k := by
    dsimp only [z]
    rw [sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Nat.mod_eq_of_lt (mem_range.mp hj)]
  split_ifs with h
  · have hs : (∑ j ∈ range k, z j) = -(m : ℤ) := by rw [hsum, h]; omega
    have hc := sum_cycle_queue_empty z hk' (by exact_mod_cast hm) hperiod hz hs
    exact_mod_cast hc
  · apply sum_eq_zero
    intro i _
    have hnot : ¬IsLeast {j : ℕ | 1 ≤ j ∧
        (m : ℤ) + ∑ t ∈ range j, z (i + t) = 0} k := by
      intro hz₀
      have hq := hz₀.1.2
      rw [sum_range_periodic_shift z k i hperiod, hsum] at hq
      apply h
      omega
    exact ite_eq_right hnot

private theorem isLeast_queue_congr {Q R : ℕ → ℤ} {k : ℕ}
    (h : ∀ j ≤ k, Q j = R j) :
    IsLeast {j : ℕ | 1 ≤ j ∧ Q j = 0} k ↔
      IsLeast {j : ℕ | 1 ≤ j ∧ R j = 0} k := by
  constructor
  · intro hQ
    refine ⟨⟨hQ.1.1, (h k le_rfl).symm.trans hQ.1.2⟩, ?_⟩
    intro j hj
    by_contra hn
    exact hn (hQ.2 (show j ∈ {i | 1 ≤ i ∧ Q i = 0} from
      ⟨hj.1, (h j (le_of_lt (lt_of_not_ge hn))).trans hj.2⟩))
  · intro hR
    refine ⟨⟨hR.1.1, (h k le_rfl).trans hR.1.2⟩, ?_⟩
    intro j hj
    by_contra hn
    exact hn (hR.2 (show j ∈ {i | 1 ≤ i ∧ R i = 0} from
      ⟨hj.1, (h j (le_of_lt (lt_of_not_ge hn))).symm.trans hj.2⟩))

/-- Dwass's formula for the total progeny of a forest started with `m` individuals,
represented by the first empty time of its breadth-first queue. -/
theorem measure_queue_empty_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℕ) (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    (P {ω | IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ t ∈ range j, ((ξ t ω : ℤ) - 1) = 0} k}).toReal =
      (m / k : ℝ) * (P {ω | ∑ t ∈ range k, ξ t ω = k - m}).toReal := by
  classical
  have hk' : 0 < k := lt_of_lt_of_le hm hk
  let _ : NeZero k := ⟨hk'.ne'⟩
  let A : Set (Fin k → ℕ) := {x | IsLeast {j : ℕ | 1 ≤ j ∧
    (m : ℤ) + ∑ t ∈ range j, ((x (Fin.ofNat k t) : ℤ) - 1) = 0} k}
  let E (i : ℕ) : Set Ω := {ω | IsLeast {j : ℕ | 1 ≤ j ∧
    (m : ℤ) + ∑ t ∈ range j, ((ξ ((i + t) % k) ω : ℤ) - 1) = 0} k}
  let B : Set Ω := {ω | ∑ t ∈ range k, ξ t ω = k - m}
  have hA : MeasurableSet A := Set.Countable.measurableSet (Set.to_countable A)
  have hE (i : ℕ) : MeasurableSet (E i) := by
    have he : E i = (fun ω (t : Fin k) => ξ ((i + t.val) % k) ω) ⁻¹' A := by
      ext ω
      change IsLeast _ k ↔ IsLeast _ k
      simp only [Fin.val_ofNat, Nat.add_mod_mod]
    rw [he]
    exact hA.preimage (measurable_pi_iff.mpr fun _ => hξ _)
  have hB : MeasurableSet B := (measurableSet_singleton (k - m)).preimage (by fun_prop)
  have hperm := Exchangeable.of_iIndepFun_identDistrib hind hid k
  have hEq (i : ℕ) (hi : i ∈ range k) : P (E i) = P (E 0) := by
    let σ : Equiv.Perm (Fin k) := Equiv.addLeft ⟨i, mem_range.mp hi⟩
    let R (ω : Ω) (t : Fin k) := ξ (σ t).val ω
    let U (ω : Ω) (t : Fin k) := ξ t.val ω
    have hmap : P.map R = P.map U := by
      simpa only [prefixLaw, blockLaw_def, R, U] using hperm σ
    have hσ (t : ℕ) : (σ (Fin.ofNat k t)).val = (i + t) % k := by
      change (i + t % k) % k = (i + t) % k
      rw [Nat.add_mod_mod]
    have hpre (ω : Ω) : R ω ∈ A ↔ ω ∈ E i := by
      change IsLeast _ k ↔ IsLeast _ k
      simp only [R, hσ]
    have hpre₀ (ω : Ω) : U ω ∈ A ↔ ω ∈ E 0 := by
      change IsLeast _ k ↔ IsLeast _ k
      simp only [U, Fin.val_ofNat, zero_add]
    have h₁ : R ⁻¹' A = E i := Set.ext hpre
    have h₂ : U ⁻¹' A = E 0 := Set.ext hpre₀
    rw [← h₁, ← h₂, ← Measure.map_apply (measurable_pi_iff.mpr fun _ => hξ _) hA,
      ← Measure.map_apply (measurable_pi_iff.mpr fun _ => hξ _) hA, hmap]
  have hcount (ω : Ω) :
      (∑ i ∈ range k, (E i).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        B.indicator (fun _ => (m : ℝ≥0∞)) ω := by
    simp only [Set.indicator, E, B, Set.mem_ofPred_eq]
    exact_mod_cast sum_cycle_offspring (fun i => ξ i ω) hm hk
  have hmass : (k : ℝ≥0∞) * P (E 0) = (m : ℝ≥0∞) * P B := by
    calc
      _ = ∑ i ∈ range k, P (E i) := by
        rw [sum_congr rfl (fun i hi => hEq i hi), sum_const, card_range, nsmul_eq_mul]
      _ = ∫⁻ ω, ∑ i ∈ range k, (E i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hE i)]
        exact sum_congr rfl fun i _ => (lintegral_indicator_one (hE i)).symm
      _ = _ := by
        simp_rw [hcount]
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
  have he₀ : E 0 = {ω | IsLeast {j : ℕ | 1 ≤ j ∧
      (m : ℤ) + ∑ t ∈ range j, ((ξ t ω : ℤ) - 1) = 0} k} := by
    ext ω
    apply isLeast_queue_congr
    intro j hj
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [zero_add, Nat.mod_eq_of_lt ((mem_range.mp ht).trans_le hj)]
  have hreal := congrArg ENNReal.toReal hmass
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [← he₀, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hk'.ne')]
  linarith

end PercLib.Probability
