/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New for this project. No upstream proof is copied.
-/
module

public import PercLib.Probability.DeterminedIndependence

/-!
# Suppressed coordinates keep their product law

Let `Φ` send a configuration to a smaller one, obtained by closing a set `S ζ` of coordinates
that is computed from the smaller configuration `ζ` itself, in the sense that
`Φ ω = ζ ↔ ω \ S ζ = ζ`. Under a finite product Bernoulli law, the suppressed coordinates are
independent of the smaller configuration: the event that every suppressed coordinate is closed
contributes, for each value of the smaller configuration, the probability that a fixed set of
coordinates is closed.

## Main results

* `prodBernoulli_preimage_inter_disjoint`: for a fixed value `ζ`, the events `Φ ω = ζ` and
  `Disjoint ω (S ζ)` are independent.
* `levelSuppressed_eq_iff`: a smaller configuration built level by level, suppressing at each
  step a set computed from what is already built, has this form.
* `lintegral_indicator_disjoint_levelSuppressed`: the resulting identity for levelled
  suppression.
* `lintegral_indicator_disjoint_suppressed`: integrating a function of the smaller configuration
  over the event that every suppressed coordinate is closed is the same as weighting it by the
  probability that its suppressed set is closed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Probability

variable {ι : Type*}

/-- If a smaller configuration `Φ ω` is characterised by `Φ ω = ζ ↔ ω \ S ζ = ζ`, then for each
value `ζ` the event `Φ ω = ζ` is independent of the event that the coordinates `S ζ` are all
closed. -/
theorem prodBernoulli_preimage_inter_disjoint [Finite ι] (p : ι → unitInterval)
    (Φ S : Set ι → Set ι) (hΦ : ∀ ω ζ, Φ ω = ζ ↔ ω \ S ζ = ζ) (ζ : Set ι) :
    prodBernoulli p (Φ ⁻¹' {ζ} ∩ {ω | Disjoint ω (S ζ)}) =
      prodBernoulli p (Φ ⁻¹' {ζ}) * prodBernoulli p {ω | Disjoint ω (S ζ)} := by
  refine prodBernoulli_inter_of_determined p (P := (S ζ)ᶜ) (Q := S ζ) disjoint_compl_left
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet ?_ ?_
  · intro ω ω' h
    simp only [mem_preimage, mem_singleton_iff, hΦ, sdiff_eq, h]
  · intro ω ω' h
    rw [mem_ofPred_eq, mem_ofPred_eq, disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, h]

/-- **Suppressed coordinates.** Let `Φ ω` be a smaller configuration whose suppressed set `S ζ`
is computed from the smaller configuration, `Φ ω = ζ ↔ ω \ S ζ = ζ`. Then, under a finite
product Bernoulli law, the integral of `H (Φ ω)` over the event that all suppressed coordinates
are closed equals the integral of `H (Φ ω)` weighted by the probability that the set
`S (Φ ω)` is closed. -/
theorem lintegral_indicator_disjoint_suppressed [Finite ι] (p : ι → unitInterval)
    (Φ S : Set ι → Set ι) (hΦ : ∀ ω ζ, Φ ω = ζ ↔ ω \ S ζ = ζ) (H : Set ι → ℝ≥0∞) :
    ∫⁻ ω, {ω | Disjoint ω (S (Φ ω))}.indicator (fun ω => H (Φ ω)) ω ∂prodBernoulli p =
      ∫⁻ ω, H (Φ ω) * prodBernoulli p {η | Disjoint η (S (Φ ω))} ∂prodBernoulli p := by
  have hU : (⋃ ζ : Set ι, Φ ⁻¹' {ζ}) = univ := by
    ext ω; simp
  have hd : Pairwise (Function.onFun Disjoint fun ζ : Set ι => Φ ⁻¹' {ζ}) :=
    fun ζ ζ' h => (disjoint_singleton.2 h).preimage Φ
  have hm : ∀ ζ : Set ι, MeasurableSet (Φ ⁻¹' {ζ}) := fun _ => (Set.toFinite _).measurableSet
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd, ← setLIntegral_univ (f := fun ω => _ * _),
    ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun ζ => ?_
  have h1 : ∫⁻ ω in Φ ⁻¹' {ζ}, {ω | Disjoint ω (S (Φ ω))}.indicator (fun ω => H (Φ ω)) ω
      ∂prodBernoulli p = ∫⁻ ω in Φ ⁻¹' {ζ}, {ω | Disjoint ω (S ζ)}.indicator (fun _ => H ζ) ω
      ∂prodBernoulli p := by
    refine setLIntegral_congr_fun (hm ζ) fun ω hω => ?_
    rw [mem_preimage, mem_singleton_iff] at hω
    subst hω
    rfl
  have h2 : ∫⁻ ω in Φ ⁻¹' {ζ}, H (Φ ω) * prodBernoulli p {η | Disjoint η (S (Φ ω))}
      ∂prodBernoulli p = ∫⁻ ω in Φ ⁻¹' {ζ}, H ζ * prodBernoulli p {η | Disjoint η (S ζ)}
      ∂prodBernoulli p := by
    refine setLIntegral_congr_fun (hm ζ) fun ω hω => ?_
    rw [mem_preimage, mem_singleton_iff] at hω
    rw [hω]
  rw [h1, h2, lintegral_indicator_const ((Set.toFinite _).measurableSet), setLIntegral_const,
    Measure.restrict_apply ((Set.toFinite _).measurableSet), inter_comm,
    prodBernoulli_preimage_inter_disjoint p Φ S hΦ ζ]
  ring

/-- **Levelled suppression.** Reveal the regions `R 0 ⊆ R 1 ⊆ ⋯` in turn. At step `m + 1` the
new coordinates `R (m + 1) \ R m` are added to the smaller configuration `Φ m ω`, except a set
`sup m (Φ m ω) ⊆ R (m + 1) \ R m` computed from the smaller configuration on `R m`. Then the
smaller configuration at level `n` is characterised by
`Φ n ω = ζ ↔ (ω ∩ R n) \ ⋃ m < n, sup m ζ = ζ`. -/
theorem levelSuppressed_eq_iff {R : ℕ → Set ι} (hR : Monotone R) (sup : ℕ → Set ι → Set ι)
    (hsup : ∀ m ζ, sup m ζ ⊆ R (m + 1) \ R m) (hsupR : ∀ m ζ, sup m (ζ ∩ R m) = sup m ζ)
    (Φ : ℕ → Set ι → Set ι) (h0 : ∀ ω, Φ 0 ω = ω ∩ R 0)
    (hsucc : ∀ m ω, Φ (m + 1) ω = Φ m ω ∪ ((ω ∩ (R (m + 1) \ R m)) \ sup m (Φ m ω)))
    (n : ℕ) (ω ζ : Set ι) :
    Φ n ω = ζ ↔ (ω ∩ R n) \ ⋃ m < n, sup m ζ = ζ := by
  -- the suppressed union up to level `n` only sees `ζ ∩ R k` for `k ≥ n - 1`
  have hS : ∀ n ζ ζ', ζ ∩ R n = ζ' ∩ R n → (⋃ m < n + 1, sup m ζ) = ⋃ m < n + 1, sup m ζ' := by
    intro n ζ ζ' h
    refine iUnion₂_congr fun m hm => ?_
    have hmn : R m ⊆ R n := hR (Nat.lt_succ_iff.1 hm)
    have : ζ ∩ R m = ζ' ∩ R m := by
      rw [← inter_eq_right.2 hmn, ← inter_assoc, h, inter_assoc]
    rw [← hsupR m ζ, this, hsupR]
  have hSsub : ∀ n ζ, (⋃ m < n, sup m ζ) ⊆ R n := by
    intro n ζ
    refine iUnion₂_subset fun m hm => (hsup m ζ).trans (sdiff_subset.trans (hR hm))
  have hsucc_union : ∀ n ζ, (⋃ m < n + 1, sup m ζ) = (⋃ m < n, sup m ζ) ∪ sup n ζ := by
    intro n ζ
    ext i
    simp only [mem_iUnion, mem_union, exists_prop, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨m, hm | rfl, hi⟩
      exacts [Or.inl ⟨m, hm, hi⟩, Or.inr hi]
    · rintro (⟨m, hm, hi⟩ | hi)
      exacts [⟨m, Or.inl hm, hi⟩, ⟨n, Or.inr rfl, hi⟩]
  have hΦsub : ∀ n ω, Φ n ω ⊆ R n := by
    intro n
    induction n with
    | zero => intro ω; rw [h0]; exact inter_subset_right
    | succ n ih =>
      intro ω
      rw [hsucc]
      exact union_subset ((ih ω).trans (hR n.le_succ))
        (sdiff_subset.trans (inter_subset_right.trans sdiff_subset))
  have hΦR : ∀ n ω, Φ (n + 1) ω ∩ R n = Φ n ω := by
    intro n ω
    rw [hsucc, union_inter_distrib_right, inter_eq_left.2 (hΦsub n ω)]
    have : (ω ∩ (R (n + 1) \ R n)) \ sup n (Φ n ω) ∩ R n = ∅ := by
      ext i; simp +contextual
    rw [this, union_empty]
  -- the forward direction: `Φ n ω = (ω ∩ R n) \ ⋃ m < n, sup m (Φ n ω)`
  have hfwd : ∀ n ω, (ω ∩ R n) \ (⋃ m < n, sup m (Φ n ω)) = Φ n ω := by
    intro n
    induction n with
    | zero => intro ω; simp [h0]
    | succ n ih =>
      intro ω
      have hSn : (⋃ m < n, sup m (Φ (n + 1) ω)) = ⋃ m < n, sup m (Φ n ω) := by
        cases n with
        | zero => simp
        | succ k =>
          refine hS k _ _ ?_
          rw [← hΦR (k + 1) ω, inter_assoc, inter_eq_right.2 (hR k.le_succ)]
      have hsn : sup n (Φ (n + 1) ω) = sup n (Φ n ω) := by
        rw [← hsupR n (Φ (n + 1) ω), hΦR]
      rw [hsucc_union, hSn, hsn, hsucc]
      have h1 := hSsub n (Φ n ω)
      have h2 := hsup n (Φ n ω)
      have h3 : R n ⊆ R (n + 1) := hR n.le_succ
      have key := ih ω
      generalize Φ n ω = A at h1 h2 key ⊢
      ext i
      have hk := Set.ext_iff.1 key i
      simp only [mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, exists_prop] at h1 h2 hk ⊢
      constructor
      · rintro ⟨⟨hω, hR1⟩, hn⟩
        by_cases hi : i ∈ R n
        · exact Or.inl (hk.1 ⟨⟨hω, hi⟩, fun h => hn (Or.inl h)⟩)
        · exact Or.inr ⟨⟨hω, hR1, hi⟩, fun h => hn (Or.inr h)⟩
      · rintro (hiA | ⟨⟨hω, hR1, hi⟩, hn⟩)
        · obtain ⟨⟨hω, hi⟩, hn⟩ := hk.2 hiA
          refine ⟨⟨hω, h3 hi⟩, ?_⟩
          rintro (h | h)
          · exact hn h
          · exact (h2 h).2 hi
        · refine ⟨⟨hω, hR1⟩, ?_⟩
          rintro (h | h)
          · exact hi (h1 (let ⟨m, hm, hi⟩ := h; mem_iUnion₂.2 ⟨m, hm, hi⟩))
          · exact hn h
  constructor
  · rintro rfl
    exact hfwd n ω
  · -- the backward direction, by induction on `n` with `ζ` generalised
    induction n generalizing ζ with
    | zero => intro h; simpa [h0] using h
    | succ n ih =>
      intro h
      have hSn : (⋃ m < n, sup m (ζ ∩ R n)) = ⋃ m < n, sup m ζ := by
        cases n with
        | zero => simp
        | succ k =>
          refine hS k _ _ ?_
          rw [inter_assoc, inter_eq_right.2 (hR k.le_succ)]
      have h1 := hSsub n ζ
      have h2 := hsup n ζ
      have h' : (ω ∩ R (n + 1)) \ ((⋃ m < n, sup m ζ) ∪ sup n ζ) = ζ := by
        rw [← hsucc_union]; exact h
      have hn : Φ n ω = ζ ∩ R n := by
        refine ih (ζ ∩ R n) ?_
        rw [hSn]
        ext i
        have hk := Set.ext_iff.1 h' i
        simp only [mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, exists_prop] at h1 h2 hk ⊢
        constructor
        · rintro ⟨⟨hω, hi⟩, hn⟩
          exact ⟨hk.1 ⟨⟨hω, hR n.le_succ hi⟩, fun h => h.elim hn fun h' => (h2 h').2 hi⟩, hi⟩
        · rintro ⟨hiζ, hi⟩
          obtain ⟨⟨hω, -⟩, hn⟩ := hk.2 hiζ
          exact ⟨⟨hω, hi⟩, fun h => hn (Or.inl h)⟩
      rw [hsucc, hn, hsupR]
      ext i
      have hk := Set.ext_iff.1 h' i
      simp only [mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, exists_prop] at h1 h2 hk ⊢
      constructor
      · rintro (⟨hi, -⟩ | ⟨⟨hω, hR1, hiR⟩, hs⟩)
        · exact hi
        · exact hk.1 ⟨⟨hω, hR1⟩, fun h => h.elim (fun h =>
            hiR (h1 (let ⟨m, hm, hi⟩ := h; mem_iUnion₂.2 ⟨m, hm, hi⟩))) hs⟩
      · intro hi
        obtain ⟨⟨hω, hR1⟩, hn⟩ := hk.2 hi
        by_cases hiR : i ∈ R n
        · exact Or.inl ⟨hi, hiR⟩
        · exact Or.inr ⟨⟨hω, hR1, hiR⟩, fun h => hn (Or.inr h)⟩

/-- **Levelled suppression keeps the product law.** For the levelled suppression of
`levelSuppressed_eq_iff`, with the last region `R n` the whole finite index set, integrating a
function of the smaller configuration over the event that every suppressed coordinate is closed
equals weighting it by the probability that its suppressed set is closed. -/
theorem lintegral_indicator_disjoint_levelSuppressed [Finite ι] (p : ι → unitInterval)
    {R : ℕ → Set ι} (hR : Monotone R) (sup : ℕ → Set ι → Set ι)
    (hsup : ∀ m ζ, sup m ζ ⊆ R (m + 1) \ R m) (hsupR : ∀ m ζ, sup m (ζ ∩ R m) = sup m ζ)
    (Φ : ℕ → Set ι → Set ι) (h0 : ∀ ω, Φ 0 ω = ω ∩ R 0)
    (hsucc : ∀ m ω, Φ (m + 1) ω = Φ m ω ∪ ((ω ∩ (R (m + 1) \ R m)) \ sup m (Φ m ω)))
    {n : ℕ} (hRn : R n = univ) (H : Set ι → ℝ≥0∞) :
    ∫⁻ ω, {ω | Disjoint ω (⋃ m < n, sup m (Φ n ω))}.indicator (fun ω => H (Φ n ω)) ω
        ∂prodBernoulli p =
      ∫⁻ ω, H (Φ n ω) * prodBernoulli p {η | Disjoint η (⋃ m < n, sup m (Φ n ω))}
        ∂prodBernoulli p :=
  lintegral_indicator_disjoint_suppressed p (Φ n) (fun ζ => ⋃ m < n, sup m ζ)
    (fun ω ζ => by
      rw [levelSuppressed_eq_iff hR sup hsup hsupR Φ h0 hsucc n ω ζ, hRn, inter_univ]) H

end PercLib.Probability
