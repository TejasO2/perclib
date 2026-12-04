/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-11-21 (lower bound) and 2026-12-04 (upper bound). No upstream proof is
copied.
Mathematical reference: H. Duminil-Copin, Introduction to Bernoulli percolation, lecture notes,
7 October 2018, Section 4, Corollary 4.7 (circuits in annuli and the one-arm bounds, pp. 23-24).
The lower bound follows the proof in the PercLib wiki article critical-exponents, section "Three
points at two scales". The upper bound uses the comparison of connections across an annulus of
D. Basu and A. Sapozhnikov, Kesten's incipient infinite cluster and quasi-multiplicativity of
crossing probabilities, Electron. Commun. Probab. 22 (2017), arXiv:1603.06884v2, equation (1.2).
-/
module

public import PercLib.Models.Planar.Arms.ConnectionComparison
public import PercLib.Models.Planar.Arms.TwoPoint

/-!
# The three-point function at two scales at the self-dual point of `ℤ²`

At the self-dual point, where every nearest-neighbour edge of `ℤ²` is open with probability
`1/2`, the probability `t(a, b, c)` that three points lie in one open cluster, the event
`conn a b ∩ conn a c`, is comparable at two scales (the two-scale comparison of wiki tag K8A1,
"Three points at two scales"): with `s = ‖a - b‖∞` and `R = ‖a - c‖∞` there are `c₃, C₃ > 0`
such that `c₃ π(s) π(R)² ≤ t(a, b, c) ≤ C₃ π(s) π(R)²`. Here `π(r)` is the probability of
`armEvent 0 r` of `Arms/Defs.lean`, and `‖a - b‖∞` is written
`max (a 0 - b 0).natAbs (a 1 - b 1).natAbs`. The lower bound needs `a ≠ b` and `s ≤ R`, and no
hypothesis off the edges of `ℤ²`. The upper bound needs `s ≤ R`, `s ≤ ‖b - c‖∞` and that no pair
other than the edges of `ℤ²` is ever open, but not `a ≠ b`.

* **The construction** (`law_armEvent_mul_law_fourStrip_le_law_conn_inter_conn`). Arms of radius
  `8s` at `b` and `8R` at `a` and at `c`, and the four-strip events of the annuli
  `2s ≤ ‖· - a‖∞ ≤ 4s` and `2R ≤ ‖· - a‖∞ ≤ 4R`. The first four-strip event joins `a` to `b`
  and the second joins `a` to `c` (`inter_edgeSet_mem_localConn_of_mem_fourStrip_of_mem_armEvent`,
  `Arms/TwoPoint.lean`). The five events are increasing, so Harris's inequality
  (`prodBernoulli_harris`, tag X5SS) bounds `t(a, b, c)` below by the product of their
  probabilities; the arms at `a`, `b`, `c` have the probabilities of arms at the origin
  (`law_armEvent_eq_law_armEvent_zero`).
* **The lower bound** (`exists_le_law_conn_inter_conn`). The circuit bound
  (`exists_pos_le_law_fourStrip`, `c₀`) and three doublings at each arm scale
  (`exists_pos_mul_law_armEvent_le_eight_mul`: `π(8r) ≥ c³ π(r)`, with `c` the doubling constant
  of XB1U) give `t(a, b, c) ≥ c₀² π(8s) π(8R)² ≥ c₀² c⁹ π(s) π(R)²`.
* **The upper bound** (`exists_law_conn_inter_conn_le`). The proof is planar, by disjoint boxes
  and the annulus comparison of `Arms/ConnectionComparison.lean`; it is not the wiki's proof,
  which applies the three-point product inequality of tag 87RB. A connection forces arms in
  disjoint boxes, whose events are independent (`law_inter_of_determined_internalPairs`). With
  `m = ⌊s/3⌋`:
  - if `s ≤ 2`, drop `b`: `t ≤ P(a ↔ c) ≤ π(⌊R/3⌋)²` (`law_conn_le_law_armEvent_sq`), and
    `π(s) ≥ π(2) ≥ 1/4`;
  - if `3 ≤ s` and `R ≤ 8s + 2`, the boxes `B_m(a)`, `B_m(b)`, `B_m(c)` are pairwise disjoint,
    so `t ≤ π(m)³` (`law_conn_inter_conn_le_law_armEvent_pow_three`);
  - if `3 ≤ s` and `R ≥ 8s + 3`, put `L = ⌊(R - 1)/2⌋`. A connection forces arms of radius `m`
    at `a` and at `b`, inside `B_{2s-1}(a)`, an arm of radius `L` at `c`, outside `B_L(a)`, and
    a crossing `F` of the annulus `2s ≤ ‖· - a‖∞ ≤ L`, so `t ≤ π(m)² π(L) P(F)`
    (`law_conn_inter_conn_le_law_armEvent_mul_law_setOf_localConn`). The annulus comparison
    (`exists_pos_mul_le_law_setOf_localConn`, Basu–Sapozhnikov (1.2)) from `a` to `∂B_L(a)` gives
    `c π(2s) P(F) ≤ π(L)` (`exists_pos_mul_law_armEvent_mul_law_setOf_localConn_le`).

  In each case `π(r') ≤ c⁻⁶ π(r)` whenever `r ≤ 64 r'` (six doublings) compares the radii with
  `s` and `R`.
* **Both bounds** (`exists_law_conn_inter_conn_comparable`).

In K8A1 the three points are distinct and labelled so that `s` is the smallest and `R` the
largest pair distance; then `a ≠ b`, `s ≤ R` and `s ≤ ‖b - c‖∞`, so
`exists_law_conn_inter_conn_comparable` is the two-scale comparison of K8A1. The case `s = R`
needs nothing special. The ratio bound `t / √(τ(a, b) τ(a, c) τ(b, c)) ≤ 2√2` of K8A1 still
rests on the three-point product inequality of tag 87RB, which this library does not prove.

## Main results

* `PercLib.Models.Planar.exists_law_conn_inter_conn_comparable`
* `PercLib.Models.Planar.exists_le_law_conn_inter_conn`
* `PercLib.Models.Planar.exists_law_conn_inter_conn_le`
* `PercLib.Models.Planar.law_armEvent_mul_law_fourStrip_le_law_conn_inter_conn`
* `PercLib.Models.Planar.law_conn_le_law_armEvent_sq`
* `PercLib.Models.Planar.law_conn_inter_conn_le_law_armEvent_pow_three`
* `PercLib.Models.Planar.law_conn_inter_conn_le_law_armEvent_mul_law_setOf_localConn`
* `PercLib.Models.Planar.exists_pos_mul_law_armEvent_mul_law_setOf_localConn_le`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace PercLib.Models.Planar

/-- **Three points joined through two circuits.** If the profile is constant on the edges of
`ℤ²`, `‖a - b‖∞ ≤ 2n`, `‖a - c‖∞ ≤ 2N` and `n ≤ N`, then the probability that `a`, `b`, `c` lie
in one open cluster is at least `π(8n) π(8N)² P(fourStrip a n) P(fourStrip a N)`: arms of radius
`8n` at `b` and `8N` at `a` and `c`, and the two four-strip events around `a`, join the three
points, and Harris's inequality applies to these five increasing events. -/
theorem law_armEvent_mul_law_fourStrip_le_law_conn_inter_conn
    {q : Sym2 (LatticeSite 2) → unitInterval} {p : ℝ}
    (hq : ∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = p) {a b c : LatticeSite 2} {n N : ℕ}
    (hb : max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ 2 * n)
    (hc : max (a 0 - c 0).natAbs (a 1 - c 1).natAbs ≤ 2 * N) (hnN : n ≤ N) :
    law q (armEvent 0 (8 * n)) * law q (armEvent 0 (8 * N)) ^ 2 * law q (fourStrip a n) *
        law q (fourStrip a N) ≤ law q (conn a b ∩ conn a c) := by
  -- the box memberships for the two circuits
  have hbox : ∀ (v : LatticeSite 2) (k : ℕ), max (a 0 - v 0).natAbs (a 1 - v 1).natAbs ≤ 2 * k →
      v ∈ Icc (a - ((2 * k : ℕ) : LatticeSite 2)) (a + ((2 * k : ℕ) : LatticeSite 2)) := by
    intro v k hv
    rw [mem_Icc_two_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
    omega
  have haa : ∀ k : ℕ, max (a 0 - a 0).natAbs (a 1 - a 1).natAbs ≤ 2 * k := fun k => by
    simp
  set A₁ := armEvent b (8 * n) with hA₁
  set A₂ := armEvent a (8 * N) with hA₂
  set A₃ := armEvent c (8 * N) with hA₃
  set A₄ := fourStrip a n with hA₄
  set A₅ := fourStrip a N with hA₅
  have hsub : A₁ ∩ A₂ ∩ A₃ ∩ A₄ ∩ A₅ ⊆ conn a b ∩ conn a c := by
    rintro ω ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    refine ⟨conn_mono inter_subset_left (localConn_subset_conn _ _ _
      (inter_edgeSet_mem_localConn_of_mem_fourStrip_of_mem_armEvent h₄ (hbox a n (haa n))
        (hbox b n hb) (by omega) (by omega) h₂ h₁)), conn_mono inter_subset_left
      (localConn_subset_conn _ _ _ (inter_edgeSet_mem_localConn_of_mem_fourStrip_of_mem_armEvent
        h₅ (hbox a N (haa N)) (hbox c N hc) (by omega) (by omega) h₂ h₃))⟩
  have hu₁ : IsUpperSet A₁ := isUpperSet_armEvent _ _
  have hu₂ : IsUpperSet A₂ := isUpperSet_armEvent _ _
  have hu₃ : IsUpperSet A₃ := isUpperSet_armEvent _ _
  have hu₄ : IsUpperSet A₄ := isUpperSet_fourStrip _ _
  have hu₅ : IsUpperSet A₅ := isUpperSet_fourStrip _ _
  have hm₁ : MeasurableSet A₁ := measurableSet_armEvent _ _
  have hm₂ : MeasurableSet A₂ := measurableSet_armEvent _ _
  have hm₃ : MeasurableSet A₃ := measurableSet_armEvent _ _
  have hm₄ : MeasurableSet A₄ := measurableSet_fourStrip _ _
  have hm₅ : MeasurableSet A₅ := measurableSet_fourStrip _ _
  calc law q (armEvent 0 (8 * n)) * law q (armEvent 0 (8 * N)) ^ 2 * law q A₄ * law q A₅
      = law q A₁ * law q A₂ * law q A₃ * law q A₄ * law q A₅ := by
        rw [hA₁, hA₂, hA₃, law_armEvent_eq_law_armEvent_zero hq b,
          law_armEvent_eq_law_armEvent_zero hq a, law_armEvent_eq_law_armEvent_zero hq c]
        ring
    _ ≤ law q (A₁ ∩ A₂) * law q A₃ * law q A₄ * law q A₅ := by
        gcongr
        exact prodBernoulli_harris q hu₁ hu₂ hm₁ hm₂
    _ ≤ law q (A₁ ∩ A₂ ∩ A₃) * law q A₄ * law q A₅ := by
        gcongr
        exact prodBernoulli_harris q (hu₁.inter hu₂) hu₃ (hm₁.inter hm₂) hm₃
    _ ≤ law q (A₁ ∩ A₂ ∩ A₃ ∩ A₄) * law q A₅ := by
        gcongr
        exact prodBernoulli_harris q ((hu₁.inter hu₂).inter hu₃) hu₄
          ((hm₁.inter hm₂).inter hm₃) hm₄
    _ ≤ law q (A₁ ∩ A₂ ∩ A₃ ∩ A₄ ∩ A₅) :=
        prodBernoulli_harris q (((hu₁.inter hu₂).inter hu₃).inter hu₄) hu₅
          (((hm₁.inter hm₂).inter hm₃).inter hm₄) hm₅
    _ ≤ law q (conn a b ∩ conn a c) := measure_mono hsub

/-- **T7: the three-point lower bound** (the lower half of tag K8A1). At the self-dual point of
`ℤ²` there is `c₃ > 0` such that, for all points `a ≠ b` and `c` with `s = ‖a - b‖∞` at most
`R = ‖a - c‖∞`, the probability that `a`, `b`, `c` lie in one open cluster is at least
`c₃ π(s) π(R)²`, whatever the profile off the edges of `ℤ²`. -/
theorem exists_le_law_conn_inter_conn :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ a b c : LatticeSite 2, a ≠ b →
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ max (a 0 - c 0).natAbs (a 1 - c 1).natAbs →
        c₃ * (law q).real (armEvent 0 (max (a 0 - b 0).natAbs (a 1 - b 1).natAbs)) *
            (law q).real (armEvent 0 (max (a 0 - c 0).natAbs (a 1 - c 1).natAbs)) ^ 2 ≤
          (law q).real (conn a b ∩ conn a c) := by
  obtain ⟨c₀, hc₀, hc₀q⟩ := exists_pos_le_law_fourStrip
  obtain ⟨κ, hκ, hκq⟩ := exists_pos_mul_law_armEvent_le_eight_mul
  have hc₀' : min c₀ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set c₁ := (min c₀ 1).toReal with hc₁_def
  have hc₁ : 0 < c₁ := ENNReal.toReal_pos (lt_min hc₀ one_pos).ne' hc₀'
  refine ⟨c₁ ^ 2 * κ ^ 3, by positivity, fun q hq a b c hab hsR => ?_⟩
  set s := max (a 0 - b 0).natAbs (a 1 - b 1).natAbs with hs
  set R := max (a 0 - c 0).natAbs (a 1 - c 1).natAbs with hR
  have hs1 : 1 ≤ s := by
    by_contra h
    exact hab (funext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩))
  have hR1 : 1 ≤ R := hs1.trans hsR
  have hE : law q (armEvent 0 (8 * s)) * law q (armEvent 0 (8 * R)) ^ 2 * min c₀ 1 * min c₀ 1 ≤
      law q (conn a b ∩ conn a c) :=
    (mul_le_mul' (mul_le_mul' le_rfl ((min_le_left _ _).trans (hc₀q q hq a s hs1)))
      ((min_le_left _ _).trans (hc₀q q hq a R hR1))).trans
      (law_armEvent_mul_law_fourStrip_le_law_conn_inter_conn hq (n := s) (N := R)
        (by omega) (by omega) hsR)
  have hE' : (law q).real (armEvent 0 (8 * s)) * (law q).real (armEvent 0 (8 * R)) ^ 2 * c₁ * c₁ ≤
      (law q).real (conn a b ∩ conn a c) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hE
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at h
    exact h
  calc c₁ ^ 2 * κ ^ 3 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 =
        c₁ * c₁ * (κ * (law q).real (armEvent 0 s)) * (κ * (law q).real (armEvent 0 R)) ^ 2 := by
        ring
    _ ≤ c₁ * c₁ * (law q).real (armEvent 0 (8 * s)) * (law q).real (armEvent 0 (8 * R)) ^ 2 := by
        gcongr
        · exact hκq q hq s
        · exact hκq q hq R
    _ = (law q).real (armEvent 0 (8 * s)) * (law q).real (armEvent 0 (8 * R)) ^ 2 * c₁ * c₁ := by
        ring
    _ ≤ (law q).real (conn a b ∩ conn a c) := hE'

/-! ### The upper bound -/

/-- **A connection forces two arms, at any two points.** If the profile is constant on the edges
of `ℤ^d` and vanishes off them, and `2m < |x i - y i|` for some coordinate `i`, then
`P(x ↔ y) ≤ π(m)²`: an open path from `x` to `y` gives an arm of radius `m` at each end, in the
disjoint boxes `B_m(x)` and `B_m(y)`. -/
theorem law_conn_le_law_armEvent_sq {d : ℕ} {q : Sym2 (LatticeSite d) → unitInterval} {p : ℝ}
    (hq : ∀ e ∈ (zdGraph d).edgeSet, (q e : ℝ) = p) (hq0 : ∀ e ∉ (zdGraph d).edgeSet, q e = 0)
    {x y : LatticeSite d} {m : ℕ} (hm : ∃ i, 2 * m < (x i - y i).natAbs) :
    law q (conn x y) ≤ law q (armEvent 0 m) ^ 2 := by
  obtain ⟨i, hi⟩ := hm
  have hdisj : Disjoint (Icc (x - m) (x + m)) (Icc (y - m) (y + m)) := by
    rw [Set.disjoint_left]
    intro v hv hvy
    simp only [mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv hvy
    have h₁ := hv.1 i
    have h₂ := hv.2 i
    have h₃ := hvy.1 i
    have h₄ := hvy.2 i
    omega
  have hsub : (conn x y : Set (Config (LatticeSite d))) ≤ᵐ[law q]
      armEvent x m ∩ armEvent y m := by
    filter_upwards [ae_config_subset_host (zdGraph d) q hq0] with ω hωL hω
    refine mem_armEvent_inter_armEvent_of_mem_conn (fun hy => ?_) ?_
    · simp only [mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.natCast_apply,
        Pi.one_apply] at hy
      have h₁ := hy.1 i
      have h₂ := hy.2 i
      omega
    · rw [inter_eq_left.2 hωL]
      exact hω
  calc law q (conn x y) ≤ law q (armEvent x m ∩ armEvent y m) := measure_mono_ae hsub
    _ = law q (armEvent x m) * law q (armEvent y m) :=
        law_inter_of_determined_internalPairs q hdisj (measurableSet_armEvent _ _)
          (measurableSet_armEvent _ _) (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
    _ = law q (armEvent 0 m) ^ 2 := by
        rw [law_armEvent_eq_law_armEvent_zero hq x m, law_armEvent_eq_law_armEvent_zero hq y m,
          sq]

/-- **Three far points force three arms.** If the profile is constant on the edges of `ℤ^d` and
vanishes off them, and any two of the points `a`, `b`, `c` differ by more than `2m` in some
coordinate, then `P(a ↔ b, a ↔ c) ≤ π(m)³`: the three points have arms of radius `m` in the
pairwise disjoint boxes `B_m(a)`, `B_m(b)` and `B_m(c)`. -/
theorem law_conn_inter_conn_le_law_armEvent_pow_three {d : ℕ}
    {q : Sym2 (LatticeSite d) → unitInterval} {p : ℝ}
    (hq : ∀ e ∈ (zdGraph d).edgeSet, (q e : ℝ) = p) (hq0 : ∀ e ∉ (zdGraph d).edgeSet, q e = 0)
    {a b c : LatticeSite d} {m : ℕ} (hab : ∃ i, 2 * m < (a i - b i).natAbs)
    (hac : ∃ i, 2 * m < (a i - c i).natAbs) (hbc : ∃ i, 2 * m < (b i - c i).natAbs) :
    law q (conn a b ∩ conn a c) ≤ law q (armEvent 0 m) ^ 3 := by
  have hdisj : ∀ x y : LatticeSite d, (∃ i, 2 * m < (x i - y i).natAbs) →
      Disjoint (Icc (x - m) (x + m)) (Icc (y - m) (y + m)) := by
    rintro x y ⟨i, hi⟩
    rw [Set.disjoint_left]
    intro v hv hvy
    simp only [mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv hvy
    have h₁ := hv.1 i
    have h₂ := hv.2 i
    have h₃ := hvy.1 i
    have h₄ := hvy.2 i
    omega
  have hout : ∀ x y : LatticeSite d, (∃ i, 2 * m < (x i - y i).natAbs) →
      y ∉ Icc (x - m + 1) (x + m - 1) ∧ x ∉ Icc (y - m + 1) (y + m - 1) := by
    rintro x y ⟨i, hi⟩
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · simp only [mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.natCast_apply,
        Pi.one_apply] at hv
      have h₁ := hv.1 i
      have h₂ := hv.2 i
      omega
    · simp only [mem_Icc, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.natCast_apply,
        Pi.one_apply] at hv
      have h₁ := hv.1 i
      have h₂ := hv.2 i
      omega
  have hsub : (conn a b ∩ conn a c : Set (Config (LatticeSite d))) ≤ᵐ[law q]
      armEvent a m ∩ armEvent b m ∩ armEvent c m := by
    filter_upwards [ae_config_subset_host (zdGraph d) q hq0] with ω hωL hω
    have h₁ : ω ∩ (zdGraph d).edgeSet ∈ conn a b := by
      rw [inter_eq_left.2 hωL]
      exact hω.1
    have h₂ : ω ∩ (zdGraph d).edgeSet ∈ conn c a := by
      rw [inter_eq_left.2 hωL, conn_symm]
      exact hω.2
    exact ⟨mem_armEvent_inter_armEvent_of_mem_conn (hout a b hab).1 h₁,
      mem_armEvent_of_mem_conn (hout a c hac).2 h₂⟩
  have hm : ∀ x : LatticeSite d, MeasurableSet (armEvent x m) := fun x =>
    measurableSet_armEvent x m
  calc law q (conn a b ∩ conn a c) ≤ law q (armEvent a m ∩ armEvent b m ∩ armEvent c m) :=
        measure_mono_ae hsub
    _ = law q (armEvent a m ∩ armEvent b m) * law q (armEvent c m) :=
        law_inter_of_determined_internalPairs q
          (disjoint_union_left.2 ⟨hdisj a c hac, hdisj b c hbc⟩) ((hm a).inter (hm b)) (hm c)
          (fun ω ω' h => and_congr (mem_armEvent_iff_of_inter_eq subset_union_left h)
            (mem_armEvent_iff_of_inter_eq subset_union_right h))
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
    _ = law q (armEvent a m) * law q (armEvent b m) * law q (armEvent c m) := by
        rw [law_inter_of_determined_internalPairs q (hdisj a b hab) (hm a) (hm b)
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)]
    _ = law q (armEvent 0 m) ^ 3 := by
        rw [law_armEvent_eq_law_armEvent_zero hq a m, law_armEvent_eq_law_armEvent_zero hq b m,
          law_armEvent_eq_law_armEvent_zero hq c m]
        ring

/-- **Three points at two scales force four events in disjoint domains.** If the profile is
constant on the edges of `ℤ²` and vanishes off them, `2m < ‖a - b‖∞`, `m + ‖a - b‖∞ < 2n`,
`2n ≤ L` and `L + M < ‖a - c‖∞`, then `P(a ↔ b, a ↔ c) ≤ π(m)² π(M) P(F)`, where `F` is the event
that `∂B_L(a)` and `∂B_{2n}(a)` are joined inside the annulus `B_L(a) \ B_{2n-1}(a)`. A
connection gives arms of radius `m` at `a` and at `b`, inside `B_{2n-1}(a)`, an arm of radius `M`
at `c`, outside `B_L(a)`, and the crossing `F`: the path from `a` to `c` up to its first visit
to `∂B_L(a)`, read backwards up to its first visit to `∂B_{2n}(a)`. -/
theorem law_conn_inter_conn_le_law_armEvent_mul_law_setOf_localConn
    {q : Sym2 (LatticeSite 2) → unitInterval} {p : ℝ}
    (hq : ∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = p) (hq0 : ∀ e ∉ (zdGraph 2).edgeSet, q e = 0)
    {a b c : LatticeSite 2} {m n L M : ℕ}
    (hm : 2 * m < max (a 0 - b 0).natAbs (a 1 - b 1).natAbs)
    (hn : m + max (a 0 - b 0).natAbs (a 1 - b 1).natAbs < 2 * n) (hL : 2 * n ≤ L)
    (hM : L + M < max (a 0 - c 0).natAbs (a 1 - c 1).natAbs) :
    law q (conn a b ∩ conn a c) ≤
      law q (armEvent 0 m) ^ 2 * law q (armEvent 0 M) *
        law q {ω | ∃ y ∈ boxBoundary (a - (L : LatticeSite 2)) (a + L),
          ∃ w ∈ boxBoundary (a - ((2 * n : ℕ) : LatticeSite 2))
            (a + ((2 * n : ℕ) : LatticeSite 2)),
          ω ∩ (zdGraph 2).edgeSet ∈ localConn (Icc (a - (L : LatticeSite 2)) (a + L) \
            Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1))
            y w} := by
  set F := {ω : Config (LatticeSite 2) | ∃ y ∈ boxBoundary (a - (L : LatticeSite 2)) (a + L),
    ∃ w ∈ boxBoundary (a - ((2 * n : ℕ) : LatticeSite 2)) (a + ((2 * n : ℕ) : LatticeSite 2)),
    ω ∩ (zdGraph 2).edgeSet ∈ localConn (Icc (a - (L : LatticeSite 2)) (a + L) \
      Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1)) y w}
    with hF
  -- the boxes
  have hBa : Icc (a - (m : LatticeSite 2)) (a + m) ⊆
      Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1) := by
    intro v hv
    rw [mem_Icc_two_iff] at hv ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hv ⊢
    omega
  have hBb : Icc (b - (m : LatticeSite 2)) (b + m) ⊆
      Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1) := by
    intro v hv
    rw [mem_Icc_two_iff] at hv ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hv ⊢
    omega
  have hBL : Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1) ⊆
      Icc (a - (L : LatticeSite 2)) (a + L) := by
    intro v hv
    rw [mem_Icc_two_iff] at hv ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hv ⊢
    omega
  have hab : Disjoint (Icc (a - (m : LatticeSite 2)) (a + m))
      (Icc (b - (m : LatticeSite 2)) (b + m)) := by
    rw [Set.disjoint_left]
    intro v hv hv'
    rw [mem_Icc_two_iff] at hv hv'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv hv'
    omega
  have hLc : Disjoint (Icc (a - (L : LatticeSite 2)) (a + L))
      (Icc (c - (M : LatticeSite 2)) (c + M)) := by
    rw [Set.disjoint_left]
    intro v hv hv'
    rw [mem_Icc_two_iff] at hv hv'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv hv'
    omega
  have hin : Disjoint
      (Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1))
      (Icc (a - (L : LatticeSite 2)) (a + L) \
        Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1)) :=
    disjoint_sdiff_right
  have hout : ∀ (x y : LatticeSite 2) (r : ℕ),
      r ≤ max (x 0 - y 0).natAbs (x 1 - y 1).natAbs →
        y ∉ Icc (x - (r : LatticeSite 2) + 1) (x + r - 1) := by
    intro x y r hr hy
    rw [mem_Icc_two_iff] at hy
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hy
    omega
  -- a connection forces the four events
  have hsub : (conn a b ∩ conn a c : Set (Config (LatticeSite 2))) ≤ᵐ[law q]
      armEvent a m ∩ armEvent b m ∩ F ∩ armEvent c M := by
    filter_upwards [ae_config_subset_host (zdGraph 2) q hq0] with ω hωL hω
    have hω' : ω ∩ (zdGraph 2).edgeSet = ω := inter_eq_left.2 hωL
    have h₁ : ω ∩ (zdGraph 2).edgeSet ∈ conn a b := by
      rw [hω']
      exact hω.1
    have h₂ : ω ∩ (zdGraph 2).edgeSet ∈ conn b a := by
      rw [hω', conn_symm]
      exact hω.1
    have h₃ : ω ∩ (zdGraph 2).edgeSet ∈ conn c a := by
      rw [hω', conn_symm]
      exact hω.2
    have h₄ : ω ∩ (zdGraph 2).edgeSet ∈ localConn univ a c := by
      rw [localConn_univ, hω']
      exact hω.2
    -- the path from `a` to `c` up to its first visit to `∂B_L(a)`
    obtain ⟨y, hy, hay⟩ := exists_mem_boxBoundary_mem_localConn_inter (z := a) (r := L)
      (by
        rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
        omega)
      (hout a c L (by omega)) h₄
    rw [univ_inter, localConn_comm] at hay
    -- read backwards, up to its first visit to `∂B_{2n}(a)`
    obtain ⟨w, hw, hyw⟩ := exists_mem_boxBoundary_mem_localConn_diff (z := a) (r := 2 * n)
      (by
        rw [mem_boxBoundary_two_iff] at hy
        rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hy ⊢
        omega)
      (by
        rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
        omega) hay
    exact ⟨⟨⟨mem_armEvent_of_mem_conn (hout a b m (by omega)) h₁,
      mem_armEvent_of_mem_conn (hout b a m (by omega)) h₂⟩, ⟨y, hy, w, hw, hyw⟩⟩,
      mem_armEvent_of_mem_conn (hout c a M (by omega)) h₃⟩
  -- the four events are independent
  have hAm : ∀ (x : LatticeSite 2) (r : ℕ), MeasurableSet (armEvent x r) := measurableSet_armEvent
  have hFm : MeasurableSet F := measurableSet_setOf_exists_inter_mem_localConn _ _ _ _
  have hFdet : ∀ {T : Set (LatticeSite 2)}, Icc (a - (L : LatticeSite 2)) (a + L) \
      Icc (a - ((2 * n : ℕ) : LatticeSite 2) + 1) (a + ((2 * n : ℕ) : LatticeSite 2) - 1) ⊆ T →
      ∀ ω ω' : Config (LatticeSite 2),
        ω ∩ {e | ∀ v ∈ e, v ∈ T} = ω' ∩ {e | ∀ v ∈ e, v ∈ T} → (ω ∈ F ↔ ω' ∈ F) := by
    intro T hT ω ω' h
    simp only [hF, mem_ofPred_eq, inter_mem_localConn_iff_of_inter_eq hT (zdGraph 2).edgeSet h]
  calc law q (conn a b ∩ conn a c) ≤ law q (armEvent a m ∩ armEvent b m ∩ F ∩ armEvent c M) :=
        measure_mono_ae hsub
    _ = law q (armEvent a m ∩ armEvent b m ∩ F) * law q (armEvent c M) :=
        law_inter_of_determined_internalPairs q hLc (((hAm a m).inter (hAm b m)).inter hFm)
          (hAm c M)
          (fun ω ω' h => and_congr (and_congr (mem_armEvent_iff_of_inter_eq (hBa.trans hBL) h)
            (mem_armEvent_iff_of_inter_eq (hBb.trans hBL) h)) (hFdet sdiff_subset ω ω' h))
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
    _ = law q (armEvent a m ∩ armEvent b m) * law q F * law q (armEvent c M) := by
        rw [law_inter_of_determined_internalPairs q hin ((hAm a m).inter (hAm b m)) hFm
          (fun ω ω' h => and_congr (mem_armEvent_iff_of_inter_eq hBa h)
            (mem_armEvent_iff_of_inter_eq hBb h)) (hFdet subset_rfl)]
    _ = law q (armEvent a m) * law q (armEvent b m) * law q F * law q (armEvent c M) := by
        rw [law_inter_of_determined_internalPairs q hab (hAm a m) (hAm b m)
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)
          (fun ω ω' h => mem_armEvent_iff_of_inter_eq subset_rfl h)]
    _ = law q (armEvent 0 m) ^ 2 * law q (armEvent 0 M) * law q F := by
        rw [law_armEvent_eq_law_armEvent_zero hq a m, law_armEvent_eq_law_armEvent_zero hq b m,
          law_armEvent_eq_law_armEvent_zero hq c M]
        ring

/-- **An arm and an annulus crossing make a longer arm.** There is `c > 0` such that at the
self-dual point, for every centre `a`, every `n ≥ 1`, every `L > 4n` and every set `D`, the
probability `P(F)` that `∂B_L(a)` and `∂B_{2n}(a)` are joined inside `D` satisfies
`c π(2n) P(F) ≤ π(L)`. This is the annulus comparison (`exists_pos_mul_le_law_setOf_localConn`)
at scale `n` from `{a}` to `∂B_L(a)`: an arm of radius `2n` gives `a ↔ ∂B_{2n}(a)`, and
`a ↔ ∂B_L(a)` is an arm of radius `L`. -/
theorem exists_pos_mul_law_armEvent_mul_law_setOf_localConn_le :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (a : LatticeSite 2) (n L : ℕ) (D : Set (LatticeSite 2)), 1 ≤ n → 4 * n < L →
        c * (law q).real (armEvent 0 (2 * n)) *
            (law q).real {ω | ∃ y ∈ boxBoundary (a - (L : LatticeSite 2)) (a + L),
              ∃ w ∈ boxBoundary (a - ((2 * n : ℕ) : LatticeSite 2))
                (a + ((2 * n : ℕ) : LatticeSite 2)),
              ω ∩ (zdGraph 2).edgeSet ∈ localConn D y w} ≤
          (law q).real (armEvent 0 L) := by
  obtain ⟨cA, hcA, hcAq⟩ := exists_pos_mul_le_law_setOf_localConn
  have hcA' : min cA 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min cA 1).toReal, ENNReal.toReal_pos (lt_min hcA one_pos).ne' hcA',
    fun q hq a n L D hn hL => ?_⟩
  set FD := {ω : Config (LatticeSite 2) | ∃ y ∈ boxBoundary (a - (L : LatticeSite 2)) (a + L),
    ∃ w ∈ boxBoundary (a - ((2 * n : ℕ) : LatticeSite 2)) (a + ((2 * n : ℕ) : LatticeSite 2)),
    ω ∩ (zdGraph 2).edgeSet ∈ localConn D y w} with hFD
  have h := hcAq q (fun e he => (hq e he).symm.le) a n hn {a}
    (boxBoundary (a - (L : LatticeSite 2)) (a + L)) univ (subset_univ _)
    (singleton_subset_iff.2 (by
      rw [mem_Icc_two_iff]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
      omega))
    (fun y hy hy' => by
      rw [mem_boxBoundary_two_iff] at hy
      rw [mem_Icc_two_iff] at hy'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hy hy'
      omega)
  have hE : min cA 1 * law q (armEvent a (2 * n)) * law q FD ≤ law q (armEvent a L) := by
    refine ((mul_le_mul' (mul_le_mul' (min_le_left _ _) (measure_mono ?_))
      (measure_mono ?_)).trans h).trans (measure_mono ?_)
    · -- an arm of radius `2n` joins `a` to `∂B_{2n}(a)`
      intro ω hω
      obtain ⟨v, hv, hav⟩ := mem_armEvent_iff_exists_mem_boxBoundary_conn.1 hω
      exact ⟨a, mem_singleton a, v, hv, by rwa [localConn_univ]⟩
    · -- a crossing inside `D` is a crossing
      rintro ω ⟨y, hy, w, hw, hyw⟩
      exact ⟨y, hy, w, hw, localConn_mono_set (subset_univ D) y w hyw⟩
    · -- a connection from `a` to `∂B_L(a)` is an arm of radius `L`
      rintro ω ⟨x, hx, y, hy, hxy⟩
      rw [mem_singleton_iff] at hx
      rw [hx, localConn_univ] at hxy
      exact mem_armEvent_iff_exists_mem_boxBoundary_conn.2 ⟨y, hy, hxy⟩
  rw [law_armEvent_eq_law_armEvent_zero hq a (2 * n), law_armEvent_eq_law_armEvent_zero hq a L]
    at hE
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) hE
  simp only [ENNReal.toReal_mul] at h'
  exact h'

/-- **The three-point upper bound** (the upper half of the two-scale comparison of tag K8A1,
proved without the product inequality 87RB). At the self-dual point of `ℤ²`, with no pair other
than the edges of `ℤ²` ever open, there is `C₃ > 0` such that for all points `a`, `b`, `c` with
`s = ‖a - b‖∞` at most `R = ‖a - c‖∞` and at most `‖b - c‖∞`, the probability that `a`, `b`, `c`
lie in one open cluster is at most `C₃ π(s) π(R)²`. -/
theorem exists_law_conn_inter_conn_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ a b c : LatticeSite 2,
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ max (a 0 - c 0).natAbs (a 1 - c 1).natAbs →
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ max (b 0 - c 0).natAbs (b 1 - c 1).natAbs →
        (law q).real (conn a b ∩ conn a c) ≤
          C₃ * (law q).real (armEvent 0 (max (a 0 - b 0).natAbs (a 1 - b 1).natAbs)) *
            (law q).real (armEvent 0 (max (a 0 - c 0).natAbs (a 1 - c 1).natAbs)) ^ 2 := by
  obtain ⟨κ, hκ, hκq⟩ := exists_pos_mul_law_armEvent_le_eight_mul
  obtain ⟨cA, hcA, hcAq⟩ := exists_pos_mul_law_armEvent_mul_law_setOf_localConn_le
  obtain ⟨δ, hδ, hδ1, hδκ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ κ ∧ δ ≤ cA :=
    ⟨min (min κ cA) 1, lt_min (lt_min hκ hcA) one_pos, min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  refine ⟨64 / δ ^ 9, by positivity, fun q hq hq0 a b c hsR hsbc => ?_⟩
  set s := max (a 0 - b 0).natAbs (a 1 - b 1).natAbs with hs
  set R := max (a 0 - c 0).natAbs (a 1 - c 1).natAbs with hR
  have ht0 : 0 ≤ (law q).real (conn a b ∩ conn a c) := measureReal_nonneg
  have ht1 : (law q).real (conn a b ∩ conn a c) ≤ 1 := measureReal_le_one
  -- six doublings: `δ² π(r') ≤ π(r)` whenever `r ≤ 64 r'`
  have hD : ∀ r r' : ℕ, r ≤ 64 * r' →
      δ ^ 2 * (law q).real (armEvent 0 r') ≤ (law q).real (armEvent 0 r) := by
    intro r r' hr
    calc δ ^ 2 * (law q).real (armEvent 0 r')
        ≤ κ ^ 2 * (law q).real (armEvent 0 r') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hδκ 2) measureReal_nonneg
      _ = κ * (κ * (law q).real (armEvent 0 r')) := by ring
      _ ≤ κ * (law q).real (armEvent 0 (8 * r')) :=
          mul_le_mul_of_nonneg_left (hκq q hq r') hκ.le
      _ ≤ (law q).real (armEvent 0 (8 * (8 * r'))) := hκq q hq (8 * r')
      _ ≤ (law q).real (armEvent 0 r) := measureReal_mono (armEvent_anti 0 (by omega))
  -- small radii: `π(r) ≥ π(2) ≥ 1/4`
  have hsmall : ∀ r : ℕ, r ≤ 2 → (2⁻¹ : ℝ) ^ 2 ≤ (law q).real (armEvent 0 r) := by
    intro r hr
    rw [measureReal_def]
    simpa using ENNReal.toReal_mono (measure_ne_top _ _)
      ((inv_two_pow_le_law_armEvent hq 2).trans (measure_mono (armEvent_anti 0 hr)))
  suffices key : δ ^ 9 * (law q).real (conn a b ∩ conn a c) ≤
      64 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact key
  have hsR0 : 0 ≤ (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 := by positivity
  rcases le_or_gt s 2 with hs2 | hs2
  · -- `s ≤ 2`: drop `b`, and `π(s) ≥ 1/4`
    have hπs := hsmall s hs2
    rcases le_or_gt R 2 with hR2 | hR2
    · -- `R ≤ 2`: `t ≤ 1` and `π(R) ≥ 1/4`
      have hπR := hsmall R hR2
      calc δ ^ 9 * (law q).real (conn a b ∩ conn a c) ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hδ.le hδ1) ht1 ht0 zero_le_one
        _ = 64 * (2⁻¹ : ℝ) ^ 2 * ((2⁻¹ : ℝ) ^ 2) ^ 2 := by norm_num
        _ ≤ 64 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 := by gcongr
    · -- `R ≥ 3`: `t ≤ P(a ↔ c) ≤ π(⌊R/3⌋)²`
      have hconn : (law q).real (conn a b ∩ conn a c) ≤
          (law q).real (armEvent 0 (R / 3)) ^ 2 := by
        have h : law q (conn a b ∩ conn a c) ≤ law q (armEvent 0 (R / 3)) ^ 2 :=
          (measure_mono inter_subset_right).trans
            (law_conn_le_law_armEvent_sq hq hq0 (x := a) (y := c) (m := R / 3)
              (Fin.exists_fin_two.2 (by omega)))
        have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) h
        rw [ENNReal.toReal_pow] at h'
        exact h'
      have hR3 := hD R (R / 3) (by omega)
      have h64 : (1 : ℝ) ≤ 64 * (law q).real (armEvent 0 s) :=
        calc (1 : ℝ) ≤ 64 * (2⁻¹ : ℝ) ^ 2 := by norm_num
          _ ≤ 64 * (law q).real (armEvent 0 s) := by gcongr
      calc δ ^ 9 * (law q).real (conn a b ∩ conn a c)
          ≤ δ ^ 4 * (law q).real (conn a b ∩ conn a c) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)) ht0
        _ ≤ δ ^ 4 * (law q).real (armEvent 0 (R / 3)) ^ 2 := by gcongr
        _ = (δ ^ 2 * (law q).real (armEvent 0 (R / 3))) ^ 2 := by ring
        _ ≤ (law q).real (armEvent 0 R) ^ 2 := by gcongr
        _ ≤ 64 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) h64
  · -- `s ≥ 3`: `m = ⌊s/3⌋`
    set m := s / 3 with hm
    have hsm := hD s m (by omega)
    rcases le_or_gt R (8 * s + 2) with hR8 | hR8
    · -- near: the boxes `B_m(a)`, `B_m(b)`, `B_m(c)` are pairwise disjoint
      have hRm := hD R m (by omega)
      have h3 : (law q).real (conn a b ∩ conn a c) ≤ (law q).real (armEvent 0 m) ^ 3 := by
        have h := law_conn_inter_conn_le_law_armEvent_pow_three hq hq0 (a := a) (b := b)
          (c := c) (m := m) (Fin.exists_fin_two.2 (by omega)) (Fin.exists_fin_two.2 (by omega))
          (Fin.exists_fin_two.2 (by omega))
        have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) h
        rw [ENNReal.toReal_pow] at h'
        exact h'
      calc δ ^ 9 * (law q).real (conn a b ∩ conn a c)
          ≤ δ ^ 6 * (law q).real (conn a b ∩ conn a c) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)) ht0
        _ ≤ δ ^ 6 * (law q).real (armEvent 0 m) ^ 3 := by gcongr
        _ = (δ ^ 2 * (law q).real (armEvent 0 m)) * (δ ^ 2 * (law q).real (armEvent 0 m)) ^ 2 := by
            ring
        _ ≤ (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 := by gcongr
        _ ≤ 64 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 := by linarith
    · -- far: arms at `a` and `b` of radius `m` and at `c` of radius `L = ⌊(R - 1)/2⌋`, and a
      -- crossing of the annulus `2s ≤ ‖· - a‖∞ ≤ L`
      set L := (R - 1) / 2 with hL
      have h4 := law_conn_inter_conn_le_law_armEvent_mul_law_setOf_localConn hq hq0
        (a := a) (b := b) (c := c) (m := m) (n := s) (L := L) (M := L)
        (by omega) (by omega) (by omega) (by omega)
      have h4' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)) (measure_ne_top _ _)) h4
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at h4'
      obtain ⟨PF, hPF0, hPF, hPFL⟩ : ∃ PF : ℝ, 0 ≤ PF ∧
          (law q).real (conn a b ∩ conn a c) ≤
            (law q).real (armEvent 0 m) ^ 2 * (law q).real (armEvent 0 L) * PF ∧
          cA * (law q).real (armEvent 0 (2 * s)) * PF ≤ (law q).real (armEvent 0 L) :=
        ⟨_, ENNReal.toReal_nonneg, h4', hcAq q hq a s L
          (Icc (a - (L : LatticeSite 2)) (a + L) \
            Icc (a - ((2 * s : ℕ) : LatticeSite 2) + 1) (a + ((2 * s : ℕ) : LatticeSite 2) - 1))
          (by omega) (by omega)⟩
      have h2s := hD (2 * s) m (by omega)
      have hRL := hD R L (by omega)
      have hcross : δ ^ 2 * (δ * (δ ^ 2 * (law q).real (armEvent 0 m)) * PF) ≤
          (law q).real (armEvent 0 R) :=
        calc δ ^ 2 * (δ * (δ ^ 2 * (law q).real (armEvent 0 m)) * PF)
            ≤ δ ^ 2 * (cA * (law q).real (armEvent 0 (2 * s)) * PF) := by gcongr
          _ ≤ δ ^ 2 * (law q).real (armEvent 0 L) := by gcongr
          _ ≤ (law q).real (armEvent 0 R) := hRL
      calc δ ^ 9 * (law q).real (conn a b ∩ conn a c)
          ≤ δ ^ 9 * ((law q).real (armEvent 0 m) ^ 2 * (law q).real (armEvent 0 L) * PF) := by
            gcongr
        _ = (δ ^ 2 * (law q).real (armEvent 0 m)) * (δ ^ 2 * (law q).real (armEvent 0 L)) *
              (δ ^ 2 * (δ * (δ ^ 2 * (law q).real (armEvent 0 m)) * PF)) := by ring
        _ ≤ (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) *
              (law q).real (armEvent 0 R) := by gcongr
        _ ≤ 64 * (law q).real (armEvent 0 s) * (law q).real (armEvent 0 R) ^ 2 := by
            linarith

/-- **The three-point function at two scales** (the two-scale comparison of tag K8A1). At the
self-dual point of `ℤ²`, with no pair other than the edges of `ℤ²` ever open, there are
`c₃, C₃ > 0` such that for all points `a ≠ b` and `c` with `s = ‖a - b‖∞` at most `R = ‖a - c‖∞`
and at most `‖b - c‖∞`, the probability `t(a, b, c)` that `a`, `b`, `c` lie in one open cluster
satisfies `c₃ π(s) π(R)² ≤ t(a, b, c) ≤ C₃ π(s) π(R)²`. -/
theorem exists_law_conn_inter_conn_comparable :
    ∃ c₃ C₃ : ℝ, 0 < c₃ ∧ 0 < C₃ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ a b c : LatticeSite 2, a ≠ b →
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ max (a 0 - c 0).natAbs (a 1 - c 1).natAbs →
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs ≤ max (b 0 - c 0).natAbs (b 1 - c 1).natAbs →
        c₃ * (law q).real (armEvent 0 (max (a 0 - b 0).natAbs (a 1 - b 1).natAbs)) *
            (law q).real (armEvent 0 (max (a 0 - c 0).natAbs (a 1 - c 1).natAbs)) ^ 2 ≤
          (law q).real (conn a b ∩ conn a c) ∧
        (law q).real (conn a b ∩ conn a c) ≤
          C₃ * (law q).real (armEvent 0 (max (a 0 - b 0).natAbs (a 1 - b 1).natAbs)) *
            (law q).real (armEvent 0 (max (a 0 - c 0).natAbs (a 1 - c 1).natAbs)) ^ 2 := by
  obtain ⟨c₃, hc₃, hlow⟩ := exists_le_law_conn_inter_conn
  obtain ⟨C₃, hC₃, hup⟩ := exists_law_conn_inter_conn_le
  exact ⟨c₃, C₃, hc₃, hC₃, fun q hq hq0 a b c hab hsR hsbc =>
    ⟨hlow q hq a b c hab hsR, hup q hq hq0 a b c hsR hsbc⟩⟩

end PercLib.Models.Planar
