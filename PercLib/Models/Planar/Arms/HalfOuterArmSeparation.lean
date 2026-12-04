/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Theorem 11 and Section 4.6 (the half-plane versions).
-/
module

public import PercLib.Models.Planar.Arms.HalfMotionPlan
public import PercLib.Models.Planar.Arms.HalfPlaneAnnuli
public import PercLib.Models.Planar.Arms.HalfWindows
public import PercLib.Models.Planar.Arms.OuterArmSeparation

/-!
# Separation of half-plane arms at the outer boundary: the steps of the induction

The steps of Nolin's induction on scales for the separation theorem at the outer boundary
(Theorem 11, outer half) for the arms of the half-plane `{v | z₁ ≤ v₁}` (Nolin §4.6), for colour
sequences without two consecutive arms of one colour, uniformly over the laws with crossing
bounds: the counterparts of the window step, the gluing step and the landing step of
`OuterArmSeparation.lean`. The separated half-plane event is written out in the form of
`HalfMotionPlan.lean`: disjoint arms of colours `σ` in the half-plane from `B_r(z)` to `∂B_R(z)`,
landing in increasing order, separated at scale `s` from each other and from the corners
(`ArmsOuterSeparated`, fences `(M, K)`), with landing positions in `[6R + s, 14R - s]` (at least
`s` from the two points of the line on the boundary) and inner positions in windows `J`.

* **The separated event with parameters proportional to the radius.** As in the plane: for an
  integer `n ≥ 1000 (j + 1)²`, at radius `R` the unit is `u = ⌊R / n²⌋`, the fences are `(2u, u)`
  and the separation is `2Q - 1` with `Q = (64 n + 24 j + 24) u`.
* **The window step** (`exists_pos_le_law_half_window_step`): the motion plan in the half-plane
  (`exists_pos_le_law_half_target_windows`, with `12 j` rounds of turns) carries this event at `N`
  to the same event at any `R ∈ [2N, 8N]`, ending in prescribed windows on the top side and the
  upper halves of the right and left sides whose margins from the corners and from the line, gaps
  and lengths are at least `(96 n + 24 j + 38) ⌊R / n²⌋`. The arithmetic is that of the plane
  (`window_step_bounds`); the targets of the intermediate steps are `exists_top_windows_half`.
* **The gluing step** (`exists_pos_le_law_half_glue_step`): the straight first gluing and the
  motion plan (`exists_pos_le_law_half_target_windows_of_separated`) carry the separated event of
  the half-plane outer step at `2N + 1` (separation `4 √ε N`, fences `(⌊√ε N⌋, ⌊ε N⌋)`) to the
  event with proportional parameters at `R ∈ [4N + 2, 8N + 4]`, for `0 < ε ≤ 1/4`. The arithmetic
  is that of the plane (`div_le_floor_sqrt_mul`, the `glue_bounds_*` lemmas).
* **The landing step** (`exists_pos_le_law_half_window_step_landing`): the window step into the
  windows of landing data in the upper part of the boundary (`IsLanding.exists_windows_half`), so
  that the arms land in `window (16 R) θ η`.

## Main results

* `exists_pos_le_law_half_window_step`: the window step in the half-plane.
* `exists_pos_le_law_half_glue_step`: the gluing step in the half-plane.
* `exists_pos_le_law_half_window_step_landing`: the window step into the windows of landing data.

## Implementation notes

The gluing step asks `ε ≤ 1/4`: the straight first gluing in the half-plane needs fences of depth
at most a quarter of the radius (`4 M ≤ R` in `exists_pos_le_law_separated_of_separated_half`),
and `M = ⌊√ε N⌋ ≤ N / 2` for `ε ≤ 1/4`. The inner windows `J` are carried through all three steps.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### The window step -/

/-- **The window step in the half-plane** (`exists_pos_le_law_window_step_inner` for the arms of
the half-plane). For a colour sequence `σ` without two consecutive arms of one colour and
`n ≥ 1000 (j + 1)²` there is `c₀ > 0` such that for every law with crossing bounds `c` up to scale
`L`: arms of the half-plane separated at the outer boundary of `B_N(z)` at scale `2Q - 1` (from
each other, the corners and the two points of the line) with fences `(2u, u)`, where
`u = ⌊N / n²⌋` and `Q = (64 n + 24 j + 24) u`, with inner positions in `J`, are carried to such
arms to `∂B_R(z)`, `2N ≤ R ≤ 8N`, separated in the same way at `R` (with `u' = ⌊R / n²⌋`), with the
same inner positions, ending in prescribed windows on the top side and the upper halves of the
right and left sides, whose margins from the corners and from the line, gaps and lengths are at
least `(96 n + 24 j + 38) u'`, in the order of the arms: `c₀ P(separated at N) ≤ P(separated at
R, ends in the windows)`. The constant depends only on `σ`, `c` and `n`. -/
theorem exists_pos_le_law_half_window_step {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 1000 * (j + 1) * (j + 1) ≤ n) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N R : ℕ) (J : Fin j → Set ℤ)
      (tT : Fin j → Fin 4) (lamT αT βT : Fin j → ℤ),
      n * (n * n) ≤ N → 2 * N ≤ R → R ≤ 8 * N → 2 * r + 2 ≤ N → (R : ℕ∞) ≤ L →
      (∀ i, 1 ≤ lamT i ∧ lamT i ≤ 3 ∧ (lamT i + ((tT i : ℕ) : ℤ)) % 4 = 2) →
      (∀ i l, i ≤ l → lamT i ≤ lamT l) →
      (∀ i, (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) - R +
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i ∧
        βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) + R) →
      (∀ i, tT i ≠ 0 → z 1 + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i) →
      (∀ i, αT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ βT i) →
      (∀ i l, i < l → tT i = tT l →
        (tT i = 1 ∨ tT i = 2 → βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT l) ∧
        (tT i = 0 ∨ tT i = 3 → βT l + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT i)) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - N) (z + N) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - N) (z + N) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z N
            ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (N / (n * n))) (N / (n * n)) γ ∧
          (∀ i, 6 * (N : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - N) (z + N) (σ i) (γ i) ∧
            (landingPos (z - N) (z + N) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * N) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          (∀ i, b i ∈ {b : LatticeSite 2 |
            (tT i = 0 ∧ b 1 = z 1 + R ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 1 ∧ b 0 = z 0 + R ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i) ∨
            (tT i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i)}) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} := by
  obtain ⟨c₀, hc₀, hp⟩ := exists_pos_le_law_half_target_windows σ hσ c (32 * (n * n) + 2) n
    (12 * j) (by omega)
  refine ⟨c₀, hc₀, ?_⟩
  intro q L hCB z r N R J tT lamT αT βT hN hNR hRN hr hL hlamT hlamT2 hcor hline hwid hgap
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := window_step_bounds hn hN hNR hRN hr
  have hA : 3 ≤ 32 * (n * n) + 2 := by nlinarith
  have h8' : ((N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3 + (64 * n + 24 * j + 24) * (R / (n * n)) +
      2 * (N / (n * n)) + 2 * (R / (n * n)) + N / (n * n) + 1 : ℕ) : ℤ) ≤
      (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
    exact_mod_cast (by linarith : N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
      2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
      (64 * n + 24 * j + 24) * (R / (n * n)) + 2 * (N / (n * n)) + 2 * (R / (n * n)) +
      N / (n * n) + 1 ≤ (96 * n + 24 * j + 38) * (R / (n * n)))
  exact hp q L hCB z r N R (N / (n * n)) (2 * (N / (n * n))) (N / (n * n))
    (2 * (R / (n * n))) (R / (n * n)) (2 * (R / n) + N / (n * n) + 4)
    (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3)
    (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n)))
    ((64 * n + 24 * j + 24) * (R / (n * n)))
    (n + (2 * (12 * j) + 2 * n + 3) * (N / (n * n)))
    ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
    J tT lamT αT βT h1 le_rfl (by omega) (by omega) (by omega)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA))
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA)) le_rfl le_rfl (by omega)
    (by
      have : 2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
          2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) + 4 * (N / (n * n)) + 2 + 1 ≤
          2 * ((64 * n + 24 * j + 24) * (N / (n * n))) := by linarith
      have h' : ((2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) +
          4 * (N / (n * n)) + 2 : ℕ) : ℤ) ≤
          2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 := by
        push_cast at this ⊢
        linarith
      calc _ = (((2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) +
          4 * (N / (n * n)) + 2 : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ ≤ _ := Int.cast_le.2 h')
    h3 (by linarith) h5 hL h6 le_rfl hlamT hlamT2
    (fun i => by
      have := hcor i
      push_cast at this h8' ⊢
      constructor <;> linarith)
    (fun i hi => by
      have := hline i hi
      push_cast at this h8' ⊢
      linarith)
    (fun i => by
      have := hwid i
      have h9' : ((n + (2 * (12 * j) + 2 * n + 3) * (N / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast h9
      linarith)
    (fun i l hil ht => by
      obtain ⟨hg1, hg2⟩ := hgap i l hil ht
      have h8'' : ((N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
        exact_mod_cast (by linarith : N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) ≤ (96 * n + 24 * j + 38) * (R / (n * n)))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hg1 h
        push_cast at this h8'' ⊢
        linarith
      · have := hg2 h
        push_cast at this h8'' ⊢
        linarith)

/-! ### The gluing step from the outer separation step -/

/-- **The gluing step in the half-plane** (`exists_pos_le_law_glue_step_inner` for the arms of the
half-plane). For a colour sequence `σ` without two consecutive arms of one colour,
`n ≥ 1000 (j + 1)²` and `0 < ε ≤ 1/4` there are `c₀ > 0` and `N₁` such that for every law with
crossing bounds `c` up to scale `L`: arms of the half-plane separated at the outer boundary of
`B_ρ(z)`, `ρ = 2N + 1`, with the parameters of the half-plane outer step at scale `ε`
(`s = 4 √ε N`, `M = ⌊√ε N⌋`, `K = ⌊ε N⌋`, landing positions in `[6ρ + s, 14ρ - s]`), `N ≥ N₁`,
`r < N`, with inner positions in `J`, are carried to arms of the half-plane to `∂B_R(z)`,
`2ρ ≤ R ≤ 4ρ`, separated at scale `2Q - 1` with fences `(2u', u')`, where `u' = ⌊R / n²⌋` and
`Q = (64 n + 24 j + 24) u'`, with the same inner positions, ending in prescribed windows on the top
side and the upper halves of the right and left sides whose margins from the corners and from the
line, gaps and lengths are at least `(96 n + 24 j + 38) u'`, in the order of the arms. The
constants depend only on `σ`, `c`, `n` and `ε`. -/
theorem exists_pos_le_law_half_glue_step {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 1000 * (j + 1) * (j + 1) ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∃ N₁ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N ρ R : ℕ) (J : Fin j → Set ℤ)
      (tT : Fin j → Fin 4) (lamT αT βT : Fin j → ℤ), ρ = 2 * N + 1 →
      N₁ ≤ N → r < N → 2 * ρ ≤ R → R ≤ 4 * ρ → (R : ℕ∞) ≤ L →
      (∀ i, 1 ≤ lamT i ∧ lamT i ≤ 3 ∧ (lamT i + ((tT i : ℕ) : ℤ)) % 4 = 2) →
      (∀ i l, i ≤ l → lamT i ≤ lamT l) →
      (∀ i, (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) - R +
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i ∧
        βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) + R) →
      (∀ i, tT i ≠ 0 → z 1 + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i) →
      (∀ i, αT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ βT i) →
      (∀ i l, i < l → tT i = tT l →
        (tT i = 1 ∨ tT i = 2 → βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT l) ∧
        (tT i = 0 ∨ tT i = 3 → βT l + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT i)) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - ρ) (z + ρ) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - ρ) (z + ρ) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z ρ (4 * Real.sqrt ε * N) ⌊Real.sqrt ε * N⌋₊ ⌊ε * N⌋₊ γ ∧
          (∀ i, 6 * (ρ : ℝ) + 4 * Real.sqrt ε * N ≤ landingPos (z - ρ) (z + ρ) (σ i) (γ i) ∧
            (landingPos (z - ρ) (z + ρ) (σ i) (γ i) : ℝ) + 4 * Real.sqrt ε * N ≤ 14 * ρ) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          (∀ i, b i ∈ {b : LatticeSite 2 |
            (tT i = 0 ∧ b 1 = z 1 + R ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 1 ∧ b 0 = z 0 + R ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i) ∨
            (tT i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i)}) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} := by
  -- the integer scale `E ≥ 1 / √ε`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈1 / Real.sqrt ε⌉₊ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs2 : Real.sqrt ε ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hEs : 1 ≤ (E : ℝ) * Real.sqrt ε := by
    have : 1 / Real.sqrt ε ≤ E := hE ▸ Nat.le_ceil _
    rw [div_le_iff₀ hs] at this
    exact this
  have hE1 : 1 ≤ E := by
    rw [hE, Nat.one_le_ceil_iff]
    positivity
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 4 * (E * E) + 10 * E + 4 * ((46 + 48 * j) * E) +
      4 * (12 * j * (13 + 24 * j) + 60 * j + 9 * (32 * E * n) + 13) +
      1000 * (E * (n * n)) := ⟨_, rfl⟩
  have hP1 : 4 * (E * E) ≤ P := by omega
  have hP2 : 10 * E ≤ P := by omega
  have hP3 : 4 * ((46 + 48 * j) * E) ≤ P := by omega
  have hP4 : 4 * (12 * j * (13 + 24 * j) + 60 * j + 9 * (32 * E * n) + 13) ≤ P := by omega
  have hP5 : 1000 * (E * (n * n)) ≤ P := by omega
  obtain ⟨c₀, hc₀, hp⟩ :=
    exists_pos_le_law_half_target_windows_of_separated σ hσ c (40 * P) (32 * E * n) (12 * j)
      (by omega)
  refine ⟨c₀, hc₀, 4 * P, ?_⟩
  intro q L hCB z r N ρ R J tT lamT αT βT hρ hN hr hρR hRρ hL hlamT hlamT2 hcor hline hwid hgap
  subst hρ
  have hn1 : 1000 ≤ n := by nlinarith
  have hnn : 0 < n * n := by positivity
  have hPpos : 0 < P := by omega
  have hg0 : 0 < 32 * E * n := by positivity
  have hVP : P * (N / P) ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N P
  have hVP' : N < P * (N / P + 1) := by
    have := Nat.lt_div_mul_add (a := N) hPpos
    linarith
  have hRu : n * n * (R / (n * n)) ≤ R := by rw [mul_comm]; exact Nat.div_mul_le_self R (n * n)
  have hRu' : R < n * n * (R / (n * n) + 1) := by
    have := Nat.lt_div_mul_add (a := R) hnn
    linarith
  have hRX : 32 * E * n * (R / (32 * E * n)) ≤ R := by
    rw [mul_comm]; exact Nat.div_mul_le_self R _
  have hRX' : R < 32 * E * n * (R / (32 * E * n) + 1) := by
    have := Nat.lt_div_mul_add (a := R) hg0
    linarith
  obtain ⟨hM1, hM2, hK1, hKM, hsN⟩ := div_le_floor_sqrt_mul hε (by linarith) hEs N
  obtain ⟨hV4, hVK, hVM, hVu⟩ := glue_bounds_one (n := n) hE1 hP1 hP2 hP5 hN hρR hVP hVP' hRu'
  have hsep := glue_bounds_sep (j := j) hn1 hE1 hP2 hP3 hN hRρ rfl hVP hRX
  have hbud := glue_bounds_budget hn hE1 hP4 hP5 hN hρR hM2 rfl hVP hRu hRX
  have hcor' := glue_bounds_corner (j := j) hn1 hE1 hV4 hVu rfl hRu' hRX
  have hwid' := glue_bounds_width (j := j) hE1 hV4 hVu hP5 hρR rfl hVP hRu'
  have hA : 3 ≤ 40 * P := by omega
  have hfl : (⌊Real.sqrt ε * N⌋₊ : ℝ) ≤ Real.sqrt ε * N := Nat.floor_le (by positivity)
  have h8' : ((N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
      (64 * n + 24 * j + 24) * (R / (n * n)) + 4 * (N / P) + 2 * (R / (n * n)) +
      N / P + 1 : ℕ) : ℤ) ≤ (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
    exact_mod_cast hcor'
  exact hp q L hCB z r (2 * N + 1) R (N / P) ⌊Real.sqrt ε * N⌋₊ ⌊ε * N⌋₊
    (2 * (R / (n * n))) (R / (n * n)) (2 * (R / (32 * E * n)) + N / P + 4)
    (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3)
    (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
      2 * (12 * j) * (N / P))
    ((64 * n + 24 * j + 24) * (R / (n * n)))
    (32 * E * n + (2 * (12 * j) + 2 * (32 * E * n) + 3) * (N / P))
    (4 * Real.sqrt ε * N) J tT lamT αT βT (by omega) (by omega) hKM (by omega)
    (by linarith)
    (by
      have h₁ : ((4 * ⌊Real.sqrt ε * N⌋₊ : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h₁)
    (by omega) (by omega) (by omega)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA)) le_rfl le_rfl
    (by
      have : 14 * (R / (n * n)) ≤ (64 * n + 24 * j + 24) * (R / (n * n)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (by
      have h' : ((2 * (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
          2 * (12 * j) * (N / P)) + 20 * (N / P) + 2 : ℕ) : ℝ) ≤ ((4 * (N / E) : ℕ) : ℝ) := by
        exact_mod_cast hsep
      push_cast at h' hsN ⊢
      linarith)
    hbud
    (by
      have e1 : 40 * P * (N / P) = 40 * (P * (N / P)) := by ring
      have : P * (N / P + 1) = P * (N / P) + P := by ring
      rw [e1]
      omega)
    hL
    (by
      have : 32 * E * n * (R / (32 * E * n) + 1) =
          32 * E * n * (R / (32 * E * n)) + 32 * E * n := by ring
      have e1 : 32 * E * n * (2 * (R / (32 * E * n)) + N / P + 4) =
          2 * (32 * E * n * (R / (32 * E * n))) + 32 * E * n * (N / P) + 4 * (32 * E * n) := by
        ring
      rw [e1]
      omega)
    le_rfl hlamT hlamT2
    (fun i => by
      have := hcor i
      push_cast at this h8' ⊢
      constructor <;> linarith)
    (fun i hi => by
      have := hline i hi
      push_cast at this h8' ⊢
      linarith)
    (fun i => by
      have := hwid i
      have h9' : ((32 * E * n + (2 * (12 * j) + 2 * (32 * E * n) + 3) * (N / P) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast hwid'
      linarith)
    (fun i l hil ht => by
      obtain ⟨hg1, hg2⟩ := hgap i l hil ht
      have h8'' : ((N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) +
          10 * (N / P) + 3 + (64 * n + 24 * j + 24) * (R / (n * n)) ≤
          (96 * n + 24 * j + 38) * (R / (n * n)))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hg1 h
        push_cast at this h8'' ⊢
        linarith
      · have := hg2 h
        push_cast at this h8'' ⊢
        linarith)

/-! ### The window step into the windows of landing data -/

/-- **The window step into the windows of landing data, in the half-plane**
(`exists_pos_le_law_window_step_landing_inner` for the arms of the half-plane). For landing data
`(η, θ)` in the upper part of the boundary (`3/8 + η ≤ θ i`, `θ i + 2η ≤ 7/8`), with
`n = 1000 (j + 1)² (Λ + 1)`, where `Λ` is given by `IsLanding.exists_windows_half`: separated arms
of the half-plane at `N` with inner positions in `J` are carried to arms of the half-plane to
`∂B_R(z)`, `2N ≤ R ≤ 8N`, with the same inner positions, landing in the windows
`window (16 R) θ η`, at the cost of the window step. -/
theorem exists_pos_le_law_half_window_step_landing {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {η : ℚ} {θ : Fin j → ℚ}
    (hθ : IsLanding η θ) (hθH : ∀ i, 3 / 8 + η ≤ θ i ∧ θ i + 2 * η ≤ 7 / 8) (c : ℕ → ℝ≥0∞) :
    ∃ n : ℕ, 1000 * (j + 1) * (j + 1) ≤ n ∧ ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ c₀ ≠ ⊤ ∧
      ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N R : ℕ) (J : Fin j → Set ℤ),
      n * (n * n) ≤ N → 2 * N ≤ R → R ≤ 8 * N → 2 * r + 2 ≤ N → (R : ℕ∞) ≤ L →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - N) (z + N) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - N) (z + N) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z N
            ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (N / (n * n))) (N / (n * n)) γ ∧
          (∀ i, 6 * (N : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - N) (z + N) (σ i) (γ i) ∧
            (landingPos (z - N) (z + N) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * N) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q (halfArmEventIn σ z r R J (window (16 * R) θ η)) := by
  obtain ⟨Λ, hΛ, hwinθ⟩ := hθ.exists_windows_half hθH
  refine ⟨1000 * (j + 1) * (j + 1) * (Λ + 1), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = 1000 * (j + 1) * (j + 1) * (Λ + 1) := ⟨_, rfl⟩
  rw [← hn']
  have hn : 1000 * (j + 1) * (j + 1) ≤ n := by
    rw [hn']; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨cW, hcW, hwin⟩ := exists_pos_le_law_half_window_step σ hσ c hn
  refine ⟨min cW 1, lt_min hcW one_pos, ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _),
    fun q L hCB z r N R J hN hNR hRN hr hRL => ?_⟩
  have hΛn : Λ * (96 * n + 24 * j + 42) ≤ n * n := by
    have h1 : 24 * j + 42 ≤ n := by nlinarith
    have h2 : 1000 * (Λ + 1) ≤ n := by
      rw [hn']
      have : 1 ≤ (j + 1) * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc 1000 * (Λ + 1) = 1000 * 1 * (Λ + 1) := by ring
        _ ≤ 1000 * ((j + 1) * (j + 1)) * (Λ + 1) := by gcongr
        _ = _ := by ring
    have h3 : Λ * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  have hu' : 1 ≤ R / (n * n) := by
    rw [Nat.le_div_iff_mul_le (by nlinarith)]
    have : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ (by nlinarith)
    omega
  have hRu : n * n * (R / (n * n)) ≤ R := by rw [mul_comm]; exact Nat.div_mul_le_self R _
  have hΛR : Λ * ((96 * n + 24 * j + 38) * (R / (n * n)) + 4) ≤ R := by
    have h1 : Λ * ((96 * n + 24 * j + 38) * (R / (n * n)) + 4) ≤
        Λ * (96 * n + 24 * j + 42) * (R / (n * n)) := by
      have : (96 * n + 24 * j + 38) * (R / (n * n)) + 4 ≤
          (96 * n + 24 * j + 42) * (R / (n * n)) := by nlinarith
      calc _ ≤ Λ * ((96 * n + 24 * j + 42) * (R / (n * n))) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 := Nat.mul_le_mul_right (R / (n * n)) hΛn
    omega
  obtain ⟨tT, lamT, αT, βT, hw1, hw2, hw3, hwl, hw4, hw5, hland⟩ :=
    hwinθ z R ((96 * n + 24 * j + 38) * (R / (n * n))) hΛR
  have h := hwin q L hCB z r N R J tT lamT αT βT hN hNR hRN hr hRL hw1 hw2 hw3 hwl hw4 hw5
  refine (mul_le_mul' (min_le_left _ _) le_rfl).trans (h.trans (measure_mono ?_))
  rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, -, hw, hJ⟩
  have hrR : r < R := by omega
  refine ⟨a, b, γ, hγ, hd, hH, fun i => ⟨hJ i, hland ω r i (σ i) (a i) (b i) (γ i) (hγ i) hrR
    (fun m => ?_) (hw i)⟩, ho⟩
  have h1 := hs.2.1 i m
  have hQ : (4 : ℝ) ≤ ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
    have : 3 ≤ (64 * n + 24 * j + 24) * (R / (n * n)) := by nlinarith
    have : (3 : ℤ) ≤ (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast this
    have : (4 : ℤ) ≤ 2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 := by omega
    exact_mod_cast this
  have h2 := hQ.trans h1
  rw [← Int.cast_abs] at h2
  exact_mod_cast h2

end PercLib.Models.Planar
