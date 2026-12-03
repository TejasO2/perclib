/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-03, against the pinned mathlib. Mathematical content: the
largest cluster is at most a cutoff `k` plus the number of vertices whose cluster has at least
`k` vertices; the optimized exponential cluster tail, evaluated at `k = 2 (log R - 1) M²`
with `R = N / M³`, then bounds the expected largest cluster by `2 M² log R` (C. Borgs,
J. T. Chayes, R. van der Hofstad, G. Slade, J. Spencer, *Random subgraphs of finite graphs I*,
the subcritical largest-component bound). No upstream proof is copied, no definition is added
and no Input is introduced.
-/
module

public import PercLib.Percolation.Bond.OptimizedClusterTail
public import PercLib.Percolation.Bond.RootIndependence
public import PercLib.Percolation.Bond.Tightness.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Expected size of the largest cluster on a finite graph

For independent bond percolation on a finite vertex set of size `N`, with arbitrary bond
probabilities, write `M = max_x E|K_x|` and `L₁ = max_x |K_x|`. If `R = N / M³ ≥ e⁶`, then
`E L₁ ≤ 2 M² log R`. No transitivity or triangle hypothesis is needed.

The proof compares `L₁` with `k + Z_k`, where `Z_k = #{x : |K_x| ≥ k}`: either the largest
cluster has fewer than `k` vertices, or every one of its vertices is counted by `Z_k`. The
optimized exponential tail bounds `E Z_k` for `k ≥ M²`.

## Main results

* `PercLib.Percolation.Bond.maxClusterIntersection_univ_le_add_sum_indicator`: the pointwise
  comparison `L₁ ≤ t + #{x : |K_x| ≥ t}`.
* `PercLib.Percolation.Bond.lintegral_maxClusterIntersection_univ_le_add_sum`: its expectation
  `E L₁ ≤ t + ∑ₓ P(|K_x| ≥ t)`.
* `PercLib.Percolation.Bond.lintegral_maxClusterIntersection_univ_le_mul_log`:
  `E L₁ ≤ 2 M² log (N / M³)` when `N / M³ ≥ e⁶`.
-/

@[expose] public section

open Real MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The largest cluster has at most `t` vertices, or each of its vertices has a cluster of
at least `t` vertices: `L₁ ≤ t + #{x : |K_x| ≥ t}`. -/
theorem maxClusterIntersection_univ_le_add_sum_indicator [Fintype V] (ω : Config V)
    (t : ℝ≥0∞) :
    (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ≤
      t + ∑ x, {ω : Config V | t ≤ ((cluster ω x).encard : ℝ≥0∞)}.indicator 1 ω := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [maxClusterIntersection]
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun v => (cluster ω v ∩ ((Finset.univ : Finset V) : Set V)).ncard)
  rw [maxClusterIntersection, hx₀, Finset.coe_univ, Set.inter_univ]
  by_cases ht : ((cluster ω x₀).ncard : ℝ≥0∞) < t
  · exact le_add_right ht.le
  rw [not_lt] at ht
  refine le_add_left ?_
  have hfin : (cluster ω x₀).Finite := Set.toFinite _
  calc ((cluster ω x₀).ncard : ℝ≥0∞) = ∑ _x ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
        simp [Set.ncard_eq_toFinset_card _ hfin]
    _ = ∑ x ∈ hfin.toFinset,
          {ω : Config V | t ≤ ((cluster ω x).encard : ℝ≥0∞)}.indicator 1 ω := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.Finite.mem_toFinset] at hx
        have hc : cluster ω x₀ = cluster ω x := cluster_eq_of_mem_conn hx
        rw [Set.indicator_of_mem]
        · rfl
        change t ≤ ((cluster ω x).encard : ℝ≥0∞)
        rw [← hc, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
        exact ht
    _ ≤ ∑ x, {ω : Config V | t ≤ ((cluster ω x).encard : ℝ≥0∞)}.indicator 1 ω :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Expected largest cluster against a cutoff: `E L₁ ≤ t + ∑ₓ P(|K_x| ≥ t)`. -/
theorem lintegral_maxClusterIntersection_univ_le_add_sum [Fintype V]
    (q : Sym2 V → unitInterval) (t : ℝ≥0∞) :
    ∫⁻ ω, (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ∂(law q) ≤
      t + ∑ x, law q {ω | t ≤ ((cluster ω x).encard : ℝ≥0∞)} := by
  have hmeas : ∀ x : V, MeasurableSet {ω : Config V | t ≤ ((cluster ω x).encard : ℝ≥0∞)} :=
    fun x => measurableSet_le measurable_const
      ((measurable_of_countable _).comp (measurable_encard_cluster x))
  calc ∫⁻ ω, (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ∂(law q)
      ≤ ∫⁻ ω, (t + ∑ x, {ω : Config V | t ≤ ((cluster ω x).encard : ℝ≥0∞)}.indicator 1 ω)
          ∂(law q) :=
        lintegral_mono fun ω => maxClusterIntersection_univ_le_add_sum_indicator ω t
    _ = t + ∑ x, law q {ω | t ≤ ((cluster ω x).encard : ℝ≥0∞)} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun x _ => measurable_one.indicator (hmeas x)]
        simp_rw [lintegral_indicator_one (hmeas _)]

/-- On a finite vertex set every susceptibility is at most the number of vertices. -/
theorem chi_le_card [Fintype V] (q : Sym2 V → unitInterval) (x : V) :
    chi q x ≤ Fintype.card V := by
  calc chi q x ≤ ∫⁻ _ω, (Fintype.card V : ℝ≥0∞) ∂(law q) := lintegral_mono fun ω => by
        have h := Set.encard_le_card (s := cluster ω x)
        rw [ENat.card_eq_coe_fintype_card] at h
        exact (ENat.toENNReal_le.2 h).trans_eq (ENat.toENNReal_coe _)
    _ = Fintype.card V := by simp

/-- Expected largest cluster on a finite graph: with `N` vertices, `M = max_x E|K_x|` and
`L₁ = max_x |K_x|`, if `R = N / M³ ≥ e⁶` then `E L₁ ≤ 2 M² log R`. -/
theorem lintegral_maxClusterIntersection_univ_le_mul_log [Fintype V]
    (q : Sym2 V → unitInterval)
    (hR : exp 6 ≤ (Fintype.card V : ℝ) / (⨆ x, chi q x).toReal ^ 3) :
    ∫⁻ ω, (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ∂(law q) ≤
      ENNReal.ofReal (2 * (⨆ x, chi q x).toReal ^ 2 *
        log ((Fintype.card V : ℝ) / (⨆ x, chi q x).toReal ^ 3)) := by
  set M := (⨆ x, chi q x).toReal with hMdef
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  obtain ⟨o⟩ : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hN : N = 0 := by simp [N]
    rw [hN, zero_div] at hR
    linarith [exp_pos 6]
  have hM : (⨆ x, chi q x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (iSup_le (chi_le_card q))
  obtain ⟨h1o, hoM⟩ := one_le_toReal_chi_le_toReal_iSup q o hM
  have hM1 : 1 ≤ M := h1o.trans hoM
  have hMpos : 0 < M := by linarith
  set R := N / M ^ 3 with hRdef
  set A := log R with hAdef
  have hRpos : 0 < R := (exp_pos 6).trans_le hR
  have hNpos : 0 < N := by
    have := mul_pos hRpos (pow_pos hMpos 3)
    rwa [hRdef, div_mul_cancel₀ _ (pow_pos hMpos 3).ne'] at this
  have hA : 6 ≤ A := (Real.le_log_iff_exp_le hRpos).2 hR
  set k := 2 * (A - 1) * M ^ 2 with hkdef
  have hM2 : 0 < M ^ 2 := by positivity
  have hk : M ^ 2 ≤ k := by nlinarith
  have hkpos : 0 < k := by nlinarith
  set s := sqrt (exp 1 / k) * exp (-(k / (2 * M ^ 2))) with hsdef
  have hs : 0 ≤ s := by positivity
  -- the cutoff bound and the optimized tail
  have htail : ∀ x, law q {ω | ENNReal.ofReal k ≤ ((cluster ω x).encard : ℝ≥0∞)} ≤
      ENNReal.ofReal s := by
    intro x
    refine (law_encard_cluster_ge_le_div_mul_sqrt_exp_div q x hM hk).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (div_le_one_of_le₀ (one_le_toReal_chi_le_toReal_iSup q x hM).2 hMpos.le)
  have hint : ∫⁻ ω, (maxClusterIntersection Finset.univ ω : ℝ≥0∞) ∂(law q) ≤
      ENNReal.ofReal (k + N * s) := by
    refine (lintegral_maxClusterIntersection_univ_le_add_sum q (ENNReal.ofReal k)).trans ?_
    calc ENNReal.ofReal k + ∑ x, law q {ω | ENNReal.ofReal k ≤ ((cluster ω x).encard : ℝ≥0∞)}
        ≤ ENNReal.ofReal k + ∑ _x : V, ENNReal.ofReal s := by gcongr with x; exact htail x
      _ = ENNReal.ofReal (k + N * s) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hkpos.le
            (mul_nonneg (Nat.cast_nonneg _) hs)]
  refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real inequality `k + N s ≤ 2 M² A`
  have hexp : exp (-(k / (2 * M ^ 2))) = exp 1 * M ^ 3 / N := by
    have h1 : k / (2 * M ^ 2) = A - 1 := by rw [hkdef]; field_simp
    rw [h1, neg_sub, exp_sub, hAdef, exp_log hRpos, hRdef]
    field_simp
  have hsqrt : sqrt (exp 1 / k) ≤ 2 / (exp 1 * M) := by
    rw [show 2 / (exp 1 * M) = sqrt ((2 / (exp 1 * M)) ^ 2) from
      (sqrt_sq (by positivity)).symm]
    apply sqrt_le_sqrt
    rw [div_pow, div_le_div_iff₀ hkpos (by positivity)]
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have he0 := exp_pos 1
    have he3 : exp 1 * exp 1 ^ 2 ≤ 27 := by nlinarith
    rw [hkdef, mul_pow]
    nlinarith
  have hNs : N * s ≤ 2 * M ^ 2 := by
    calc N * s ≤ N * (2 / (exp 1 * M) * (exp 1 * M ^ 3 / N)) := by
          rw [hsdef, hexp]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt (by positivity)) hNpos.le
      _ = 2 * M ^ 2 := by field_simp
  rw [hkdef]
  linarith

end PercLib.Percolation.Bond
