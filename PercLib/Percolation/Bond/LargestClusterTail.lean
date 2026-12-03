/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs. Mathematical reference: the first-moment argument for the largest component of a
finite random graph (count the vertices in large components, then Markov's inequality and the
layer-cake formula), as in M. Heydenreich and R. van der Hofstad, *Progress in High-Dimensional
Percolation and Random Graphs*, Springer, 2017. No source text or code is copied.
-/
module

public import PercLib.Percolation.Bond.Tightness.Defs
public import PercLib.Percolation.Bond.OptimizedClusterTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The largest component under a uniform power tail at each root

Let `μ` be any probability law on configurations of a finite vertex type `V` with `N` vertices;
no independence or symmetry is assumed. Write `L₁ = max_v |K_v|` for the largest open cluster
(`maxClusterIntersection Finset.univ`). If `μ(|K_v| ≥ k) ≤ C k^{-α}` for every vertex `v` and
every integer `k ≥ 1`, then `μ(L₁ ≥ A N^{1/(1+α)}) ≤ C A^{-(1+α)}` for `A ≥ 1`, and
`E L₁^q ≤ (1 + qC/(1+α-q)) N^{q/(1+α)}` for `0 < q < 1 + α`.

The proof counts the vertices lying in clusters of size at least `k`: if `L₁ ≥ k` there are at
least `k` of them, so Markov's inequality gives `μ(L₁ ≥ k) ≤ C N k^{-(1+α)}`; the moment bound
follows from the layer-cake formula.

## Main results

* `le_card_filter_of_le_maxClusterIntersection_univ`: the deterministic counting step.
* `measure_le_maxClusterIntersection_univ_le`: `μ(L₁ ≥ t) ≤ C N t^{-(1+α)}` for real `t > 0`.
* `measure_maxClusterIntersection_univ_ge_le`: the tail bound at the scale `N^{1/(1+α)}`.
* `lintegral_maxClusterIntersection_univ_rpow_le`: the moment bound.

For independent bonds (`law q`) with `M = max_v χ(v)`, the optimized volume tail at each root
gives exponential bounds:

* `law_le_maxClusterIntersection_univ_le`: `P(L₁ ≥ k) ≤ √e N k^{-3/2} e^{-k/(2M²)}`, `k ≥ M²`.
* `law_le_maxClusterIntersection_univ_le_log`: with `R = N/M³ ≥ √e`,
  `P(L₁ ≥ 2M² log R) ≤ √e (2 log R)^{-3/2}`.
* `law_le_maxClusterIntersection_univ_le_of_le_rpow`: if `M ≤ K N^{1/3}`, then
  `P(L₁ ≥ A N^{2/3}) ≤ √e max(1, K³) A^{-3/2} e^{-A/(2K²)}` for all `A > 0`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The largest cluster `max_v |K_v ∩ V|` is `max_v |K_v|`. -/
theorem maxClusterIntersection_univ_eq [Fintype V] (ω : Config V) :
    maxClusterIntersection Finset.univ ω = Finset.univ.sup fun v => (cluster ω v).ncard := by
  simp [maxClusterIntersection]

/-- **Counting step.** If the largest cluster has at least `k` vertices, then at least `k`
vertices lie in clusters of size at least `k`. -/
theorem le_card_filter_of_le_maxClusterIntersection_univ [Fintype V] [DecidableEq V]
    [Nonempty V] {ω : Config V} {k : ℕ} (h : k ≤ maxClusterIntersection Finset.univ ω) :
    k ≤ (Finset.univ.filter fun v => k ≤ (cluster ω v).ncard).card := by
  classical
  rw [maxClusterIntersection_univ_eq] at h
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun v => (cluster ω v).ncard)
  rw [hv] at h
  have hsub : (cluster ω v).toFinset ⊆
      Finset.univ.filter fun w => k ≤ (cluster ω w).ncard := by
    intro w hw
    rw [Set.mem_toFinset] at hw
    have hcl : cluster ω w = cluster ω v := by
      ext y
      simp only [cluster, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨fun hy => hw.trans hy, fun hy => hw.symm.trans hy⟩
    simp [hcl, h]
  calc k ≤ (cluster ω v).ncard := h
    _ = (cluster ω v).toFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ _ := Finset.card_le_card hsub

/-- On a finite vertex type every set of configurations is measurable. -/
theorem measurableSet_of_finite [Finite V] (s : Set (Config V)) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

/-- **Markov step.** `k · μ(L₁ ≥ k) ≤ ∑_v μ(|K_v| ≥ k)`. -/
theorem natCast_mul_measure_le_maxClusterIntersection_univ_le [Fintype V] [Nonempty V]
    (μ : Measure (Config V)) (k : ℕ) :
    (k : ℝ≥0∞) * μ {ω | k ≤ maxClusterIntersection Finset.univ ω} ≤
      ∑ v, μ {ω | k ≤ (cluster ω v).ncard} := by
  classical
  have hpt : ∀ ω : Config V,
      (k : ℝ≥0∞) * {ω : Config V | k ≤ maxClusterIntersection Finset.univ ω}.indicator 1 ω ≤
      ∑ v : V, {ω : Config V | k ≤ (cluster ω v).ncard}.indicator 1 ω := by
    intro ω
    by_cases hω : k ≤ maxClusterIntersection Finset.univ ω
    · rw [Set.indicator_of_mem (by exact hω), Pi.one_apply, mul_one]
      have hsum : ∑ v : V, {ω : Config V | k ≤ (cluster ω v).ncard}.indicator
          (1 : Config V → ℝ≥0∞) ω =
          ((Finset.univ.filter fun v => k ≤ (cluster ω v).ncard).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : k ≤ (cluster ω v).ncard
        · simp [hv]
        · simp [hv]
      rw [hsum]
      exact_mod_cast le_card_filter_of_le_maxClusterIntersection_univ hω
    · rw [Set.indicator_of_notMem (by exact hω), mul_zero]
      exact bot_le
  calc (k : ℝ≥0∞) * μ {ω | k ≤ maxClusterIntersection Finset.univ ω}
      = ∫⁻ ω, (k : ℝ≥0∞) * {ω | k ≤ maxClusterIntersection Finset.univ ω}.indicator 1 ω ∂μ := by
        rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_of_finite _)),
          lintegral_indicator_one (measurableSet_of_finite _)]
    _ ≤ ∫⁻ ω, ∑ v, {ω | k ≤ (cluster ω v).ncard}.indicator 1 ω ∂μ := lintegral_mono hpt
    _ = ∑ v, μ {ω | k ≤ (cluster ω v).ncard} := by
        rw [lintegral_finsetSum _ fun v _ => measurable_one.indicator (measurableSet_of_finite _)]
        exact Finset.sum_congr rfl fun v _ => lintegral_indicator_one (measurableSet_of_finite _)

/-- **Tail of the largest cluster at every real level.** Under `μ(|K_v| ≥ k) ≤ C k^{-α}` for all
`v` and integers `k ≥ 1`, `μ(L₁ ≥ t) ≤ C N t^{-(1+α)}` for every real `t > 0`. -/
theorem measure_le_maxClusterIntersection_univ_le [Fintype V] [Nonempty V]
    (μ : Measure (Config V)) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (htail : ∀ (v : V) (k : ℕ), 1 ≤ k →
      μ {ω | k ≤ (cluster ω v).ncard} ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-α)))
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ENNReal.ofReal (C * Fintype.card V * t ^ (-(1 + α))) := by
  set k := ⌈t⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht).ne'
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have htk : t ≤ k := Nat.le_ceil t
  have hset : {ω : Config V | t ≤ (maxClusterIntersection Finset.univ ω : ℝ)} =
      {ω : Config V | k ≤ maxClusterIntersection Finset.univ ω} := by
    ext ω; simp [hk, Nat.ceil_le]
  rw [hset]
  have hmark := natCast_mul_measure_le_maxClusterIntersection_univ_le μ k
  have hsum : ∑ v : V, μ {ω : Config V | k ≤ (cluster ω v).ncard} ≤
      ENNReal.ofReal (Fintype.card V * (C * (k : ℝ) ^ (-α))) := by
    calc ∑ v, μ {ω | k ≤ (cluster ω v).ncard}
        ≤ ∑ _v : V, ENNReal.ofReal (C * (k : ℝ) ^ (-α)) :=
          Finset.sum_le_sum fun v _ => htail v k hk1
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ (Fintype.card V : ℝ) by positivity),
            ENNReal.ofReal_natCast]
  have hle : μ {ω : Config V | k ≤ maxClusterIntersection Finset.univ ω} ≤
      ENNReal.ofReal (C * Fintype.card V * (k : ℝ) ^ (-(1 + α))) := by
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk1)
    have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have h1 : μ {ω : Config V | k ≤ maxClusterIntersection Finset.univ ω} ≤
        ENNReal.ofReal (Fintype.card V * (C * (k : ℝ) ^ (-α))) / k :=
      (ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt)).2
        (by rw [mul_comm]; exact hmark.trans hsum)
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hkpos]
    congr 1
    rw [Real.rpow_neg hkpos.le, Real.rpow_neg hkpos.le, Real.rpow_add hkpos, Real.rpow_one]
    field_simp
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht htk (by linarith))
    (by positivity)

/-- **JZ89, tail.** With `N = |V|`, for every `A ≥ 1`,
`μ(L₁ ≥ A N^{1/(1+α)}) ≤ C A^{-(1+α)}`. -/
theorem measure_maxClusterIntersection_univ_ge_le [Fintype V] [Nonempty V]
    (μ : Measure (Config V)) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (htail : ∀ (v : V) (k : ℕ), 1 ≤ k →
      μ {ω | k ≤ (cluster ω v).ncard} ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-α)))
    {A : ℝ} (hA : 1 ≤ A) :
    μ {ω | A * (Fintype.card V : ℝ) ^ (1 / (1 + α)) ≤
        (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ENNReal.ofReal (C * A ^ (-(1 + α))) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ha : 0 < (Fintype.card V : ℝ) ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hN _
  refine (measure_le_maxClusterIntersection_univ_le μ hα hC htail
    (mul_pos (by linarith) ha)).trans (le_of_eq ?_)
  congr 1
  have h1 : (0 : ℝ) < 1 + α := by linarith
  rw [Real.mul_rpow (by linarith) ha.le, ← Real.rpow_mul hN.le,
    show 1 / (1 + α) * -(1 + α) = -1 by field_simp, Real.rpow_neg_one]
  field_simp

/-- The integrand bound used for the moment estimate: for `t > 0`, with `a = N^{1/(1+α)}`,
`μ(L₁ > t) t^{q-1}` is at most `t^{q-1}` and at most `C N t^{q-2-α}`. -/
private theorem measure_lt_mul_le [Fintype V] [Nonempty V]
    {μ : Measure (Config V)} [IsProbabilityMeasure μ] {α C q : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (htail : ∀ (v : V) (k : ℕ), 1 ≤ k →
      μ {ω | k ≤ (cluster ω v).ncard} ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-α)))
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t < (maxClusterIntersection Finset.univ ω : ℝ)} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (t ^ (q - 1)) ∧
    μ {ω | t < (maxClusterIntersection Finset.univ ω : ℝ)} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (C * Fintype.card V * t ^ (q - 2 - α)) := by
  refine ⟨mul_le_of_le_one_left (by positivity) prob_le_one, ?_⟩
  have hsub : {ω : Config V | t < (maxClusterIntersection Finset.univ ω : ℝ)} ⊆
      {ω : Config V | t ≤ (maxClusterIntersection Finset.univ ω : ℝ)} :=
    fun ω (h : t < (maxClusterIntersection Finset.univ ω : ℝ)) =>
      show t ≤ (maxClusterIntersection Finset.univ ω : ℝ) from h.le
  calc _ ≤ ENNReal.ofReal (C * Fintype.card V * t ^ (-(1 + α))) * ENNReal.ofReal (t ^ (q - 1)) :=
        mul_le_mul_left ((measure_mono hsub).trans
          (measure_le_maxClusterIntersection_univ_le μ hα hC htail ht)) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht]
        congr 3; ring

/-- **JZ89, moments.** With `N = |V|`, for every `0 < q < 1 + α`,
`E L₁^q ≤ (1 + qC/(1+α-q)) N^{q/(1+α)}`. -/
theorem lintegral_maxClusterIntersection_univ_rpow_le [Fintype V] [Nonempty V]
    (μ : Measure (Config V)) [IsProbabilityMeasure μ] {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (htail : ∀ (v : V) (k : ℕ), 1 ≤ k →
      μ {ω | k ≤ (cluster ω v).ncard} ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-α)))
    {q : ℝ} (hq : 0 < q) (hqα : q < 1 + α) :
    ∫⁻ ω, ENNReal.ofReal ((maxClusterIntersection Finset.univ ω : ℝ) ^ q) ∂μ ≤
      ENNReal.ofReal ((1 + q * C / (1 + α - q)) * (Fintype.card V : ℝ) ^ (q / (1 + α))) := by
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hNdef
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  set a : ℝ := N ^ (1 / (1 + α)) with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos hN _
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have haN : a ^ (1 + α) = N := by
    rw [hadef, ← Real.rpow_mul hN.le, show 1 / (1 + α) * (1 + α) = 1 by field_simp,
      Real.rpow_one]
  have haq : a ^ q = N ^ (q / (1 + α)) := by
    rw [hadef, ← Real.rpow_mul hN.le]; congr 1; field_simp
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall fun ω => by
      positivity) (measurable_of_finite _).aemeasurable hq,
    ← Set.Ioc_union_Ioi_eq_Ioi ha.le, lintegral_union measurableSet_Ioi
      (Set.Ioc_disjoint_Ioi le_rfl)]
  -- the two pieces
  have hfirst : ∫⁻ t in Ioc 0 a, μ {ω : Config V | t < (maxClusterIntersection Finset.univ ω : ℝ)} *
      ENNReal.ofReal (t ^ (q - 1)) ≤ ENNReal.ofReal (a ^ q / q) := by
    calc _ ≤ ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ (q - 1)) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            (measure_lt_mul_le hα hC htail ht.1).1
      _ = ENNReal.ofReal (∫ t in Ioc 0 a, t ^ (q - 1)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
          · exact (ae_restrict_iff' measurableSet_Ioc).2
              (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)
      _ = ENNReal.ofReal (a ^ q / q) := by
          rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by linarith))]
          congr 1
          rw [sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
  have hsecond : ∫⁻ t in Ioi a, μ {ω : Config V | t < (maxClusterIntersection Finset.univ ω : ℝ)} *
      ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (C * N * (a ^ (q - 1 - α) / (1 + α - q))) := by
    have hexp : q - 2 - α < -1 := by linarith
    calc _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (C * N * t ^ (q - 2 - α)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht =>
            (measure_lt_mul_le hα hC htail (ha.trans ht)).2
      _ = ENNReal.ofReal (∫ t in Ioi a, C * N * t ^ (q - 2 - α)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_Ioi_rpow_of_lt hexp ha).const_mul _
          · exact (ae_restrict_iff' measurableSet_Ioi).2
              (Filter.Eventually.of_forall fun t ht =>
                mul_nonneg (by positivity) (Real.rpow_nonneg (ha.trans ht).le _))
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp ha]
          congr 2
          rw [show q - 2 - α + 1 = q - 1 - α by ring, neg_div, ← div_neg]
          congr 1; ring
  refine (mul_le_mul_right (add_le_add hfirst hsecond) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))),
    ← ENNReal.ofReal_mul hq.le, ← haq]
  congr 1
  have hsplit : a ^ (q - 1 - α) * N = a ^ q := by
    rw [← haN, ← Real.rpow_add ha]; congr 1; ring
  have hne : 1 + α - q ≠ 0 := by linarith
  calc q * (a ^ q / q + C * N * (a ^ (q - 1 - α) / (1 + α - q)))
      = a ^ q + q * C * (a ^ (q - 1 - α) * N) / (1 + α - q) := by
        field_simp
    _ = (1 + q * C / (1 + α - q)) * a ^ q := by
        rw [hsplit]; field_simp

/-! ### Independent bonds: exponential tails from the susceptibility -/

/-- **Markov step at a real level.** For real `k > 0`,
`k · μ(L₁ ≥ k) ≤ ∑_v μ(|K_v| ≥ k)`. -/
theorem ofReal_mul_measure_le_maxClusterIntersection_univ_le [Fintype V] [Nonempty V]
    (μ : Measure (Config V)) (k : ℝ) :
    ENNReal.ofReal k * μ {ω | k ≤ (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ∑ v, μ {ω | ENNReal.ofReal k ≤ ((cluster ω v).encard : ℝ≥0∞)} := by
  set n := ⌈k⌉₊ with hn
  have hset : {ω : Config V | k ≤ (maxClusterIntersection Finset.univ ω : ℝ)} =
      {ω : Config V | n ≤ maxClusterIntersection Finset.univ ω} := by
    ext ω; simp [hn, Nat.ceil_le]
  have hkn : ENNReal.ofReal k ≤ n := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil k)
  rw [hset]
  refine (mul_le_mul_left hkn _).trans
    ((natCast_mul_measure_le_maxClusterIntersection_univ_le μ n).trans
      (Finset.sum_le_sum fun v _ => measure_mono fun ω (hω : n ≤ (cluster ω v).ncard) => ?_))
  change ENNReal.ofReal k ≤ ((cluster ω v).encard : ℝ≥0∞)
  rw [← (Set.toFinite (cluster ω v)).cast_ncard_eq, ENat.toENNReal_coe]
  exact hkn.trans (by exact_mod_cast hω)

/-- On a finite vertex type the susceptibility is at most the number of vertices. -/
theorem chi_le_card [Fintype V] (q : Sym2 V → unitInterval) (x : V) :
    chi q x ≤ Fintype.card V := by
  calc chi q x ≤ ∫⁻ _ω, (Fintype.card V : ℝ≥0∞) ∂(law q) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENat.toENNReal_coe, ← ENat.card_eq_coe_fintype_card]
        exact ENat.toENNReal_le.2 Set.encard_le_card
    _ = Fintype.card V := by simp

/-- On a finite vertex type the largest susceptibility is finite. -/
theorem iSup_chi_ne_top [Fintype V] (q : Sym2 V → unitInterval) : (⨆ x, chi q x) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top (Fintype.card V)) (iSup_le (chi_le_card q))

/-- The largest susceptibility is at least one. -/
theorem one_le_toReal_iSup_chi [Fintype V] [Nonempty V] (q : Sym2 V → unitInterval) :
    1 ≤ (⨆ x, chi q x).toReal :=
  let o : V := Classical.arbitrary V
  (one_le_toReal_chi_le_toReal_iSup q o (iSup_chi_ne_top q)).1.trans
    (one_le_toReal_chi_le_toReal_iSup q o (iSup_chi_ne_top q)).2

/-- **Exponential tail of the largest cluster.** For independent bonds on `N` vertices, with
`M = max_v χ(v)`, every real `k ≥ M²` satisfies `P(L₁ ≥ k) ≤ √e N k^{-3/2} e^{-k/(2M²)}`. -/
theorem law_le_maxClusterIntersection_univ_le [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval) {k : ℝ} (hk : (⨆ x, chi q x).toReal ^ 2 ≤ k) :
    law q {ω | k ≤ (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1) * Fintype.card V * k ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(k / (2 * (⨆ x, chi q x).toReal ^ 2)))) := by
  set M := (⨆ x, chi q x).toReal with hM
  have hM1 : 1 ≤ M := one_le_toReal_iSup_chi q
  have hkpos : 0 < k := by nlinarith
  set E := Real.exp (-(k / (2 * M ^ 2))) with hE
  have hroot : ∀ v, law q {ω | ENNReal.ofReal k ≤ ((cluster ω v).encard : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1 / k) * E) := by
    intro v
    refine (law_encard_cluster_ge_le_div_mul_sqrt_exp_div q v (iSup_chi_ne_top q) hk).trans
      (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h1, h2⟩ := one_le_toReal_chi_le_toReal_iSup q v (iSup_chi_ne_top q)
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 h2)
  have hsum := (ofReal_mul_measure_le_maxClusterIntersection_univ_le (law q) k).trans
    (Finset.sum_le_sum fun v _ => hroot v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hsum
  have hk0 : ENNReal.ofReal k ≠ 0 := by simpa using hkpos
  have h1 := (ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl ENNReal.ofReal_ne_top)).2 hsum
  refine h1.trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hkpos]
  congr 1
  rw [Real.sqrt_div (Real.exp_pos 1).le, Real.rpow_neg hkpos.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  field_simp

/-- **Largest cluster at the logarithmic scale.** With `M = max_v χ(v)` and `R = N/M³ ≥ √e`,
`P(L₁ ≥ 2M² log R) ≤ √e (2 log R)^{-3/2}`. -/
theorem law_le_maxClusterIntersection_univ_le_log [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval)
    (hR : Real.sqrt (Real.exp 1) ≤ Fintype.card V / (⨆ x, chi q x).toReal ^ 3) :
    law q {ω | 2 * (⨆ x, chi q x).toReal ^ 2 *
        Real.log (Fintype.card V / (⨆ x, chi q x).toReal ^ 3) ≤
          (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1) /
        (2 * Real.log (Fintype.card V / (⨆ x, chi q x).toReal ^ 3)) ^ (3 / 2 : ℝ)) := by
  set M := (⨆ x, chi q x).toReal with hM
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  set R := N / M ^ 3 with hRdef
  have hM1 : 1 ≤ M := one_le_toReal_iSup_chi q
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hRpos : 0 < R := by positivity
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  have hlog : 1 / 2 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hRpos, ← hsqrt]; exact hR
  have hk : M ^ 2 ≤ 2 * M ^ 2 * Real.log R := by nlinarith
  refine (law_le_maxClusterIntersection_univ_le q hk).trans_eq ?_
  congr 1
  have hl : 0 < 2 * Real.log R := by linarith
  have hexp : Real.exp (-(2 * M ^ 2 * Real.log R / (2 * M ^ 2))) = M ^ 3 / N := by
    rw [show 2 * M ^ 2 * Real.log R / (2 * M ^ 2) = Real.log R by field_simp,
      Real.exp_neg, Real.exp_log hRpos, hRdef, inv_div]
  rw [hexp, show 2 * M ^ 2 * Real.log R = (2 * Real.log R) * M ^ 2 by ring,
    Real.mul_rpow hl.le (by positivity), Real.rpow_neg hl.le,
    Real.rpow_neg (sq_nonneg M), ← Real.rpow_natCast M 2, ← Real.rpow_mul hMpos.le]
  have h3 : M ^ ((2 : ℕ) * (3 / 2 : ℝ)) = M ^ 3 := by
    rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3]
  have : 0 < (2 * Real.log R) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hl _
  field_simp
  rfl

/-- **Largest cluster in a critical window.** If `M = max_v χ(v) ≤ K N^{1/3}` with `K > 0`,
then `P(L₁ ≥ A N^{2/3}) ≤ √e max(1, K³) A^{-3/2} e^{-A/(2K²)}` for all `A > 0`. -/
theorem law_le_maxClusterIntersection_univ_le_of_le_rpow [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval) {K : ℝ} (hK : 0 < K)
    (hMK : (⨆ x, chi q x).toReal ≤ K * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) {A : ℝ} (hA : 0 < A) :
    law q {ω | A * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤
        (maxClusterIntersection Finset.univ ω : ℝ)} ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1) * max 1 (K ^ 3) * A ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(A / (2 * K ^ 2)))) := by
  set M := (⨆ x, chi q x).toReal with hM
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  have hM1 : 1 ≤ M := one_le_toReal_iSup_chi q
  have hNpos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  have hN13 : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN23 : N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  rcases lt_or_ge A (K ^ 2) with hAK | hAK
  · -- the bound is at least one
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK3 : (K ^ 2) ^ (-(3 / 2 : ℝ)) = (K ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast K 2, ← Real.rpow_mul hK.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hApow : (K ^ 3)⁻¹ ≤ A ^ (-(3 / 2 : ℝ)) :=
      hK3 ▸ Real.rpow_le_rpow_of_nonpos hA hAK.le (by norm_num)
    have hexp : Real.exp (-(1 / 2)) ≤ Real.exp (-(A / (2 * K ^ 2))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
    calc (1 : ℝ) = Real.exp (1 / 2) * K ^ 3 * (K ^ 3)⁻¹ * Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := by
          rw [hsqrt]
          gcongr
          exact le_max_right _ _
  · have hk : M ^ 2 ≤ A * N ^ (2 / 3 : ℝ) := by
      rw [hN23]
      calc M ^ 2 ≤ (K * N ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
        _ = K ^ 2 * (N ^ (1 / 3 : ℝ)) ^ 2 := by ring
        _ ≤ A * (N ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
    refine (law_le_maxClusterIntersection_univ_le q hk).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (A * N ^ (2 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) = A ^ (-(3 / 2 : ℝ)) * N⁻¹ := by
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hNpos.le,
        show (2 / 3 : ℝ) * -(3 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have hexp : Real.exp (-(A * N ^ (2 / 3 : ℝ) / (2 * M ^ 2))) ≤
        Real.exp (-(A / (2 * K ^ 2))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have : M ^ 2 ≤ K ^ 2 * N ^ (2 / 3 : ℝ) := by
        rw [hN23]
        calc M ^ 2 ≤ (K * N ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
          _ = _ := by ring
      nlinarith
    rw [hpow]
    calc Real.sqrt (Real.exp 1) * N * (A ^ (-(3 / 2 : ℝ)) * N⁻¹) *
          Real.exp (-(A * N ^ (2 / 3 : ℝ) / (2 * M ^ 2)))
        = Real.sqrt (Real.exp 1) * 1 * A ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(A * N ^ (2 / 3 : ℝ) / (2 * M ^ 2))) := by
          field_simp
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _

end PercLib.Percolation.Bond
