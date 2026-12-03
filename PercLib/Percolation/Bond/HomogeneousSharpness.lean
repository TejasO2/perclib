/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.Sharpness
public import PercLib.Percolation.Bond.SharpnessThreshold
public import PercLib.Percolation.Bond.Homogeneous.Defs

/-!
# Sharpness in the homogeneous bond probability

Homogeneous nearest-neighbour bond percolation on a graph `G` with edge probability `p` is the
intensity model with kernel the edge indicator of `G` at `β = -log(1 - p)`. For this kernel
every bond probability is `p` times the kernel, so the wired derivative formula gives, above
the threshold, the differential inequality `f'(p) ≥ (1 - f(p))/(p(1 - p))` for the escape
probability `f` from a finite set. Integration and exhaustion give the density bound
`θ(p) ≥ (p - p_c)/(p(1 - p_c))` (Heydenreich–van der Hofstad, *Progress in high-dimensional
percolation and random graphs*, Section 3.2 and its errata, in the probability parameter).

Here `θ(p)` is the law of `{|K_o| = ∞}` under `homogeneousProfile G p` (with `p` clamped
to `[0,1]`), and `p_c = inf ({p ∈ [0,1] | θ(p) > 0} ∪ {1})`.

## Main results

* `SimpleGraph.Connected.countable`: a connected locally finite graph has countably many
  vertices.
* `intensityProfile_indicator_edgeSet_toNNReal`, `homogeneousProfile_eq_intensityProfile`:
  the parameter change `p = 1 - e^{-β}`.
* `law_escape_derivative_ge_of_zero_or_one`: the finite-size differential inequality for a
  `{0,1}`-valued kernel, with `1 - e^{-β}` in place of `β`.
* `div_le_law_real_cluster_infinite_of_pos`: `θ(t) > 0`, `0 < t < p < 1` give
  `θ(p) ≥ (p - t)/(p(1 - t))`.
* `div_le_law_real_cluster_infinite_homogeneous`: the bound `θ(p) ≥ (p - p_c)/(p(1 - p_c))`
  on `p_c < p ≤ 1` for a transitive locally finite graph.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- **A connected locally finite graph is countable**: every vertex is joined to a fixed one
by a walk of some length, and the endpoints of walks of a given length form a finite set. -/
theorem SimpleGraph.Connected.countable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.Connected) : Countable V := by
  obtain ⟨o⟩ := h.nonempty
  let S : ℕ → Set V := fun n => {v | ∃ w : G.Walk v o, w.length = n}
  have hfin : ∀ n, (S n).Finite := by
    intro n
    induction n with
    | zero =>
      refine (Set.finite_singleton o).subset ?_
      rintro v ⟨w, hw⟩
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
    | succ n ih =>
      refine (ih.biUnion fun u _ => (G.neighborSet u).toFinite).subset ?_
      rintro v ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | cons hadj w' =>
        exact Set.mem_biUnion (x := _) ⟨w', by simpa using hw⟩
          ((G.mem_neighborSet _ _).2 hadj.symm)
  have hcov : (Set.univ : Set V) = ⋃ n, S n := by
    ext v
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨w⟩ := h.preconnected v o
    exact ⟨w.length, w, rfl⟩
  exact Set.countable_univ_iff.1 (hcov ▸ Set.countable_iUnion fun n => (hfin n).countable)

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-! ### The parameter change -/

open Classical in
/-- The intensity model with the edge-indicator kernel of `G` at `β = r ≥ 0` is homogeneous
percolation on `G` with edge probability `1 - e^{-r}`. -/
theorem intensityProfile_indicator_edgeSet_toNNReal (G : SimpleGraph V) {r : ℝ} (hr : 0 ≤ r) :
    intensityProfile (G.edgeSet.indicator 1) r.toNNReal =
      homogeneousProfile G (projIcc 0 1 zero_le_one (1 - Real.exp (-r))) := by
  have h0 : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have h1 : 1 - Real.exp (-r) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  funext e
  apply Subtype.ext
  rw [intensityProfile_toNNReal_coe _ hr, projIcc_of_mem _ ⟨h0, h1⟩]
  by_cases he : e ∈ G.edgeSet
  · simp [homogeneousProfile, he]
  · simp [homogeneousProfile, he]

/-- For `0 ≤ s < 1`, homogeneous percolation with edge probability `s` is the edge-indicator
intensity model at `β = -log(1 - s)`. -/
theorem homogeneousProfile_eq_intensityProfile (G : SimpleGraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    homogeneousProfile G (projIcc 0 1 zero_le_one s) =
      intensityProfile (G.edgeSet.indicator 1) (-Real.log (1 - s)).toNNReal := by
  rw [intensityProfile_indicator_edgeSet_toNNReal G
    (neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))), neg_neg,
    Real.exp_log (by linarith), sub_sub_cancel]

/-- The edge indicator of a locally finite graph has summable rows. -/
theorem summable_indicator_edgeSet (G : SimpleGraph V) [G.LocallyFinite] (u : V) :
    Summable fun v => ((G.edgeSet.indicator (1 : Sym2 V → ℝ≥0) s(u, v) : ℝ≥0) : ℝ) := by
  refine summable_of_ne_finset_zero (s := G.neighborFinset u) fun v hv => ?_
  have : s(u, v) ∉ G.edgeSet := by simpa using hv
  simp [Set.indicator_of_notMem this]

/-- A vertex-transitive graph has a transitive edge-indicator kernel. -/
theorem indicator_edgeSet_transitive (G : SimpleGraph V)
    (hT : ∀ x y : V, ∃ σ : G ≃g G, σ x = y) :
    ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧
      ∀ e, G.edgeSet.indicator (1 : Sym2 V → ℝ≥0) (Sym2.map σ e) =
        G.edgeSet.indicator 1 e := by
  intro x y
  obtain ⟨σ, hσ⟩ := hT x y
  refine ⟨σ.toEquiv, hσ, fun e => ?_⟩
  have h : Sym2.map σ.toEquiv e ∈ G.edgeSet ↔ e ∈ G.edgeSet := σ.map_mem_edgeSet_iff
  by_cases he : e ∈ G.edgeSet
  · rw [Set.indicator_of_mem he, Set.indicator_of_mem (h.2 he)]
    rfl
  · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem (mt h.1 he)]

/-! ### The differential inequality for a `{0,1}`-valued kernel -/

variable [Countable V]

open Classical in
/-- **Finite-size differential inequality, `{0,1}`-valued kernel.** If `J` takes only the
values `0` and `1` and every `Φ_β(o,T)` with `o ∈ T ⊆ Λ` is at least `m`, then
`f'(β) ≥ (1 - f(β))/(1 - e^{-β}) · m`. -/
theorem law_escape_derivative_ge_of_zero_or_one (J : Sym2 V → ℝ≥0)
    (hJ01 : ∀ e, J e = 0 ∨ J e = 1) (Λ : Finset V) {o : V} (ho : o ∈ Λ) {β : ℝ} (hβ : 0 < β)
    {m : ℝ}
    (hm : ∀ T ∈ Λ.powerset.filter (fun T => o ∈ T),
      m ≤ ∑ u ∈ T, (law (intensityProfile J β.toNNReal)).real
          (localConn (T : Set V) o u) *
        ∑' v, if v ∈ T then 0 else (intensityProfile J β.toNNReal s(u, v) : ℝ)) :
    (1 - (law (intensityProfile J β.toNNReal)).real {ω | ¬ cluster ω o ⊆ Λ}) /
        (1 - Real.exp (-β)) * m ≤
      ∑ T ∈ Λ.powerset.filter (fun T => o ∈ T),
        (law (intensityProfile J β.toNNReal)).real
            {ω | {v | v ∈ (Λ : Set V) ∧ cluster ω v ⊆ Λ} = (T : Set V)} *
          ∑ u ∈ T, (law (intensityProfile J β.toNNReal)).real
              (localConn (T : Set V) o u) *
            ∑' v, if v ∈ T then 0 else (J s(u, v) : ℝ) := by
  have hp : 0 < 1 - Real.exp (-β) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hβ)
    linarith
  rw [← sum_law_unexplored_eq _ Λ ho, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [div_le_iff₀' hp]
  refine (hm T hT).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun v => ?_
  split_ifs
  · simp
  · rw [intensityProfile_toNNReal_coe J hβ.le]
    rcases hJ01 s(u, v) with h | h <;> simp [h]

/-! ### The density bound -/

open Classical in
/-- **Density bound from a percolating parameter.** On a transitive locally finite graph, if
`θ(t) > 0` and `0 < t < p < 1`, then `θ(p) ≥ (p - t)/(p(1 - t))`. -/
theorem div_le_law_real_cluster_infinite_of_pos (G : SimpleGraph V) [G.LocallyFinite]
    (hT : ∀ x y : V, ∃ σ : G ≃g G, σ x = y) (o : V) {t p : ℝ} (ht : 0 < t) (htp : t < p)
    (hp : p < 1)
    (hθ : 0 < law (homogeneousProfile G (projIcc 0 1 zero_le_one t))
      {ω | (cluster ω o).Infinite}) :
    (p - t) / (p * (1 - t)) ≤
      (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
        {ω | (cluster ω o).Infinite} := by
  set J : Sym2 V → ℝ≥0 := G.edgeSet.indicator 1 with hJdef
  have hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ) := summable_indicator_edgeSet G
  have hT' := indicator_edgeSet_transitive G hT
  have hJ01 : ∀ e, J e = 0 ∨ J e = 1 := fun e => by
    by_cases he : e ∈ G.edgeSet <;> simp [J, he]
  set β : ℝ → ℝ := fun s => -Real.log (1 - s) with hβdef
  have hprof : ∀ s, 0 ≤ s → s < 1 →
      homogeneousProfile G (projIcc 0 1 zero_le_one s) = intensityProfile J (β s).toNNReal :=
    fun s hs0 hs1 => homogeneousProfile_eq_intensityProfile G hs0 hs1
  have hβpos : ∀ s, 0 < s → s < 1 → 0 < β s := fun s hs0 hs1 =>
    neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have hexpβ : ∀ s, s < 1 → 1 - Real.exp (-β s) = s := fun s hs1 => by
    simp only [β, neg_neg]
    rw [Real.exp_log (by linarith)]
    ring
  have hβd : ∀ s, s < 1 → HasDerivAt β (1 / (1 - s)) s := fun s hs1 => by
    have h := ((hasDerivAt_id s).const_sub 1).log (by simp; linarith)
    refine h.neg.congr_deriv ?_
    simp only [id]
    ring
  -- Above `t` no finite set contracts.
  have hflux : ∀ s, t ≤ s → s < 1 → ∀ T : Finset V, o ∈ T →
      1 ≤ boundaryFlux (intensityProfile J (β s).toNNReal) T o := by
    intro s hts hs1 T hoT
    by_contra hlt
    rw [not_le] at hlt
    have hchi := (chi_lt_top_iff_exists_boundaryFlux_lt_one J hT' hJ o _).2 ⟨T, hoT, hlt⟩
    have h0 := law_cluster_infinite_eq_zero_of_chi_ne_top _ o hchi.ne
    rw [← hprof s (ht.le.trans hts) hs1] at h0
    have hmono := law_cluster_infinite_mono
      (homogeneousProfile_mono G (monotone_projIcc zero_le_one hts)) o
    rw [h0] at hmono
    exact absurd hθ (not_lt.2 hmono)
  -- The bound for every finite set.
  have key : ∀ Λ : Finset V, o ∈ Λ → (p - t) / (p * (1 - t)) ≤
      (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
        {ω | ¬ cluster ω o ⊆ Λ} := by
    intro Λ hoΛ
    set f : ℝ → ℝ := fun b => (law (intensityProfile J b.toNNReal)).real
      {ω | ¬ cluster ω o ⊆ Λ} with hfdef
    set D : ℝ → ℝ := fun b => ∑ T ∈ Λ.powerset.filter (fun T => o ∈ T),
        (law (intensityProfile J b.toNNReal)).real
            {ω | {v | v ∈ (Λ : Set V) ∧ cluster ω v ⊆ Λ} = (T : Set V)} *
          ∑ u ∈ T, (law (intensityProfile J b.toNNReal)).real
              (localConn (T : Set V) o u) *
            ∑' v, if v ∈ T then 0 else (J s(u, v) : ℝ) with hDdef
    have hg : ∀ s, 0 ≤ s → s < 1 → f (β s) =
        (law (homogeneousProfile G (projIcc 0 1 zero_le_one s))).real
          {ω | ¬ cluster ω o ⊆ Λ} := fun s hs0 hs1 => by
      rw [hprof s hs0 hs1]
    have hder : ∀ s, 0 < s → s < 1 → HasDerivAt (fun s => f (β s)) (D (β s) * (1 / (1 - s))) s :=
      fun s hs0 hs1 => (hasDerivAt_law_escape J hJ Λ hoΛ (hβpos s hs0 hs1)).comp s (hβd s hs1)
    have hineq : ∀ s, t ≤ s → s < 1 →
        (1 - f (β s)) / (s * (1 - s)) ≤ D (β s) * (1 / (1 - s)) := by
      intro s hts hs1
      have hs0 : 0 < s := ht.trans_le hts
      have h := law_escape_derivative_ge_of_zero_or_one J hJ01 Λ hoΛ (hβpos s hs0 hs1)
        (m := 1) fun T hT => by
          have h1 := hflux s hts hs1 T (Finset.mem_filter.1 hT).2
          rw [boundaryFlux_eq_ofReal J hJ, ENNReal.one_le_ofReal] at h1
          exact h1
      rw [mul_one, hexpβ s hs1] at h
      rw [← div_div, div_eq_mul_one_div (_ / s)]
      exact mul_le_mul_of_nonneg_right h (one_div_pos.2 (by linarith)).le
    have hint := one_sub_le_mul_of_hasDerivAt ht htp.le hp (g := fun s => f (β s))
      (fun s hs => (hder s (ht.trans_le hs.1) (hs.2.trans_lt hp)).continuousAt.continuousWithinAt)
      (fun s hs => ⟨hder s (ht.trans hs.1) (hs.2.trans hp), hineq s hs.1.le (hs.2.trans hp)⟩)
    simp only [hg t ht.le (htp.trans hp), hg p (ht.trans htp).le hp] at hint
    have hp0 : 0 < p := ht.trans htp
    have hfac : 0 ≤ t * (1 - p) / (p * (1 - t)) := by
      have : 0 < 1 - t := by linarith
      have : 0 < 1 - p := by linarith
      positivity
    have h1 : 1 - (law (homogeneousProfile G (projIcc 0 1 zero_le_one t))).real
        {ω | ¬ cluster ω o ⊆ Λ} ≤ 1 := sub_le_self _ measureReal_nonneg
    have e : (p - t) / (p * (1 - t)) = 1 - t * (1 - p) / (p * (1 - t)) := by
      have : 1 - t ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h1 hfac]
  -- Exhaustion.
  obtain ⟨S, hS, hcov⟩ := exists_finset_exhaustion (V := V)
  have hΛ : Monotone fun n => insert o (S n) := fun m n h => Finset.insert_subset_insert o (hS h)
  have h := law_cluster_infinite_ge_of_escape (homogeneousProfile G (projIcc 0 1 zero_le_one p))
    hΛ (fun v => (hcov v).imp fun n hn => Finset.mem_insert_of_mem hn) o
    (c := ENNReal.ofReal ((p - t) / (p * (1 - t)))) fun n => by
      have hk := key (insert o (S n)) (Finset.mem_insert_self o _)
      rw [← setOf_not_cluster_subset_eq_iUnion_conn]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hk
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

open Classical in
/-- **Density bound in the homogeneous bond probability.** Let `G` be a transitive locally
finite graph with countably many vertices, `θ(p)` the probability that the cluster of `o`
is infinite at edge probability `p`, and `p_c = inf ({p ∈ [0,1] | θ(p) > 0} ∪ {1})`. If
`p_c < 1`, then `θ(p) ≥ (p - p_c)/(p(1 - p_c))` for `p_c < p ≤ 1`. -/
theorem div_le_law_real_cluster_infinite_homogeneous (G : SimpleGraph V) [G.LocallyFinite]
    (hT : ∀ x y : V, ∃ σ : G ≃g G, σ x = y) (o : V)
    (hpc : sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1}) < 1)
    {p : ℝ}
    (hp : sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1}) < p)
    (hp1 : p ≤ 1) :
    (p - sInf ({p ∈ Icc (0 : ℝ) 1 |
        0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
          {ω | (cluster ω o).Infinite}} ∪ {1})) /
        (p * (1 - sInf ({p ∈ Icc (0 : ℝ) 1 |
          0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
            {ω | (cluster ω o).Infinite}} ∪ {1}))) ≤
      (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
        {ω | (cluster ω o).Infinite} := by
  set θ : ℝ → ℝ := fun p => (law (homogeneousProfile G (projIcc 0 1 zero_le_one p))).real
    {ω | (cluster ω o).Infinite} with hθdef
  set A : Set ℝ := {p ∈ Icc (0 : ℝ) 1 | 0 < θ p} ∪ {1} with hAdef
  set pc := sInf A with hpcdef
  have hne : A.Nonempty := ⟨1, Or.inr rfl⟩
  have hbdd : BddBelow A := ⟨0, by
    rintro x (hx | hx)
    · exact hx.1.1
    · rw [hx]; exact zero_le_one⟩
  have hpc0 : 0 ≤ pc := le_csInf hne (by
    rintro x (hx | hx)
    · exact hx.1.1
    · rw [hx]; exact zero_le_one)
  have hθmono : Monotone θ := fun a b hab => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact law_cluster_infinite_mono
      (homogeneousProfile_mono G (monotone_projIcc zero_le_one hab)) o
  -- Every parameter in `(p_c, 1)` percolates.
  have hperc : ∀ t, pc < t → t < 1 → 0 < law (homogeneousProfile G (projIcc 0 1 zero_le_one t))
      {ω | (cluster ω o).Infinite} := by
    intro t hpct ht1
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hne hpct
    rcases ha with ha | ha
    · exact (ENNReal.toReal_pos_iff.1 (ha.2.trans_le (hθmono hat.le))).1
    · rw [ha] at hat
      exact absurd (hat.trans ht1) (lt_irrefl _)
  have hsub : ∀ q, pc < q → q < 1 → (q - pc) / (q * (1 - pc)) ≤ θ q := by
    intro q hq hq1
    have hlim : Tendsto (fun t => (q - t) / (q * (1 - t))) (𝓝[>] pc)
        (𝓝 ((q - pc) / (q * (1 - pc)))) := by
      refine ((tendsto_const_nhds.sub tendsto_id).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)) ?_).mono_left
          nhdsWithin_le_nhds
      have : 0 < q := hpc0.trans_lt hq
      have : 0 < 1 - pc := by linarith
      positivity
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hq] with t ht
    exact div_le_law_real_cluster_infinite_of_pos G hT o (hpc0.trans_lt ht.1) ht.2 hq1
      (hperc t ht.1 (ht.2.trans hq1))
  rcases hp1.lt_or_eq with hp1 | hp1
  · exact hsub p hp hp1
  · subst hp1
    have hlim : Tendsto (fun q => (q - pc) / (q * (1 - pc))) (𝓝[<] 1)
        (𝓝 ((1 - pc) / (1 * (1 - pc)))) := by
      refine ((tendsto_id.sub tendsto_const_nhds).div
        (tendsto_id.mul tendsto_const_nhds) ?_).mono_left nhdsWithin_le_nhds
      have : 0 < 1 - pc := by linarith
      simp only [one_mul]
      positivity
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hpc] with q hq
    exact (hsub q hq.1 hq.2).trans (hθmono hq.2.le)

end PercLib.Percolation.Bond
