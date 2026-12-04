/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs on this library's bond-percolation interface and pinned mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. No upstream code is copied and no definition is added.
Mathematical reference: T. Hutchcroft, *Sharp hierarchical upper bounds on the critical
two-point function for long-range percolation on ℤ^d*, arXiv:2202.07634v2, Proposition 2.4
(with the level-dependent threshold `L^{sn}`).
-/
module

public import PercLib.Models.HierarchicalComparison
public import PercLib.Models.HierarchicalComparison.GoodHierarchy
public import PercLib.Models.HierarchicalAmplification
public import PercLib.Models.HierarchicalRunaway
public import PercLib.Models.LongRange.FiniteSusceptibility
public import PercLib.Percolation.Bond.Tightness.BKStep
public import PercLib.Percolation.Bond.Tightness.Moments
public import PercLib.Percolation.Bond.Tightness.MomentRatio
public import PercLib.Percolation.Bond.Tightness.Hyperscaling
public import PercLib.Percolation.Bond.IndependentLayer.IntensityForm

/-!
# Ancestrally good blocks have a bounded maximum-cluster scale

For a digit hierarchy `σ` on `ℤ^d`, a kernel `J ≥ c ‖x - y‖_∞^{-s}` (`s = d + α`, `0 < α < d`)
and a subcritical intensity `0 < β < β_c`, the quantile `M_B` of the largest restricted cluster
intersection with an ancestrally good level-`n` block `B` satisfies `M_B² < A/(cβ) L^{sn}`.

The proof is a runaway argument. If `M_B² ≥ A/(cβ) L^{sn}` at a good block, at least half of the
`⌊Q/2⌋` children of its parent with expected maximum at least `E Z_B` carry an intersection of
size `t M_B` with probability `3/4` (by the lower-tail bound and Markov's inequality). The
independent parent layer joins all of these, except with probability `Q² e^{-cβ L^{-s(n+1)}
t² M_B²} ≤ 1/4`, so `M_P ≥ L^{s/2} M_B`. Iterating along the ancestors contradicts the finite
susceptibility, since `M_{B_m}² ≤ 4e L^{dm} χ_β`.

## Main results

* `law_union_maxClusterIntersection_lt_le_of_forall_le`: for a fixed configuration `η` whose
  intersections with disjoint sets `Λ_i` (`i ∈ T`) are all at least `r`, an independent layer
  with weight at least `j₀` on the cross pairs fails to join them into one intersection of size
  `|T| r` with probability at most `|T|² e^{-β j₀ r²}`.
* `law_union_maxClusterIntersection_lt_le`: the same after averaging over `η`, with the lower
  tails of the `Λ_i` bounded by `1/8`.
* `DigitHierarchy.mul_lt_blockScale_succ`: the runaway step `⌈⌊Q/2⌋/2⌉ t M_B < M_P` at a good
  block, when `Q² e^{-β c L^{-s(n+1)} (t M_B)²} ≤ 1/4`.
* `DigitHierarchy.ofReal_sq_blockScale_div_le_mul_chi`: `M_B² / (4e) ≤ |B| χ_β(0)`.
* `exists_sq_blockScale_lt`: the bound `M_B² < A/(cβ) L^{sn}` on ancestrally good blocks.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory PercLib.Percolation.Bond

namespace PercLib.Models

section Joining

variable {V : Type*}

/-- The unordered pairs between two disjoint finite sets are distinct. -/
theorem card_image_sym2_product [DecidableEq V] {A A' : Finset V} (h : Disjoint A A') :
    ((A ×ˢ A').image fun p => s(p.1, p.2)).card = A.card * A'.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hab'
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · rfl
  · exact absurd hab'.2 (Finset.disjoint_left.1 h hab.1)

/-- The number of vertices of `Λ` in a set `C`, as a filter. -/
theorem card_filter_mem_eq_ncard (Λ : Finset V) (C : Set V) [DecidablePred (· ∈ C)] :
    (Λ.filter (· ∈ C)).card = (C ∩ (Λ : Set V)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [and_comm]

/-- **Joining by an independent layer, fixed configuration.** Let `η` be a configuration whose
largest intersection with each of the pairwise disjoint sets `Λ_i ⊆ Λ'` (`i ∈ T`) is at least
`r`. If the kernel `K` is at least `j₀ ≥ 0` on every pair joining two of these sets, then an
independent configuration `ω` of intensity `β K` fails to give `η ∪ ω` an intersection with `Λ'`
of size `|T| r` with probability at most `|T|² e^{-β j₀ r²}`. -/
theorem law_union_maxClusterIntersection_lt_le_of_forall_le {ι : Type*} [DecidableEq V]
    (K : Sym2 V → ℝ≥0) (β : ℝ≥0) {j₀ r : ℝ} (hj₀ : 0 ≤ j₀) (Λ : ι → Finset V)
    (Λ' : Finset V) (T : Finset ι) (hsub : ∀ i ∈ T, Λ i ⊆ Λ')
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Λ i) (Λ j))
    (hK : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ a ∈ Λ i, ∀ b ∈ Λ j, j₀ ≤ K s(a, b))
    (η : Config V) (hη : ∀ i ∈ T, r ≤ (maxClusterIntersection (Λ i) η : ℝ)) :
    law (intensityProfile K β)
        {ω | (maxClusterIntersection Λ' (η ∪ ω) : ℝ) < (T.card : ℝ) * r} ≤
      ((T.card : ℝ≥0∞) ^ 2) * ENNReal.ofReal (Real.exp (-((β : ℝ) * j₀ * r ^ 2))) := by
  classical
  rcases le_or_gt r 0 with hr | hr
  · refine (measure_mono_null (fun ω hω => ?_) measure_empty).le.trans bot_le
    simp only [Set.mem_ofPred_eq] at hω
    have : (T.card : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr
    exact absurd hω (not_lt.2 (this.trans (Nat.cast_nonneg _)))
  rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine (measure_mono_null (fun ω hω => ?_) measure_empty).le.trans bot_le
    simp only [Set.mem_ofPred_eq, Finset.card_empty, Nat.cast_zero, zero_mul] at hω
    exact absurd hω (not_lt.2 (Nat.cast_nonneg _))
  -- a largest intersection in every `Λ_i`
  have hex : ∀ i ∈ T, ∃ a ∈ Λ i, r ≤ ((cluster η a ∩ (Λ i : Set V)).ncard : ℝ) := by
    intro i hi
    have hne : (Λ i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hη i hi
      rw [h, maxClusterIntersection, Finset.sup_empty] at this
      simp at this
      linarith
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup (Λ i) hne
      fun v => (cluster η v ∩ (Λ i : Set V)).ncard
    exact ⟨a, ha, by have := hη i hi; rwa [maxClusterIntersection, heq] at this⟩
  have : Nonempty V := ⟨(hex i₀ hi₀).choose⟩
  choose! a ha hra using hex
  set A : ι → Finset V := fun i => (Λ i).filter (· ∈ cluster η (a i)) with hA
  have hAΛ : ∀ i, A i ⊆ Λ i := fun i => Finset.filter_subset _ _
  have hAcard : ∀ i ∈ T, r ≤ ((A i).card : ℝ) := fun i hi => by
    rw [hA, card_filter_mem_eq_ncard]; exact hra i hi
  set F : ι × ι → Finset (Sym2 V) := fun p => ((A p.1 ×ˢ A p.2).image fun q => s(q.1, q.2))
    with hF
  set P : Finset (ι × ι) := (T ×ˢ T).filter fun p => p.1 ≠ p.2 with hP
  -- the bad event is covered by the events that a cross family is closed
  have hcover : {ω | (maxClusterIntersection Λ' (η ∪ ω) : ℝ) < (T.card : ℝ) * r} ⊆
      ⋃ p ∈ P, {ω | ∀ e ∈ F p, e ∉ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_not, hP,
      Finset.mem_filter, Finset.mem_product] at hcon
    -- every `a_i` is joined to `a_{i₀}`
    have hjoin : ∀ i ∈ T, a i ∈ cluster (η ∪ ω) (a i₀) := by
      intro i hi
      by_cases hii : i₀ = i
      · rw [← hii]; exact mem_cluster_self _ _
      obtain ⟨e, he, heω⟩ := hcon ⟨i₀, i⟩ ⟨⟨hi₀, hi⟩, hii⟩
      simp only [hF, Finset.mem_image, Finset.mem_product] at he
      obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := he
      dsimp only at hu hv
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.1 (hdisj i₀ hi₀ i hi hii) (hAΛ i₀ hu) (by rw [h]; exact hAΛ i hv)
      have hu' : (openGraph (η ∪ ω)).Reachable (a i₀) u :=
        ((Finset.mem_filter.1 hu).2).mono (openGraph_mono Set.subset_union_left)
      have hv' : (openGraph (η ∪ ω)).Reachable (a i) v :=
        ((Finset.mem_filter.1 hv).2).mono (openGraph_mono Set.subset_union_left)
      have hadj : (openGraph (η ∪ ω)).Adj u v := by
        rw [openGraph, SimpleGraph.fromEdgeSet_adj]
        exact ⟨Set.mem_union_right _ heω, huv⟩
      exact hu'.trans (hadj.reachable.trans hv'.symm)
    -- hence the union of the chosen sets lies in one cluster
    have hsubset : ((T.biUnion A : Finset V) : Set V) ⊆
        cluster (η ∪ ω) (a i₀) ∩ (Λ' : Set V) := by
      intro v hv
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hv
      obtain ⟨i, hi, hv⟩ := hv
      refine ⟨?_, hsub i hi (hAΛ i hv)⟩
      exact (hjoin i hi).trans (((Finset.mem_filter.1 hv).2).mono
        (openGraph_mono Set.subset_union_left))
    have hcard : (T.card : ℝ) * r ≤ ((T.biUnion A).card : ℝ) := by
      rw [Finset.card_biUnion fun i hi j hj hij =>
        (hdisj i hi j hj hij).mono (hAΛ i) (hAΛ j)]
      push_cast
      calc (T.card : ℝ) * r = ∑ _i ∈ T, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hAcard
    have hle : (T.biUnion A).card ≤ maxClusterIntersection Λ' (η ∪ ω) := by
      refine le_trans ?_ (Finset.le_sup (f := fun v => (cluster (η ∪ ω) v ∩ (Λ' : Set V)).ncard)
        (hsub i₀ hi₀ (ha i₀ hi₀)))
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsubset (Λ'.finite_toSet.subset Set.inter_subset_right)
    exact absurd hω (not_lt.2 (hcard.trans (by exact_mod_cast hle)))
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ p ∈ P, law (intensityProfile K β) {ω | ∀ e ∈ F p, e ∉ ω} ≤
      ENNReal.ofReal (Real.exp (-((β : ℝ) * j₀ * r ^ 2))) := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hne⟩ := hp
    have hK' : ∀ e ∈ F p, j₀ ≤ K e := by
      intro e he
      simp only [hF, Finset.mem_image, Finset.mem_product] at he
      obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := he
      exact hK _ hp1 _ hp2 hne u (hAΛ _ hu) v (hAΛ _ hv)
    refine (law_all_closed_le K β (F p) hK').trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 ?_))
    have hcardF : r ^ 2 ≤ ((F p).card : ℝ) := by
      rw [hF, card_image_sym2_product ((hdisj _ hp1 _ hp2 hne).mono (hAΛ _) (hAΛ _))]
      push_cast
      rw [sq]
      exact mul_le_mul (hAcard _ hp1) (hAcard _ hp2) hr.le (Nat.cast_nonneg _)
    have : 0 ≤ (β : ℝ) * j₀ := mul_nonneg β.2 hj₀
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  calc (P.card : ℝ≥0∞) ≤ ((T ×ˢ T).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = (T.card : ℝ≥0∞) ^ 2 := by rw [Finset.card_product]; push_cast; ring

theorem measurable_union_config : Measurable fun ω : Config V × Config V => ω.1 ∪ ω.2 :=
  Measurable.of_mem fun e => ((measurable_set_mem e).comp measurable_fst).or
    ((measurable_set_mem e).comp measurable_snd)

/-- **Joining by an independent layer.** Let `μ` be a probability law and `S` a nonempty finite
family of pairwise disjoint sets `Λ_i ⊆ Λ'`, each with `μ(Z_{Λ_i} < r) ≤ 1/8`. If `K ≥ j₀ ≥ 0`
on the pairs joining two of these sets, then for the union `η ∪ ω` of `η ~ μ` and an independent
configuration `ω` of intensity `β K`, the intersection with `Λ'` has size at least
`⌈|S|/2⌉ r` except with probability at most `1/4 + |S|² e^{-β j₀ r²}`. -/
theorem law_union_maxClusterIntersection_lt_le [Countable V] {ι : Type*} [DecidableEq V]
    (μ : Measure (Config V)) [IsProbabilityMeasure μ] (K : Sym2 V → ℝ≥0) (β : ℝ≥0)
    {j₀ r : ℝ} (hj₀ : 0 ≤ j₀) (Λ : ι → Finset V) (Λ' : Finset V) (S : Finset ι)
    (hS : S.Nonempty) (hsub : ∀ i ∈ S, Λ i ⊆ Λ')
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Λ i) (Λ j))
    (hK : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a ∈ Λ i, ∀ b ∈ Λ j, j₀ ≤ K s(a, b))
    (htail : ∀ i ∈ S, μ {η | (maxClusterIntersection (Λ i) η : ℝ) < r} ≤ 8⁻¹) :
    ((μ.prod (law (intensityProfile K β))).map fun ω => ω.1 ∪ ω.2)
        {ω | (maxClusterIntersection Λ' ω : ℝ) < (((S.card + 1) / 2 : ℕ) : ℝ) * r} ≤
      4⁻¹ + ((S.card : ℝ≥0∞) ^ 2) * ENNReal.ofReal (Real.exp (-((β : ℝ) * j₀ * r ^ 2))) := by
  classical
  set k₀ : ℕ := (S.card + 1) / 2 with hk₀
  set ε : ℝ≥0∞ := ((S.card : ℝ≥0∞) ^ 2) * ENNReal.ofReal (Real.exp (-((β : ℝ) * j₀ * r ^ 2)))
    with hε
  set ν := law (intensityProfile K β)
  have hbadm : ∀ i, MeasurableSet {η : Config V | (maxClusterIntersection (Λ i) η : ℝ) < r} :=
    fun i => by
      have := (measurableSet_real_le_maxClusterIntersection (Λ i) r).compl
      convert this using 1
      ext η; simp
  set G : Set (Config V) :=
    {η | k₀ ≤ (S.filter fun i => r ≤ (maxClusterIntersection (Λ i) η : ℝ)).card} with hG
  set N : Config V → ℝ≥0∞ := fun η => ∑ i ∈ S,
    {η : Config V | (maxClusterIntersection (Λ i) η : ℝ) < r}.indicator 1 η with hN
  have hNm : Measurable N := Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator (hbadm i))
  -- the complement of `G` forces many bad children
  have hGc : Gᶜ ⊆ {η | ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) ≤ N η} := by
    intro η hη
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hη
    simp only [Set.mem_ofPred_eq, hN]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun i => r ≤ (maxClusterIntersection (Λ i) η : ℝ))
    have hNeq : N η = ((S.filter fun i => ¬ r ≤ (maxClusterIntersection (Λ i) η : ℝ)).card :
        ℝ≥0∞) := by
      rw [hN, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : (maxClusterIntersection (Λ i) η : ℝ) < r
      · simp [Set.indicator_of_mem (show η ∈ {η : Config V |
          (maxClusterIntersection (Λ i) η : ℝ) < r} from h), not_le.2 h]
      · simp [not_lt.1 h]
    change ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) ≤ N η
    rw [hNeq]
    exact_mod_cast (by omega)
  -- Markov's inequality on the number of bad children
  have hGcμ : μ Gᶜ ≤ 4⁻¹ := by
    have hint : ∫⁻ η, N η ∂μ ≤ (S.card : ℝ≥0∞) * 8⁻¹ := by
      rw [hN, lintegral_finsetSum _ fun i _ => measurable_one.indicator (hbadm i)]
      calc ∑ i ∈ S, ∫⁻ η, {η : Config V | (maxClusterIntersection (Λ i) η : ℝ) < r}.indicator
            1 η ∂μ = ∑ i ∈ S, μ {η | (maxClusterIntersection (Λ i) η : ℝ) < r} := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_indicator_one (hbadm i)]
        _ ≤ ∑ _i ∈ S, (8⁻¹ : ℝ≥0∞) := Finset.sum_le_sum htail
        _ = (S.card : ℝ≥0∞) * 8⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hm : ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) * μ {η | ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) ≤ N η} ≤
        (S.card : ℝ≥0∞) * 8⁻¹ :=
      (mul_meas_ge_le_lintegral₀ hNm.aemeasurable _).trans hint
    have hpos : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    have h2 : (S.card : ℝ≥0∞) ≤ 2 * ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega)
    refine (measure_mono hGc).trans ?_
    set m := μ {η | ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) ≤ N η}
    have hm' : (S.card : ℝ≥0∞) * m ≤ (S.card : ℝ≥0∞) * (2 * 8⁻¹) := by
      calc (S.card : ℝ≥0∞) * m ≤ 2 * ((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) * m := by gcongr
        _ = 2 * (((S.card + 1 - k₀ : ℕ) : ℝ≥0∞) * m) := by ring
        _ ≤ 2 * ((S.card : ℝ≥0∞) * 8⁻¹) := by gcongr
        _ = (S.card : ℝ≥0∞) * (2 * 8⁻¹) := by ring
    have := (ENNReal.mul_le_mul_iff_right hpos (ENNReal.natCast_ne_top _)).1 hm'
    refine this.trans (le_of_eq ?_)
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  -- the bad event of the union
  have hBm : MeasurableSet {ω : Config V |
      (maxClusterIntersection Λ' ω : ℝ) < (k₀ : ℝ) * r} := by
    have := (measurableSet_real_le_maxClusterIntersection Λ' ((k₀ : ℝ) * r)).compl
    convert this using 1
    ext η; simp
  rw [Measure.map_apply measurable_union_config hBm,
    Measure.prod_apply (measurable_union_config hBm)]
  have hpt : ∀ η, ν (Prod.mk η ⁻¹' ((fun ω : Config V × Config V => ω.1 ∪ ω.2) ⁻¹'
      {ω | (maxClusterIntersection Λ' ω : ℝ) < (k₀ : ℝ) * r})) ≤ Gᶜ.indicator 1 η + ε := by
    intro η
    by_cases hη : η ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hη), zero_add]
      set T := S.filter fun i => r ≤ (maxClusterIntersection (Λ i) η : ℝ)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have h := law_union_maxClusterIntersection_lt_le_of_forall_le K β hj₀ Λ Λ' T
        (fun i hi => hsub i (hTS hi)) (fun i hi j hj => hdisj i (hTS hi) j (hTS hj))
        (fun i hi j hj => hK i (hTS hi) j (hTS hj)) η (fun i hi => (Finset.mem_filter.1 hi).2)
      refine le_trans (measure_mono ?_) (h.trans ?_)
      · intro ω hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        refine hω.trans_le ?_
        rcases le_or_gt r 0 with hr | hr
        · have : (T.card : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr
          have hk : (k₀ : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr
          exact absurd (hω.trans_le hk) (not_lt.2 (Nat.cast_nonneg _))
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hη) hr.le
      · rw [hε]
        gcongr
    · rw [Set.indicator_of_mem (Set.mem_compl hη)]
      exact (prob_le_one).trans (le_add_right le_rfl)
  calc ∫⁻ η, ν (Prod.mk η ⁻¹' ((fun ω : Config V × Config V => ω.1 ∪ ω.2) ⁻¹'
        {ω | (maxClusterIntersection Λ' ω : ℝ) < (k₀ : ℝ) * r})) ∂μ
      ≤ ∫⁻ η, (Gᶜ.indicator 1 η + ε) ∂μ := lintegral_mono hpt
    _ = μ Gᶜ + ε := by
        have hGm : MeasurableSet G := by
          have hf : Measurable fun η : Config V =>
              (S.filter fun i => r ≤ (maxClusterIntersection (Λ i) η : ℝ)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.measurable_sum _ fun i _ => Measurable.ite
              (measurableSet_real_le_maxClusterIntersection (Λ i) r) measurable_const
              measurable_const
          exact hf (measurableSet_Ici (a := k₀))
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hGm.compl,
          lintegral_const, measure_univ, mul_one]
    _ ≤ 4⁻¹ + ε := by gcongr

end Joining

namespace DigitHierarchy

variable {d L : ℕ} [NeZero L] (σ : DigitHierarchy d L) {J : Sym2 (Fin d → ℤ) → ℝ≥0}
  {c : ℝ≥0} {s : ℝ} {β : ℝ≥0}

/-- **Lower tail of a child with a larger expected maximum.** If `y` lies in the parent of the
level-`n` block `B` of `z` and its block `B'` has `E Z_{B'} ≥ E Z_B`, then under the common
restricted law `P(Z_{B'} < 10⁻⁶ M_B) ≤ 1/8`. -/
theorem law_maxClusterIntersection_lt_le_of_expectedBlockMax_le {n : ℕ} {y z : Fin d → ℤ}
    (hy : y ∈ σ.block (n + 1) z)
    (hE : σ.expectedBlockMax J c s β n z ≤ σ.expectedBlockMax J c s β n y) :
    law (intensityProfile (σ.restrictedKernel J c s n z) β)
        {η | (maxClusterIntersection (σ.block n y) η : ℝ) <
          1 / 1000000 * (σ.blockScale J c s β n z : ℝ)} ≤ 8⁻¹ := by
  have hK : σ.restrictedKernel J c s n z = σ.restrictedKernel J c s n y :=
    σ.restrictedKernel_eq_of_blockIndex_succ_eq J c s (σ.mem_block.1 hy).symm
  have hlow := lintegral_maxClusterIntersection_ge
    (intensityProfile (σ.restrictedKernel J c s n z) β) ⟨z, σ.self_mem_block n z⟩
  have hup := lintegral_maxClusterIntersection_pow_le
    (intensityProfile (σ.restrictedKernel J c s n y) β) ⟨y, σ.self_mem_block n y⟩ 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hup
  set Mz := σ.blockScale J c s β n z
  set My := σ.blockScale J c s β n y
  have hchain : ENNReal.ofReal ((Mz : ℝ) / (2 * Real.exp 1)) ≤ ENNReal.ofReal (360 * (My : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    exact (hlow.trans hE).trans (by norm_num at hup ⊢; exact hup)
  have hMM : (Mz : ℝ) ≤ 720 * Real.exp 1 * My := by
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have he3 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  set ε : ℝ := 720 * Real.exp 1 / 1000000
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by simp only [ε]; rw [div_le_one (by norm_num)]; linarith
  rw [hK]
  refine (measure_mono fun η hη => ?_).trans
    ((law_maxClusterIntersection_lt_mul_tightnessScale_le _ ⟨y, σ.self_mem_block n y⟩ hε0
      hε1).trans ?_)
  · simp only [Set.mem_ofPred_eq] at hη ⊢
    refine hη.trans_le ?_
    change 1 / 1000000 * (Mz : ℝ) ≤ ε * (My : ℝ)
    simp only [ε]
    nlinarith
  · rw [show (8⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (by simp only [ε]; linarith)

/-- **The runaway step.** Let `B` be a good level-`n` block (of `z`), with parent `P`, and put
`t = 10⁻⁶`, `Q = L^d`. If `Q² e^{-β c L^{-s(n+1)} (t M_B)²} ≤ 1/4`, then
`⌈⌊Q/2⌋/2⌉ t M_B < M_P`. -/
theorem mul_lt_blockScale_succ (hHJ : σ.layerKernel c s ≤ J) {n : ℕ} {z : Fin d → ℤ}
    (hgood : σ.IsGoodBlock J c s β n z)
    (hsmall : ((L ^ d : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.exp (-((β : ℝ) *
      ((c : ℝ) * (L : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) *
      (1 / 1000000 * (σ.blockScale J c s β n z : ℝ)) ^ 2))) ≤ 4⁻¹) :
    (((L ^ d / 2 + 1) / 2 : ℕ) : ℝ) * (1 / 1000000 * (σ.blockScale J c s β n z : ℝ)) <
      σ.blockScale J c s β (n + 1) z := by
  classical
  set t : ℝ := 1 / 1000000 with ht
  set M := σ.blockScale J c s β n z with hM
  set I := ((σ.block (n + 1) z).filter fun y => σ.blockIndex n y ≠ σ.blockIndex n z ∧
    σ.expectedBlockMax J c s β n z ≤ σ.expectedBlockMax J c s β n y).image (σ.blockIndex n)
    with hI
  set S := insert (σ.blockIndex n z) I with hS
  set Λ : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun k => σ.block n (σ.blockCorner n k) with hΛdef
  have hrep : ∀ k ∈ S, ∃ y ∈ σ.block (n + 1) z, σ.blockIndex n y = k ∧
      σ.expectedBlockMax J c s β n z ≤ σ.expectedBlockMax J c s β n y := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨z, σ.self_mem_block _ _, rfl, le_rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨y, (Finset.mem_filter.1 hy).1, rfl, (Finset.mem_filter.1 hy).2.2⟩
  have hΛ : ∀ k y, σ.blockIndex n y = k → Λ k = σ.block n y := fun k y h =>
    σ.block_congr (by rw [σ.blockIndex_blockCorner, h])
  have hmemΛ : ∀ k x, x ∈ Λ k ↔ σ.blockIndex n x = k := fun k x => by
    simp only [hΛdef, σ.mem_block, σ.blockIndex_blockCorner]
  have hsubP : ∀ k ∈ S, Λ k ⊆ σ.block (n + 1) z := by
    intro k hk x hx
    obtain ⟨y, hy, hyk, -⟩ := hrep k hk
    rw [σ.mem_block] at hy ⊢
    rw [← hy]
    exact σ.blockIndex_succ_eq_of_eq (((hmemΛ k x).1 hx).trans hyk.symm)
  have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Λ i) (Λ j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij (((hmemΛ i x).1 hxi).symm.trans ((hmemΛ j x).1 hxj))
  set j₀ : ℝ := (c : ℝ) * (L : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) with hj₀def
  have hj₀ : 0 ≤ j₀ := mul_nonneg c.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hKb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a ∈ Λ i, ∀ b ∈ Λ j,
      j₀ ≤ σ.blockLayerKernel c s (n + 1) z s(a, b) := by
    intro i hi j hj hij a ha b hb
    rw [σ.blockLayerKernel_succ_apply, ite_eq_left ⟨hsubP i hi ha, hsubP j hj hb,
      by rw [(hmemΛ i a).1 ha, (hmemΛ j b).1 hb]; exact hij⟩]
    simp [hj₀def, NNReal.coe_rpow]
  have htail : ∀ k ∈ S, law (intensityProfile (σ.restrictedKernel J c s n z) β)
      {η | (maxClusterIntersection (Λ k) η : ℝ) < t * M} ≤ 8⁻¹ := by
    intro k hk
    obtain ⟨y, hy, hyk, hE⟩ := hrep k hk
    rw [hΛ k y hyk]
    exact σ.law_maxClusterIntersection_lt_le_of_expectedBlockMax_le hy hE
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hmain := law_union_maxClusterIntersection_lt_le
    (law (intensityProfile (σ.restrictedKernel J c s n z) β))
    (σ.blockLayerKernel c s (n + 1) z) β hj₀ Λ (σ.block (n + 1) z) S hSne hsubP hdisj hKb htail
  rw [← σ.law_restrictedKernel_succ hHJ] at hmain
  have hSle : S.card ≤ L ^ d := by
    rw [← σ.card_image_blockIndex_block_succ n z]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨y, hy, hyk, -⟩ := hrep k hk
    exact Finset.mem_image.2 ⟨y, hy, hyk⟩
  have hSge : L ^ d / 2 ≤ S.card := by
    rw [hS, Finset.card_insert_of_notMem]
    · have h1 : L ^ d / 2 - 1 ≤ I.card := hgood.1
      omega
    · intro h
      obtain ⟨y, hy, hyk⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hy).2.1 hyk
  have hk₀ : (L ^ d / 2 + 1) / 2 ≤ (S.card + 1) / 2 := Nat.div_le_div_right (by omega)
  have hhalf : law (intensityProfile (σ.restrictedKernel J c s (n + 1) z) β)
      {ω | (maxClusterIntersection (σ.block (n + 1) z) ω : ℝ) <
        (((S.card + 1) / 2 : ℕ) : ℝ) * (t * M)} ≤ 2⁻¹ := by
    refine hmain.trans ?_
    calc 4⁻¹ + (S.card : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (Real.exp (-((β : ℝ) * j₀ * (t * M) ^ 2))) ≤ 4⁻¹ + 4⁻¹ := by
          gcongr
          refine le_trans ?_ hsmall
          gcongr
      _ = 2⁻¹ := by
          rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
            ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  by_contra hcon
  rw [not_lt] at hcon
  set MP := σ.blockScale J c s β (n + 1) z
  have htailP := law_max_tail_at_tightnessScale
    (intensityProfile (σ.restrictedKernel J c s (n + 1) z) β) (σ.block (n + 1) z)
  have hx : (MP : ℝ) ≤ (((S.card + 1) / 2 : ℕ) : ℝ) * (t * M) :=
    hcon.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀) (by positivity))
  have hcover : (Set.univ : Set (Config (Fin d → ℤ))) ⊆
      {ω | (maxClusterIntersection (σ.block (n + 1) z) ω : ℝ) <
        (((S.card + 1) / 2 : ℕ) : ℝ) * (t * M)} ∪
      {ω | MP ≤ maxClusterIntersection (σ.block (n + 1) z) ω} := by
    intro ω _
    by_cases h : (maxClusterIntersection (σ.block (n + 1) z) ω : ℝ) <
        (((S.card + 1) / 2 : ℕ) : ℝ) * (t * M)
    · exact Or.inl h
    · right
      exact_mod_cast hx.trans (not_lt.1 h)
  have h1 := (measure_mono (μ := law (intensityProfile (σ.restrictedKernel J c s (n + 1) z) β))
    hcover).trans (measure_union_le _ _)
  rw [measure_univ] at h1
  have h2 := h1.trans (add_le_add hhalf htailP)
  have he : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    linarith
  have he' : ENNReal.ofReal (Real.exp (-1)) < 2⁻¹ := by
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 he
  have h3 : (2⁻¹ : ℝ≥0∞) + ENNReal.ofReal (Real.exp (-1)) < 1 := by
    calc (2⁻¹ : ℝ≥0∞) + ENNReal.ofReal (Real.exp (-1)) < 2⁻¹ + 2⁻¹ :=
          ENNReal.add_lt_add_left (by simp) he'
      _ = 1 := ENNReal.inv_two_add_inv_two
  exact absurd (h2.trans_lt h3) (lt_irrefl 1)

/-- **Block quantile and susceptibility.** For a translation-invariant `J`,
`M_B² / (4e) ≤ |B| χ_β(0)` for every level-`n` block `B`: the restricted law is dominated by the
full one. -/
theorem ofReal_sq_blockScale_div_le_mul_chi
    (hJt : ∀ u v x : Fin d → ℤ, J s(u + x, v + x) = J s(u, v)) (n : ℕ) (z : Fin d → ℤ) :
    ENNReal.ofReal ((σ.blockScale J c s β n z : ℝ) ^ 2 / (4 * Real.exp 1)) ≤
      (((L ^ n) ^ d : ℕ) : ℝ≥0∞) * chi (intensityProfile J β) 0 := by
  set q := intensityProfile (σ.restrictedKernel J c s n z) β
  have hB : (σ.block n z).Nonempty := ⟨z, σ.self_mem_block n z⟩
  set M := σ.blockScale J c s β n z
  have hM2 : 2 ≤ M := two_le_tightnessScale q hB
  have h1 := sub_one_rpow_div_exp_le_lintegral_maxClusterIntersection q hB
    (show (0 : ℝ) < 2 by norm_num)
  have h2 := lintegral_rpow_max_le_sum q hB (show (0 : ℝ) ≤ 1 by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
  have hq : q ≤ intensityProfile J β := intensityProfile_le_of_le (fun e => by
    simp only [restrictedKernel, Pi.sub_apply]; exact tsub_le_self) β
  have h3 : ∀ x ∈ σ.block n z, ∫⁻ ω, (clusterIntersection (σ.block n z) ω x : ℝ≥0∞) ^ (1 : ℝ)
      ∂(law q) ≤ chi (intensityProfile J β) 0 := by
    intro x _
    simp only [ENNReal.rpow_one]
    refine (lintegral_clusterIntersection_le_chi hq _ x).trans ?_
    refine chi_intensity_le_root (o := 0) (fun x => ⟨Equiv.addRight x, zero_add x, fun e => ?_⟩)
      β x
    induction e using Sym2.ind with
    | h u v => simp [hJt]
  have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  calc ENNReal.ofReal ((M : ℝ) ^ 2 / (4 * Real.exp 1))
      ≤ ENNReal.ofReal (((M : ℝ) - 1) ^ (2 : ℝ) / Real.exp 1) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_two, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
        have he := Real.exp_pos 1
        have : (M : ℝ) ^ 2 ≤ 4 * ((M : ℝ) - 1) ^ 2 := by nlinarith
        nlinarith
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ∑ _x ∈ σ.block n z, chi (intensityProfile J β) 0 := Finset.sum_le_sum h3
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, σ.card_block]

end DigitHierarchy

/-- **Ancestrally good blocks have a bounded maximum-cluster scale.** Let `0 < α < d` and
`s = d + α`. There is `L₀` such that for every `L ≥ L₀` there is `A` with the following
property. Let `c > 0` and let `J` be a translation-invariant kernel on `ℤ^d` with summable rows
and `J(x, y) ≥ c ‖x - y‖_∞^{-s}` for `x ≠ y`. Then for every digit hierarchy `σ`, every
`0 < β < β_c` and every ancestrally good level-`n` block `B`, `M_B² < A/(cβ) L^{sn}`. -/
theorem exists_sq_blockScale_lt {d : ℕ} {α : ℝ} (hα : 0 < α) (hαd : α < d) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ A : ℝ, ∀ (c : ℝ≥0) (J : Sym2 (Fin d → ℤ) → ℝ≥0), 0 < c →
      (∀ u v x : Fin d → ℤ, J s(u + x, v + x) = J s(u, v)) →
      ∑' x : Fin d → ℤ, (J s(0, x) : ℝ≥0∞) < ⊤ →
      (∀ x y : Fin d → ℤ, x ≠ y → (c : ℝ) * ‖x - y‖ ^ (-((d : ℝ) + α)) ≤ J s(x, y)) →
      ∀ (σ : DigitHierarchy d L) (β : ℝ≥0), 0 < β → (β : ℝ≥0∞) < globalCriticalIntensity J →
      ∀ (n : ℕ) (z : Fin d → ℤ), σ.IsAncestrallyGood J c ((d : ℝ) + α) β n z →
        (σ.blockScale J c ((d : ℝ) + α) β n z : ℝ) ^ 2 <
          A / ((c : ℝ) * β) * (L : ℝ) ^ (((d : ℝ) + α) * n) := by
  classical
  set s : ℝ := (d : ℝ) + α with hs
  set t : ℝ := 1 / 1000000 with ht
  have hd1 : 1 ≤ d := by
    have : (0 : ℝ) < d := hα.trans hαd
    exact_mod_cast this
  have hdα : 0 < ((d : ℝ) - α) / 2 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hdα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 / t))
  refine ⟨max N 2, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_of_max_le_right hL
  have hLN : N ≤ L := le_of_max_le_left hL
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  set Q : ℕ := L ^ d with hQ
  have hQ2 : 2 ≤ Q := le_trans hL2 (Nat.le_self_pow (by omega) L)
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  set k₀ : ℕ := (Q / 2 + 1) / 2 with hk₀
  -- the amplification factor beats `L^{s/2}`
  have hamp : (L : ℝ) ^ (s / 2) ≤ (k₀ : ℝ) * t := by
    have h8 : (Q : ℝ) ≤ 8 * (k₀ : ℝ) := by
      have : Q ≤ 8 * k₀ := by omega
      exact_mod_cast this
    have hsplit : (Q : ℝ) = (L : ℝ) ^ (s / 2) * (L : ℝ) ^ (((d : ℝ) - α) / 2) := by
      rw [← Real.rpow_add hL0, show s / 2 + ((d : ℝ) - α) / 2 = (d : ℝ) by rw [hs]; ring,
        Real.rpow_natCast, hQ, Nat.cast_pow]
    have hNL : 8 / t ≤ (L : ℝ) ^ (((d : ℝ) - α) / 2) := hN L hLN
    have hX : 0 ≤ (L : ℝ) ^ (s / 2) := Real.rpow_nonneg hL0.le _
    have := mul_le_mul_of_nonneg_left hNL hX
    rw [ht] at this ⊢
    nlinarith
  set A : ℝ := (L : ℝ) ^ s * Real.log (4 * (Q : ℝ) ^ 2) / t ^ 2 with hA
  have hlog : 0 < Real.log (4 * (Q : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hApos : 0 < A := by rw [hA]; positivity
  refine ⟨A, fun c J hc hJt hJs hJ σ β hβ hβc n z hgood => ?_⟩
  have hHJ : σ.layerKernel c s ≤ J := σ.layerKernel_le (by positivity) hJ
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set M : ℕ → ℝ := fun m => (σ.blockScale J c s β m z : ℝ) with hMdef
  -- the runaway step along the ancestors
  have hstep : ∀ m : ℕ, σ.IsGoodBlock J c s β m z →
      A / ((c : ℝ) * β) * (L : ℝ) ^ (s * m) ≤ M m ^ 2 →
      A / ((c : ℝ) * β) * (L : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) ≤ M (m + 1) ^ 2 := by
    intro m hgm hm
    set P : ℝ := (L : ℝ) ^ (-(s * ((m + 1 : ℕ) : ℝ)))
    set R : ℝ := (L : ℝ) ^ (s * m)
    have hPR : P * R * (L : ℝ) ^ s = 1 := by
      simp only [P, R]
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      push_cast
      ring_nf
      exact Real.rpow_zero _
    have hP0 : 0 ≤ P := Real.rpow_nonneg hL0.le _
    have hkey : Real.log (4 * (Q : ℝ) ^ 2) ≤
        (β : ℝ) * ((c : ℝ) * P) * (t * M m) ^ 2 := by
      have heq : (β : ℝ) * (c : ℝ) * P * t ^ 2 * (A / ((c : ℝ) * β) * R) =
          (P * R * (L : ℝ) ^ s) * Real.log (4 * (Q : ℝ) ^ 2) := by
        rw [hA]
        field_simp
      rw [hPR, one_mul] at heq
      rw [← heq]
      have h0 : 0 ≤ (β : ℝ) * (c : ℝ) * P * t ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hm h0
      nlinarith
    have hsmall : ((L ^ d : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.exp (-((β : ℝ) *
        ((c : ℝ) * (L : ℝ) ^ (-(s * ((m + 1 : ℕ) : ℝ)))) *
        (1 / 1000000 * (σ.blockScale J c s β m z : ℝ)) ^ 2))) ≤ 4⁻¹ := by
      change ((Q : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.exp (-((β : ℝ) * ((c : ℝ) * P) *
        (t * M m) ^ 2))) ≤ 4⁻¹
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-((β : ℝ) * ((c : ℝ) * P) * (t * M m) ^ 2)) ≤
          (4 * (Q : ℝ) ^ 2)⁻¹ := by
        rw [← Real.exp_log (show (0 : ℝ) < 4 * (Q : ℝ) ^ 2 by positivity), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith)
      calc (Q : ℝ) ^ 2 * Real.exp (-((β : ℝ) * ((c : ℝ) * P) * (t * M m) ^ 2))
          ≤ (Q : ℝ) ^ 2 * (4 * (Q : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 1 / 4 := by field_simp
    have hlt := σ.mul_lt_blockScale_succ hHJ hgm hsmall
    change (k₀ : ℝ) * (t * M m) < M (m + 1) at hlt
    have hM0 : 0 ≤ M m := Nat.cast_nonneg _
    have hge : (L : ℝ) ^ (s / 2) * M m ≤ M (m + 1) :=
      calc (L : ℝ) ^ (s / 2) * M m ≤ (k₀ * t) * M m := mul_le_mul_of_nonneg_right hamp hM0
        _ = k₀ * (t * M m) := by ring
        _ ≤ M (m + 1) := hlt.le
    have hsq : (L : ℝ) ^ s * M m ^ 2 ≤ M (m + 1) ^ 2 := by
      have h0 : 0 ≤ (L : ℝ) ^ (s / 2) * M m := mul_nonneg (Real.rpow_nonneg hL0.le _) hM0
      have := pow_le_pow_left₀ h0 hge 2
      rwa [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
        show s / 2 * ((2 : ℕ) : ℝ) = s by push_cast; ring] at this
    have hsplit : (L : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) = (L : ℝ) ^ s * R := by
      simp only [R]
      rw [← Real.rpow_add hL0]
      push_cast
      ring_nf
    rw [hsplit]
    have hLs : 0 ≤ (L : ℝ) ^ s := Real.rpow_nonneg hL0.le _
    have := mul_le_mul_of_nonneg_left hm hLs
    nlinarith
  by_contra hcon
  rw [not_lt] at hcon
  have hiter : ∀ k : ℕ, A / ((c : ℝ) * β) * (L : ℝ) ^ (s * ((n + k : ℕ) : ℝ)) ≤
      M (n + k) ^ 2 := by
    intro k
    induction k with
    | zero => simpa using hcon
    | succ k ih =>
      have := hstep (n + k) (hgood (n + k) (by omega)) ih
      rwa [show n + k + 1 = n + (k + 1) by ring] at this
  -- the susceptibility bound
  have hJk : ∀ x y : Fin d → ℤ, J s(x, y) = J s(0, y - x) := fun x y => by
    have := hJt 0 (y - x) x
    simp only [zero_add, sub_add_cancel] at this
    exact this
  have hχ : chi (intensityProfile J β) 0 < ⊤ :=
    (chi_lt_top_of_lt_globalCriticalIntensity_int J (fun x => J s(0, x)) hJk hJs).1 β hβc 0
  set X : ℝ := (chi (intensityProfile J β) 0).toReal with hX
  have hup : ∀ m : ℕ, M m ^ 2 ≤ 4 * Real.exp 1 * ((L : ℝ) ^ m) ^ d * X := by
    intro m
    have h := σ.ofReal_sq_blockScale_div_le_mul_chi (c := c) (s := s) (β := β) hJt m z
    rw [← ENNReal.ofReal_toReal hχ.ne, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
      div_le_iff₀ (by positivity)] at h
    push_cast at h
    rw [← hX] at h
    simp only [M]
    linarith
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow hL1 hα)).eventually_gt_atTop
      (4 * Real.exp 1 * X * ((c : ℝ) * β) / A)).exists
  set m := n + k with hm_def
  have hm := (hiter k).trans (hup m)
  have hsplit : (L : ℝ) ^ (s * (m : ℝ)) = ((L : ℝ) ^ m) ^ d * ((L : ℝ) ^ α) ^ m := by
    rw [hs, add_mul, Real.rpow_add hL0, Real.rpow_mul hL0.le α, Real.rpow_natCast,
      show ((d : ℝ) * (m : ℝ)) = ((m * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul]
  have hkm : ((L : ℝ) ^ α) ^ k ≤ ((L : ℝ) ^ α) ^ m :=
    pow_le_pow_right₀ (Real.one_le_rpow hL1.le hα.le) (by omega)
  rw [hsplit] at hm
  have hLd : 0 < ((L : ℝ) ^ m) ^ d := by positivity
  have hcβ : 0 < (c : ℝ) * β := by positivity
  have h1 : A / ((c : ℝ) * β) * ((L : ℝ) ^ α) ^ m ≤ 4 * Real.exp 1 * X := by
    have : ((L : ℝ) ^ m) ^ d * (A / ((c : ℝ) * β) * ((L : ℝ) ^ α) ^ m) ≤
        ((L : ℝ) ^ m) ^ d * (4 * Real.exp 1 * X) := by nlinarith
    exact le_of_mul_le_mul_left this hLd
  rw [div_lt_iff₀ hApos] at hk
  have h2 : A * ((L : ℝ) ^ α) ^ m ≤ 4 * Real.exp 1 * X * ((c : ℝ) * β) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcβ] at h1
    exact h1
  have h3 : A * ((L : ℝ) ^ α) ^ k ≤ A * ((L : ℝ) ^ α) ^ m :=
    mul_le_mul_of_nonneg_left hkm hApos.le
  linarith

end PercLib.Models
