/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.MomentDerivatives

/-!
# Intensity derivatives of partition functionals

The connected components index the blocks of the open partition. The fiber of the endpoint
map over an unordered pair of distinct blocks contains each crossing bond exactly once.

## Main results

* `hasDerivAt_expectation_partition`: the derivative is the expected sum of merger increments
  weighted by the total intensity derivative across each pair of blocks.
* `partition_powerSum_derivative_eq_card_mul_moment`: agreement with the existing rooted
  moment derivative for transitive intensities.
* `partition_powerSum_mergerSum_eq_card_mul_moment`: the merger formula for that functional
  equals the number of vertices times the rooted moment derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set SimpleGraph
open scoped NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

private theorem reachableSetoid_insert_eq_of_union_eq (ω : Config V) (a b c d : V)
    (h : cluster ω a ∪ cluster ω b = cluster ω c ∪ cluster ω d) :
    (openGraph (insert s(a, b) ω)).reachableSetoid =
      (openGraph (insert s(c, d) ω)).reachableSetoid := by
  apply Setoid.ext
  intro x y
  change y ∈ cluster (insert s(a, b) ω) x ↔ y ∈ cluster (insert s(c, d) ω) x
  by_cases hx : x ∈ cluster ω a ∪ cluster ω b
  · rw [cluster_insert_of_mem ω a b x hx, cluster_insert_of_mem ω c d x (h ▸ hx), h]
  · rw [cluster_insert_of_not_mem ω a b x hx,
      cluster_insert_of_not_mem ω c d x (fun hc => hx (h.symm ▸ hc))]

private theorem reachableSetoid_insert_eq_of_conn (ω : Config V) (a b : V)
    (hab : ω ∈ conn a b) :
    (openGraph (insert s(a, b) ω)).reachableSetoid = (openGraph ω).reachableSetoid := by
  have hc := (cluster_eq_iff_conn ω a b).2 hab
  apply Setoid.ext
  intro x y
  change y ∈ cluster (insert s(a, b) ω) x ↔ y ∈ cluster ω x
  by_cases hx : x ∈ cluster ω a ∪ cluster ω b
  · rw [cluster_insert_of_mem ω a b x hx, ← hc, union_self]
    have hxa : x ∈ cluster ω a := by simpa only [← hc, union_self] using hx
    rw [(cluster_eq_iff_conn ω a x).2 hxa]
  · rw [cluster_insert_of_not_mem ω a b x hx]

open Classical in
/-- The intensity derivative of the expected partition functional is the expected sum over
unordered pairs of distinct blocks of their crossing weight times the merger increment.
A merger is represented by inserting a bond between arbitrary chosen representatives of its
two blocks. The weight is summed over the fiber of the map taking a bond to its endpoint blocks. -/
theorem hasDerivAt_expectation_partition [Fintype V] [DecidableEq V]
    (lam : ℝ → Sym2 V → ℝ≥0) (w : Sym2 V → ℝ) (t : ℝ)
    (hlam : ∀ e, HasDerivAt (fun u => (lam u e : ℝ)) (w e) t) (f : Setoid V → ℝ) :
    HasDerivAt (fun u => ∫ ω, f (openGraph ω).reachableSetoid
        ∂law (intensityProfile (lam u) 1))
      (∫ ω,
        let G := openGraph ω
        let : Fintype G.ConnectedComponent := Fintype.ofFinite _
        let blocks := Sym2.map G.connectedComponentMk
        let mergeEdge := Sym2.map (fun C : G.ConnectedComponent => C.nonempty_supp.some)
        ∑ AB ∈ Finset.univ.filter (fun AB : Sym2 G.ConnectedComponent => ¬ AB.IsDiag),
          (∑ e ∈ Finset.univ.filter (fun e => blocks e = AB), w e) *
            (f (openGraph (insert (mergeEdge AB) ω)).reachableSetoid - f G.reachableSetoid)
        ∂law (intensityProfile (lam t) 1)) t := by
  have h := hasDerivAt_integral_intensityProfile lam w t hlam
    (fun ω => f (openGraph ω).reachableSetoid)
  refine h.congr_deriv ?_
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  filter_upwards with ω
  let G := openGraph ω
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let blocks := Sym2.map G.connectedComponentMk
  let mergeEdge := Sym2.map (fun C : G.ConnectedComponent => C.nonempty_supp.some)
  have hmerge (e : Sym2 V) :
      (openGraph (insert (mergeEdge (blocks e)) ω)).reachableSetoid =
        (openGraph (insert e ω)).reachableSetoid := by
    induction e using Sym2.ind with
    | _ a b =>
      have hcluster (v : V) :
          cluster ω (G.connectedComponentMk v).nonempty_supp.some = cluster ω v :=
        (cluster_eq_iff_conn ω _ _).2
          (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp
            (G.connectedComponentMk v).nonempty_supp.some_mem))
      change (openGraph (insert s((G.connectedComponentMk a).nonempty_supp.some,
        (G.connectedComponentMk b).nonempty_supp.some) ω)).reachableSetoid = _
      apply reachableSetoid_insert_eq_of_union_eq
      simp only [hcluster]
  have hterm (e : Sym2 V) :
      (if e ∈ ω then 0 else f (openGraph (insert e ω)).reachableSetoid -
          f G.reachableSetoid) =
      if (blocks e).IsDiag then 0 else
        f (openGraph (insert (mergeEdge (blocks e)) ω)).reachableSetoid -
          f G.reachableSetoid := by
    rw [hmerge]
    induction e using Sym2.ind with
    | _ a b =>
      change (if s(a, b) ∈ ω then 0 else _) = if s(G.connectedComponentMk a,
        G.connectedComponentMk b).IsDiag then 0 else _
      have hdiag : s(G.connectedComponentMk a, G.connectedComponentMk b).IsDiag ↔
          ω ∈ conn a b := Sym2.mk_isDiag_iff.trans ConnectedComponent.eq
      by_cases hc : ω ∈ conn a b
      · simp only [G, ite_eq_left (hdiag.mpr hc), reachableSetoid_insert_eq_of_conn ω a b hc,
          sub_self, ite_self]
      · have hab : a ≠ b := by
          rintro rfl
          exact hc (SimpleGraph.Reachable.refl a)
        have he : s(a, b) ∉ ω := fun he => hc (mem_conn_of_mem hab he)
        rw [ite_eq_right he, ite_eq_right (fun h => hc (hdiag.mp h))]
  trans ∑ e, w e * (if (blocks e).IsDiag then 0 else
    f (openGraph (insert (mergeEdge (blocks e)) ω)).reachableSetoid - f G.reachableSetoid)
  · exact Finset.sum_congr rfl (fun e _ => congrArg (w e * ·) (hterm e))
  rw [← Finset.sum_fiberwise Finset.univ blocks]
  rw [Finset.sum_filter (fun AB : Sym2 G.ConnectedComponent => ¬ AB.IsDiag)]
  apply Finset.sum_congr rfl
  intro AB _
  simp only [Finset.sum_mul]
  have hfiber (e : Sym2 V) (he : e ∈ Finset.univ.filter (fun e => blocks e = AB)) :
      blocks e = AB := (Finset.mem_filter.1 he).2
  by_cases hAB : AB.IsDiag
  · simp only [hAB, not_true_eq_false, ite_false]
    apply Finset.sum_eq_zero
    intro e he
    rw [hfiber e he, ite_eq_left hAB, mul_zero]
  · simp only [hAB, not_false_eq_true, ite_true]
    apply Finset.sum_congr rfl
    intro e he
    rw [hfiber e he, ite_eq_right hAB]

open Classical in
/-- For transitive intensities, the partition functional summing the `(k + 1)`st powers of
block sizes has derivative equal to the number of vertices times the rooted moment derivative
of order `k`. The functional is written as a sum over vertices: each block contributes its
size times its size to the `k`th power. -/
theorem partition_powerSum_derivative_eq_card_mul_moment [Fintype V] [DecidableEq V]
    (lam : ℝ → Sym2 V → ℝ≥0) (w : Sym2 V → ℝ) (t : ℝ)
    (hlam : ∀ e, HasDerivAt (fun u => (lam u e : ℝ)) (w e) t)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ u e, lam u (Sym2.map σ e) = lam u e)
    (o : V) (k : ℕ) {D : ℝ}
    (hD : HasDerivAt (fun u => ∫ ω, ∑ v : V,
      (({x | (openGraph ω).reachableSetoid v x} : Set V).ncard : ℝ) ^ k
      ∂law (intensityProfile (lam u) 1)) D t) :
    D = Fintype.card V * deriv
      (fun u => ∫ ω, ((cluster ω o).ncard : ℝ) ^ k ∂law (intensityProfile (lam u) 1)) t := by
  have hroot (u : ℝ) (a : V) :
      (∫ ω, ((cluster ω a).ncard : ℝ) ^ k ∂law (intensityProfile (lam u) 1)) =
        ∫ ω, ((cluster ω o).ncard : ℝ) ^ k ∂law (intensityProfile (lam u) 1) := by
    obtain ⟨σ, hσa, hσ⟩ := hT a o
    rw [← integral_image_sym2Map_of_invariant (lam u) σ (hσ u)
      (fun ω => ((cluster ω o).ncard : ℝ) ^ k)]
    apply integral_congr_ae
    filter_upwards with ω
    rw [← hσa, cluster_image, Set.ncard_image_of_injective _ σ.injective]
  have hsum : (fun u => ∫ ω, ∑ v : V,
      (({x | (openGraph ω).reachableSetoid v x} : Set V).ncard : ℝ) ^ k
      ∂law (intensityProfile (lam u) 1)) =
        fun u => (Fintype.card V : ℝ) *
          ∫ ω, ((cluster ω o).ncard : ℝ) ^ k ∂law (intensityProfile (lam u) 1) := by
    funext u
    change (∫ ω, ∑ v : V, ((cluster ω v).ncard : ℝ) ^ k
      ∂law (intensityProfile (lam u) 1)) = _
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    simp_rw [hroot u]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum] at hD
  have hm := hasDerivAt_moment_of_transitive lam w t hlam hT o k
  rw [hm.deriv]
  exact hD.unique (hm.const_mul _)

open Classical in
/-- The merger formula of `hasDerivAt_expectation_partition`, applied to the partition
functional summing the `(k + 1)`st powers of block sizes, agrees with the rooted moment
derivative of order `k` times the number of vertices, for transitive intensities. -/
theorem partition_powerSum_mergerSum_eq_card_mul_moment [Fintype V] [DecidableEq V]
    (lam : ℝ → Sym2 V → ℝ≥0) (w : Sym2 V → ℝ) (t : ℝ)
    (hlam : ∀ e, HasDerivAt (fun u => (lam u e : ℝ)) (w e) t)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ u e, lam u (Sym2.map σ e) = lam u e)
    (o : V) (k : ℕ) :
    (∫ ω,
        let G := openGraph ω
        let : Fintype G.ConnectedComponent := Fintype.ofFinite _
        let blocks := Sym2.map G.connectedComponentMk
        let mergeEdge := Sym2.map (fun C : G.ConnectedComponent => C.nonempty_supp.some)
        ∑ AB ∈ Finset.univ.filter (fun AB : Sym2 G.ConnectedComponent => ¬ AB.IsDiag),
          (∑ e ∈ Finset.univ.filter (fun e => blocks e = AB), w e) *
            ((∑ v : V, (({x | (openGraph (insert (mergeEdge AB) ω)).reachableSetoid v x} :
                Set V).ncard : ℝ) ^ k) -
              ∑ v : V, (({x | G.reachableSetoid v x} : Set V).ncard : ℝ) ^ k)
        ∂law (intensityProfile (lam t) 1)) =
      Fintype.card V * deriv
        (fun u => ∫ ω, ((cluster ω o).ncard : ℝ) ^ k ∂law (intensityProfile (lam u) 1)) t :=
  partition_powerSum_derivative_eq_card_mul_moment lam w t hlam hT o k
    (hasDerivAt_expectation_partition lam w t hlam
      (fun π => ∑ v : V, (({x | π v x} : Set V).ncard : ℝ) ^ k))

end PercLib.Percolation.Bond
