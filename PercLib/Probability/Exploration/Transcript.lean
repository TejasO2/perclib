/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New finite-transcript proofs on the canonical Bernoulli law, using pinned mathlib
product measures and the existing PercLib block-independence API. Adaptive queries
are functions of the previously recorded bits; no independence of the random
queried set and the answers is asserted. No upstream exploration proof is copied.
-/
module

public import PercLib.Meta.Tag

public import PercLib.Probability.ClosedProduct
public import PercLib.Probability.Transport.Pullback
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.InfinitePi
public import PercLib.Probability.ProductExpectation
public import PercLib.Probability.ProdBernoulliIndependence
public import Mathlib.Data.Sym.Sym2

/-!
# Exploration transcripts

Finite transcripts of queried coordinates, fixed or adaptive, have the product of their bit weights
as probability and factor from events on the unqueried coordinates.

## Main results

* `prodBernoulli_transcript`
* `prodBernoulli_transcript_inter`
* `adaptive_answers_eq_iff`
* `prodBernoulli_adaptive_answers`
* `prodBernoulli_adaptive_answers_inter`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

variable {ι J : Type*}

/-- Distinct queried coordinates retain their Bernoulli product law. -/
theorem prodBernoulli_map_query (p : ι → unitInterval) (e : J → ι)
    (he : Function.Injective e) :
    (prodBernoulli p).map (fun ω j => e j ∈ ω) =
      Measure.infinitePi (fun j => bernoulliMeasure True False (p (e j))) := by
  rw [prodBernoulli_eq_map, Measure.map_map (by fun_prop) measurable_setOfPred]
  exact Measure.map_infinitePi_infinitePi_of_inj he

/-- A transcript on finitely many distinct coordinates has the product of its bit weights. -/
theorem prodBernoulli_transcript [Fintype J] (p : ι → unitInterval)
    (e : J → ι) (he : Function.Injective e) (b : J → Bool) :
    prodBernoulli p {ω | ∀ j, e j ∈ ω ↔ b j = true} =
      ∏ j, if b j then (unitInterval.toNNReal (p (e j)) : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm (p (e j))) : ℝ≥0∞) := by
  have h := congrArg (fun μ : Measure (J → Prop) => μ {fun j => b j = true})
    (prodBernoulli_map_query p e he)
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    Measure.infinitePi_eq_pi, Measure.pi_singleton] at h
  convert h using 1
  · congr 1
    ext ω
    simp [funext_iff]
  · apply Finset.prod_congr rfl
    intro j _
    cases b j <;> simp [bernoulliMeasure_def]

/-- An event on unqueried coordinates factors from the transcript. No positivity is needed. -/
theorem prodBernoulli_transcript_inter [Fintype J] (p : ι → unitInterval)
    (e : J → ι) (he : Function.Injective e) (b : J → Bool)
    (B : Set (Set ((Set.range e)ᶜ : Set ι))) (hB : MeasurableSet B) :
    prodBernoulli p {ω | (∀ j, e j ∈ ω ↔ b j = true) ∧
      (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} =
      (∏ j, if b j then (unitInterval.toNNReal (p (e j)) : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm (p (e j))) : ℝ≥0∞)) *
      prodBernoulli p {ω | (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} := by
  let A : Set (Set (Set.range e)) := {η | ∀ j, (⟨e j, Set.mem_range_self j⟩ : Set.range e) ∈ η ↔
      b j = true}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    cases b j
    · simp only [Bool.false_eq_true, iff_false]
      exact (measurableSet_mem (⟨e j, Set.mem_range_self j⟩ : Set.range e)).compl
    · simpa using measurableSet_mem (⟨e j, Set.mem_range_self j⟩ : Set.range e)
  have h := prodBernoulli_block_inter p (Set.range e) (Set.range e)ᶜ
    disjoint_compl_right A B hA hB
  change prodBernoulli p {ω | (∀ j, e j ∈ ω ↔ b j = true) ∧
      (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} =
    prodBernoulli p {ω | ∀ j, e j ∈ ω ↔ b j = true} *
      prodBernoulli p {ω | (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} at h
  rwa [prodBernoulli_transcript p e he b] at h

/-- A deterministic adaptive run follows a fixed bit string exactly on its transcript
cylinder. The next query sees only the preceding bits. Apply this at a leaf's depth;
the path to that leaf fixes all its queries. No no-repeat hypothesis is needed for
this deterministic identity. -/
@[tag "86IX"] theorem adaptive_answers_eq_iff {n : ℕ}
    (next : (k : Fin n) → (Fin k.val → Bool) → ι)
    (answers : Set ι → Fin n → Bool)
    (hrun : ∀ ω k, answers ω k = true ↔
      next k (fun j => answers ω ⟨j.val, j.isLt.trans k.isLt⟩) ∈ ω)
    (b : Fin n → Bool) (ω : Set ι) :
    answers ω = b ↔ ∀ k,
      next k (fun j => b ⟨j.val, j.isLt.trans k.isLt⟩) ∈ ω ↔ b k = true := by
  constructor
  · intro h k
    rw [← h]
    exact (hrun ω k).symm
  · intro h
    funext k
    have hall : ∀ m, ∀ hm : m < n, answers ω ⟨m, hm⟩ = b ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hprefix : (fun j : Fin m => answers ω ⟨j.val, j.isLt.trans hm⟩) =
            (fun j : Fin m => b ⟨j.val, j.isLt.trans hm⟩) := by
          funext j
          exact ih j.val j.isLt _
        have hr := hrun ω ⟨m, hm⟩
        rw [hprefix] at hr
        have hb := hr.trans (h ⟨m, hm⟩)
        cases ha : answers ω ⟨m, hm⟩ <;> cases hc : b ⟨m, hm⟩ <;> simp_all
    exact hall k.val k.isLt

/-- Adaptive leaf probabilities use the distinct coordinates along that leaf.
Repeating a coordinate is explicitly excluded from this product formula. -/
theorem prodBernoulli_adaptive_answers {n : ℕ} (p : ι → unitInterval)
    (next : (k : Fin n) → (Fin k.val → Bool) → ι)
    (answers : Set ι → Fin n → Bool)
    (hrun : ∀ ω k, answers ω k = true ↔
      next k (fun j => answers ω ⟨j.val, j.isLt.trans k.isLt⟩) ∈ ω)
    (b : Fin n → Bool)
    (he : Function.Injective (fun k => next k (fun j => b ⟨j.val, j.isLt.trans k.isLt⟩))) :
    prodBernoulli p {ω | answers ω = b} =
      ∏ k, if b k then
        (unitInterval.toNNReal (p (next k (fun j => b ⟨j.val, j.isLt.trans k.isLt⟩))) : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm
        (p (next k (fun j => b ⟨j.val, j.isLt.trans k.isLt⟩)))) : ℝ≥0∞) := by
  simp_rw [adaptive_answers_eq_iff next answers hrun b]
  exact prodBernoulli_transcript p _ he b

/-- The actual adaptive leaf also factors from every measurable event on the complement
of its fixed transcript coordinates. -/
theorem prodBernoulli_adaptive_answers_inter {n : ℕ} (p : ι → unitInterval)
    (next : (k : Fin n) → (Fin k.val → Bool) → ι)
    (answers : Set ι → Fin n → Bool)
    (hrun : ∀ ω k, answers ω k = true ↔
      next k (fun j => answers ω ⟨j.val, j.isLt.trans k.isLt⟩) ∈ ω)
    (b : Fin n → Bool) (e : Fin n → ι)
    (heq : ∀ k, e k = next k (fun j => b ⟨j.val, j.isLt.trans k.isLt⟩))
    (he : Function.Injective e) (B : Set (Set ((Set.range e)ᶜ : Set ι)))
    (hB : MeasurableSet B) :
    prodBernoulli p {ω | answers ω = b ∧
      (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} =
      prodBernoulli p {ω | answers ω = b} *
        prodBernoulli p {ω | (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set ι)) ∈ B} := by
  have hleaf (ω) : answers ω = b ↔ ∀ k, e k ∈ ω ↔ b k = true := by
    simpa only [heq] using adaptive_answers_eq_iff next answers hrun b ω
  simp_rw [hleaf]
  rw [prodBernoulli_transcript p e he b]
  exact prodBernoulli_transcript_inter p e he b B hB

-- An empty transcript has probability one.
example (p : ι → unitInterval) :
    prodBernoulli p {ω | ∀ j : Fin 0, Fin.elim0 j ∈ ω ↔ true = true} = 1 := by simp

-- Distinct queried bonds may include a loop; the probability space retains it.
example (p : Sym2 Bool → unitInterval) :
    prodBernoulli p {ω | s(false, false) ∈ ω ∧ s(false, true) ∉ ω} =
      (unitInterval.toNNReal (p s(false, false)) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p s(false, true))) : ℝ≥0∞) := by
  have he : Function.Injective (fun b : Bool => if b then s(false, false) else s(false, true)) := by
    intro a b h
    cases a <;> cases b <;> simp_all
  simpa [Fintype.prod_bool, Bool.forall_bool, and_comm] using
    prodBernoulli_transcript p (fun b : Bool => if b then s(false, false) else s(false, true)) he id

-- A one-step deterministic execution satisfies the adaptive hypotheses.
open Classical in
example (p : ι → unitInterval) (i : ι) (b : Fin 1 → Bool) :
    prodBernoulli p {ω | (fun _ : Fin 1 => decide (i ∈ ω)) = b} =
      ∏ k, if b k then (unitInterval.toNNReal (p i) : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm (p i)) : ℝ≥0∞) := by
  exact prodBernoulli_adaptive_answers p (fun _ _ => i)
    (fun ω _ => decide (i ∈ ω)) (by intro ω k; simp) b
    (fun _ _ _ => Subsingleton.elim _ _)

end PercLib.Probability

namespace PercLib.Probability

/-- An injectively sampled configuration is measurable and has the corresponding product law. -/
theorem prodBernoulli_sample {I J : Type*} (q : I → unitInterval) {e : J → I}
    (he : Function.Injective e) :
    Measurable (fun ω : Set I => e ⁻¹' ω) ∧
      (prodBernoulli q).map (fun ω => e ⁻¹' ω) = prodBernoulli (q ∘ e) :=
  ⟨measurable_preimage_set e, prodBernoulli_map_preimage q he⟩

/-- Restrictions to a pairwise disjoint family of coordinate blocks are mutually independent. -/
theorem iIndepFun_prodBernoulli_blocks {I B : Type*} (q : I → unitInterval)
    (S : B → Set I) (hS : Pairwise (fun b c => Disjoint (S b) (S c))) :
    iIndepFun (fun b (ω : Set I) => (Subtype.val : S b → I) ⁻¹' ω) (prodBernoulli q) := by
  let e : (b : B) × S b → I := fun a => a.2
  have he : Function.Injective e := by
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    have hbc : b = c := by
      by_contra hn
      change (x : I) = (y : I) at h
      exact Set.disjoint_left.1 (hS hn) x.2 (h.symm ▸ y.2)
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext h)
  let R (b : B) (ω : Set I) : Set (S b) := Subtype.val ⁻¹' ω
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun b => measurable_preimage_set _)]
  change (prodBernoulli q).map (fun ω b => R b ω) =
    Measure.infinitePi (fun b => (prodBernoulli q).map (R b))
  simp_rw [show ∀ b, (prodBernoulli q).map (R b) =
    prodBernoulli (q ∘ (Subtype.val : S b → I)) from
      fun b => prodBernoulli_map_preimage q Subtype.val_injective]
  let m (i : I) := bernoulliMeasure True False (q i)
  let F (ω : I → Prop) (b : B) : Set (S b) := {j | ω j}
  have hm : (prodBernoulli q).map (fun ω b => R b ω) =
      (Measure.infinitePi m).map F := by
    have hR : Measurable (fun ω b => R b ω) := measurable_pi_iff.2
      fun b => measurable_preimage_set _
    have hset : Measurable (fun f : I → Prop => {i | f i}) :=
      MeasurableEquiv.setOfPred.measurable
    rw [prodBernoulli_eq_map, Measure.map_map hR hset]
    rfl
  rw [hm]
  let pull (ω : I → Prop) (a : (b : B) × S b) := ω (e a)
  let curry := MeasurableEquiv.piCurry (fun b (_ : S b) => Prop)
  let lift (f : (b : B) → S b → Prop) (b : B) : Set (S b) :=
    {j | f b j}
  have hmeas : Measurable lift := measurable_pi_iff.2 fun b =>
    MeasurableEquiv.setOfPred.measurable.comp (measurable_pi_apply b)
  have hpull : Measurable pull := measurable_pi_iff.2 fun a => measurable_pi_apply (e a)
  change (Measure.infinitePi m).map (lift ∘ curry ∘ pull) = _
  rw [← Measure.map_map hmeas (curry.measurable.comp hpull),
    ← Measure.map_map curry.measurable hpull, infinitePi_map_comp_injective m he]
  dsimp only [curry]
  rw [Measure.infinitePi_map_piCurry (μ := fun b (j : S b) => m j)]
  simpa only [lift, m, Function.comp_def, prodBernoulli_eq_map] using
    (Measure.infinitePi_map_pi
      (μ := fun b => Measure.infinitePi (fun j : S b => m j))
      (f := fun (b : B) (P : S b → Prop) => {j | P j})
      (fun _ => MeasurableEquiv.setOfPred.measurable))

/-- The probability that all coordinates in a countable set are closed. -/
theorem prodBernoulli_inter_eq_empty {I : Type*} (q : I → unitInterval)
    (T : Set I) [Countable T] :
    prodBernoulli q {ω | ω ∩ T = ∅} =
      ∏' i : T, ((1 : ℝ≥0∞) - unitInterval.toNNReal (q i)) := by
  have h : {ω : Set I | ω ∩ T = ∅} = {ω | ∀ i : T, (i : I) ∉ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    constructor
    · intro H i hi
      exact H i ⟨hi, i.2⟩
    · rintro H i ⟨hi, hT⟩
      exact H ⟨i, hT⟩ hi
  rw [h, prodBernoulli_forall_notMem q Subtype.val Subtype.val_injective]
  simp_rw [coe_toNNReal_symm_eq_one_sub]

/-- The closed probability for a summable intensity profile. -/
theorem prodBernoulli_inter_eq_empty_exp {I : Type*} (q : I → unitInterval)
    (T : Set I) [Countable T] (β : ℝ) (J : T → ℝ)
    (hs : Summable J) (hq : ∀ i : T, (q i : ℝ) = 1 - Real.exp (-β * J i)) :
    prodBernoulli q {ω | ω ∩ T = ∅} = ENNReal.ofReal (Real.exp (-β * ∑' i, J i)) := by
  rw [prodBernoulli_inter_eq_empty]
  have hterm (i : T) : (1 : ℝ≥0∞) - unitInterval.toNNReal (q i) =
      ENNReal.ofReal (Real.exp (-β * J i)) := by
    have hq' : (q i : ℝ) = 1 - Real.exp (-β * J i) := hq i
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (q i).2.1, hq']
    congr 1
    ring
  simp_rw [hterm]
  have hsum : HasSum (fun i => -β * J i) (-β * ∑' i, J i) := hs.hasSum.mul_left _
  have hprod := hsum.rexp
  apply HasProd.tprod_eq
  change Filter.Tendsto (fun s : Finset T => ∏ i ∈ s, ENNReal.ofReal (Real.exp (-β * J i)))
    (SummationFilter.unconditional T).filter (nhds _)
  simpa only [Function.comp_def, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod

end PercLib.Probability
