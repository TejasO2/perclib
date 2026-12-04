/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.DeterminedIndependence
public import PercLib.Probability.Transport.Pullback
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Resampling the complement of an observed coordinate set

The observed kernel keeps the observed configuration and fills its complement
with an independent product Bernoulli configuration.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

variable {ι : Type*}

/-- Assemble configurations on a set and its complement into one configuration. -/
def assembleObserved (S : Set ι) (η : Set S) (ξ : Set ↥Sᶜ) : Set ι :=
  Subtype.val '' η ∪ Subtype.val '' ξ

theorem measurable_assembleObserved (S : Set ι) :
    Measurable (fun p : Set S × Set ↥Sᶜ => assembleObserved S p.1 p.2) :=
  ((measurable_image_val S).comp measurable_fst).union
    ((measurable_image_val Sᶜ).comp measurable_snd)

theorem measurable_restrict_observed (S : Set ι) :
    Measurable (fun ω : Set ι => (Subtype.val ⁻¹' ω : Set S)) :=
  measurable_preimage_set Subtype.val

@[simp] theorem preimage_assembleObserved (S : Set ι) (η : Set S) (ξ : Set ↥Sᶜ) :
    (Subtype.val ⁻¹' assembleObserved S η ξ : Set S) = η := by
  ext x
  simp only [assembleObserved, mem_preimage, mem_union, mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, _, hxy⟩)
    · exact (Subtype.ext hxy : y = x) ▸ hy
    · exact (y.2 (hxy.symm ▸ x.2)).elim
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

theorem assembleObserved_preimages (S : Set ι) (ω : Set ι) :
    assembleObserved S (Subtype.val ⁻¹' ω) (Subtype.val ⁻¹' ω) = ω := by
  ext x
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hy
    · exact hy
  · intro hx
    by_cases h : x ∈ S
    · exact Or.inl ⟨⟨x, h⟩, hx, rfl⟩
    · exact Or.inr ⟨⟨x, h⟩, hx, rfl⟩

/-- The Markov kernel keeping the observed coordinates and resampling the others. -/
def observedKernel (q : ι → unitInterval) (S : Set ι) : Kernel (Set S) (Set ι) :=
  (Kernel.id ×ₖ Kernel.const (Set S) (prodBernoulli (fun i : ↥Sᶜ => q i))).map
    (fun p => assembleObserved S p.1 p.2)

instance (q : ι → unitInterval) (S : Set ι) : IsMarkovKernel (observedKernel q S) := by
  unfold observedKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_assembleObserved S)

theorem observedKernel_apply (q : ι → unitInterval) (S : Set ι) (η : Set S) :
    observedKernel q S η =
      (prodBernoulli (fun i : ↥Sᶜ => q i)).map (assembleObserved S η) := by
  ext A hA
  have hm := measurable_assembleObserved S
  have hη : Measurable (assembleObserved S η) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [observedKernel, Kernel.map_apply' _ hm _ hA,
    Kernel.id_prod_apply' _ _ (hm hA), Kernel.const_apply, Measure.map_apply hη hA]
  rfl

end PercLib.Probability
