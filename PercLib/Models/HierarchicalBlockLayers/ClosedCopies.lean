/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New for this project. No upstream proof is copied.
-/
module

public import PercLib.Models.HierarchicalBlockLayers.Defs
public import PercLib.Probability.ClosedProduct

/-!
# All copies of a finite set closed

Under the layer law `prodBernoulli (layerProfile L s β)`, a copy `i` is closed with probability
`exp(-β w_i)`, where `w_i = layerWeight L s i`. Hence a finite set `F` of copies is entirely
closed with probability `exp(-β ∑_{i ∈ F} w_i)`. This is the factor charged by the suppressed
next-layer copies in the hierarchical runaway argument.

## Main results

* `prodBernoulli_layerProfile_disjoint_eq_exp`: `P(F closed) = exp(-β ∑_{i ∈ F} w_i)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PercLib.Models.HierarchicalLayers

open PercLib.Probability

variable {A : Type*} [AddCommGroup A]

/-- Under the layer law, a finite set `F` of copies is entirely closed with probability
`exp(-β ∑_{i ∈ F} layerWeight L s i)`. -/
theorem prodBernoulli_layerProfile_disjoint_eq_exp (L s : ℝ) (β : ℝ≥0)
    (F : Finset (ℕ × Sym2 (ℕ →₀ A))) :
    prodBernoulli (layerProfile L s β) {η | Disjoint η (F : Set (ℕ × Sym2 (ℕ →₀ A)))} =
      ENNReal.ofReal (Real.exp (-(β : ℝ) * ∑ i ∈ F, (layerWeight L s i : ℝ))) := by
  have hset : {η : Set (ℕ × Sym2 (ℕ →₀ A)) | Disjoint η (F : Set _)} =
      {η | ∀ a : (F : Set (ℕ × Sym2 (ℕ →₀ A))), (a : ℕ × Sym2 (ℕ →₀ A)) ∉ η} := by
    ext η
    simp only [mem_ofPred_eq, Subtype.forall, disjoint_right]
  have hfac : ∀ i : ℕ × Sym2 (ℕ →₀ A),
      (unitInterval.toNNReal (unitInterval.symm (layerProfile L s β i)) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(β : ℝ) * layerWeight L s i)) := by
    intro i
    rw [coe_toNNReal_symm_eq_one_sub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _)]
    congr 1
    simp only [unitInterval.coe_toNNReal, coe_layerProfile, neg_mul, sub_sub_cancel]
  rw [hset, prodBernoulli_forall_notMem _ _ Subtype.val_injective, tprod_fintype]
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.mul_sum]
  congr 2
  exact Finset.sum_coe_sort F fun i => -(β : ℝ) * layerWeight L s i

end PercLib.Models.HierarchicalLayers
