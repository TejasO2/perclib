/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.SpatialMoments.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Cutoff correlation length

The mass-weighted correlation length is the spatial moment per unit susceptibility,
raised to the reciprocal moment order.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*} [AddGroup V]

/-- Mass-weighted correlation length of order `p` at cutoff `r`.
Here `N x` is the distance from the root `o` to `x`.
For a displacement weight on an additive group, use `fun x => N₀ (x - o)`. -/
def corrLength (N : V → ℝ≥0∞) (q : ℝ → Sym2 V → unitInterval)
    (o : V) (p r : ℝ) : ℝ≥0∞ :=
  (spatialMoment (q r) o (fun x => N x ^ p) / chi (q r) o) ^ (1 / p)

/-- The mass-weighted correlation lengths `corrLength N q o p r` are bounded by a
constant times the cutoff, with a separate finite constant for each positive order. -/
@[tag "J7SM"]
def CorrLengthCondition (N : V → ℝ≥0∞) (q : ℝ → Sym2 V → unitInterval) (o : V) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ≥0, ∀ r : ℝ, 1 ≤ r →
    corrLength N q o p r ≤ (C : ℝ≥0∞) * ENNReal.ofReal r

theorem corrLength_def (N : V → ℝ≥0∞) (q : ℝ → Sym2 V → unitInterval)
    (o : V) (p r : ℝ) :
    corrLength N q o p r =
      (spatialMoment (q r) o (fun x => N x ^ p) / chi (q r) o) ^ (1 / p) :=
  rfl

theorem corrLengthCondition_iff (N : V → ℝ≥0∞) (q : ℝ → Sym2 V → unitInterval) (o : V) :
    CorrLengthCondition N q o ↔
      ∀ p : ℝ, 0 < p → ∃ C : ℝ≥0, ∀ r : ℝ, 1 ≤ r →
        corrLength N q o p r ≤ (C : ℝ≥0∞) * ENNReal.ofReal r :=
  Iff.rfl

theorem corrLength_le_iff (N : V → ℝ≥0∞) (q : ℝ → Sym2 V → unitInterval)
    (o : V) {p r : ℝ} (hp : 0 < p) (hχ : chi (q r) o ≠ 0)
    (hχ' : chi (q r) o ≠ ∞) {b : ℝ≥0∞} :
    corrLength N q o p r ≤ b ↔
      spatialMoment (q r) o (fun x => N x ^ p) ≤ b ^ p * chi (q r) o := by
  rw [corrLength_def, one_div, ENNReal.rpow_inv_le_iff hp, ENNReal.div_le_iff hχ hχ']

end PercLib.Percolation.Bond
