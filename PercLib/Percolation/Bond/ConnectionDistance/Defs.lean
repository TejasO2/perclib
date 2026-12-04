/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.CorrelationLength

/-!
# Extended connection distance

The extended connection distance is the negative logarithm of the two-point function.
It satisfies the triangle inequality and is infinite exactly when the connection probability
is zero.

## Main results

* `connDist`
* `connDist_eq_top_iff`
* `connDist_le_add`
-/

@[expose] public section

open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The extended connection distance `-log τ(x, y)`. -/
@[tag "NZMZ"]
noncomputable def connDist (q : Sym2 V → unitInterval) (x y : V) : EReal :=
  -ENNReal.log (tau q x y)

/-- The extended connection distance is the negative extended logarithm. -/
theorem connDist_def (q : Sym2 V → unitInterval) (x y : V) :
    connDist q x y = -ENNReal.log (tau q x y) := rfl

/-- Connection distances are nonnegative. -/
theorem connDist_nonneg (q : Sym2 V → unitInterval) (x y : V) :
    0 ≤ connDist q x y := by
  rw [connDist_def, EReal.neg_nonneg, ← ENNReal.log_one]
  exact ENNReal.log_le_log (tau_le_one q x y)

/-- The distance is infinite exactly when the connection probability vanishes. -/
@[simp]
theorem connDist_eq_top_iff (q : Sym2 V → unitInterval) (x y : V) :
    connDist q x y = ⊤ ↔ tau q x y = 0 := by
  rw [connDist_def, EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff]

/-- The distance from a vertex to itself is zero. -/
@[simp]
theorem connDist_self (q : Sym2 V → unitInterval) (x : V) : connDist q x x = 0 :=
  neg_log_tau_self q x

/-- The extended connection distance is symmetric. -/
theorem connDist_comm (q : Sym2 V → unitInterval) (x y : V) :
    connDist q x y = connDist q y x :=
  neg_log_tau_comm q x y

/-- The triangle inequality for the extended connection distance. -/
theorem connDist_le_add [Countable V] (q : Sym2 V → unitInterval) (x y z : V) :
    connDist q x z ≤ connDist q x y + connDist q y z :=
  neg_log_tau_le_add q x y z

/-- At positive connection probability, the extended distance agrees with the real formula. -/
theorem connDist_eq_neg_log_toReal (q : Sym2 V → unitInterval) (x y : V)
    (h : 0 < tau q x y) :
    connDist q x y = ((-Real.log (tau q x y).toReal : ℝ) : EReal) := by
  rw [connDist_def, ENNReal.log_pos_real' (tau_toReal_pos h), EReal.coe_neg]

end PercLib.Percolation.Bond
