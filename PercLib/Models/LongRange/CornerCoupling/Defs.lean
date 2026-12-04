/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module
public import PercLib.Models.LongRange.CutoffMonotone
public import PercLib.Models.LongRange.CutoffCorner
public import PercLib.Models.LongRange.UncappedMomentContinuity
public import PercLib.Probability.Superposition
public import PercLib.Probability.ClosedProduct
public import PercLib.Probability.CapMoment
public import PercLib.Percolation.Bond.ClosedCertificates

/-!
# Definitions for the softened-edge coupling between integer cutoff radii

For `n ∈ ℕ` and `r ∈ [n,n+1)`, the kernel profile at radius `r` is equal in law to the
independent union of the radius-`n` configuration and an independent reopening configuration.
The definitions retain existing short edges with a uniform retention probability and reopen
closed short edges independently. They concern the full infinite lattice, not a finite proxy.
-/

@[expose] public section

open MeasureTheory Set Filter
open PercLib.Percolation.Bond
open scoped ENNReal NNReal unitInterval Topology

namespace PercLib.Models.LongRange

variable {d : ℕ}

/-- The supremum-norm model norm `‖·‖∞` on `ℝ^d`, i.e. `ModelNorm.ofNorm (Fin d → ℝ)`; lattice
points enter through the cast `ℤ^d → ℝ^d` (see `supModelNorm_intCast_comp_sub`). -/
noncomputable abbrev supModelNorm (d : ℕ) : PercLib.Analysis.ModelNorm (Fin d → ℝ) :=
  PercLib.Analysis.ModelNorm.ofNorm (Fin d → ℝ)

/-- The sup-norm length `‖x - y‖∞` of the unordered pair `{x, y}` of lattice points. It is `0`
on the diagonal `s(x, x)` and always a natural number (`exists_nat_edgeLen`). -/
noncomputable def edgeLen (e : Sym2 (Fin d → ℤ)) : ℝ :=
  Sym2.lift ⟨fun x y => ‖x - y‖, fun x y => norm_sub_rev x y⟩ e

/-- The edge set of the cut-off at integer scale `n`: pairs of distinct points of sup-norm
length at most `n` (empty for `n = 0`). For every `r ∈ [n, n+1)` the support of the cut-off
kernel `J_r` is contained in this set; edges of length exactly `n` carry `J_n = 0` at `r = n`,
and equality of supports also needs `K` strictly decreasing. -/
def scaleSupport (n : ℕ) : Set (Sym2 (Fin d → ℤ)) :=
  {e | 0 < edgeLen e ∧ edgeLen e ≤ (n : ℝ)}

open Classical in
/-- The **softening factor** of the cut-off at integer scale `n`: `1` off the scale-`n` support
and `exp (-(β (K n - K r)))` on it, the probability that an edge closed at scale `n` is still
closed at scale `r`. No hypothesis on `r` or `K` is built in: the value is a probability only
when `K r ≤ K n` (e.g. `K` antitone and `n ≤ r`), and the coupling lemmas assume
`r ∈ [n, n+1)`. -/
noncomputable def softenFactor (K : ℝ → ℝ) (β : ℝ≥0) (n : ℕ) (r : ℝ)
    (e : Sym2 (Fin d → ℤ)) : ℝ :=
  if e ∈ scaleSupport n then Real.exp (-(β : ℝ) * (K (n : ℝ) - K r)) else 1

open Classical in
/-- The **reopening profile**: a closed edge of the scale-`n` support is reopened
independently with probability `ρ`; edges off the support (including the diagonal) get `0`.
The coupling uses `ρ = 1 - exp (-(β (K n - K r)))`. -/
noncomputable def reopenProfile (n : ℕ) (ρ : unitInterval) :
    Sym2 (Fin d → ℤ) → unitInterval :=
  fun e => if e ∈ scaleSupport n then ρ else 0

end PercLib.Models.LongRange
