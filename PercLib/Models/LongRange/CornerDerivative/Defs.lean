/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.LongRange.FluxRightLimit

/-!
# Definitions for the corner derivative-value bridge

These transparent definitions present the strict and closed radial selectors, the uncapped
weighted pivotal flux and the actual toReal `p`-th cutoff root moment on the full infinite lattice.
No capped cluster, finite-window model or replacement critical intensity occurs here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open PercLib.Percolation.Bond PercLib.Probability PercLib.Analysis
open scoped ENNReal NNReal Topology

namespace PercLib.Models.LongRange

/-- The strict-ball radial selector at scale `r`: an edge of length `s` is kept when `s < r`.
It is the indicator of `Set.Iio r` (`kernelSelStrict_eq_indicator`). -/
def kernelSelStrict (r : ℝ) : ℝ → ℝ := fun s => if s < r then 1 else 0

/-- The closed-ball radial selector at scale `n`: an edge of length `s` is kept when `s ≤ n`.
It is the indicator of `Set.Iic n` (`kernelSelClosed_eq_indicator`). -/
def kernelSelClosed (n : ℝ) : ℝ → ℝ := fun s => if s ≤ n then 1 else 0

/-- The rate factor `β |K'(r)| = β (d + α) r^(-(d + α) - 1)` of the power-law profile
`K s = s^(-(d + α))` at scale `r`. Meant for `r > 0`; for `r ≤ 0` the value is `Real.rpow`'s
junk value. -/
def powerLawRate (d : ℕ) (α : ℝ) (β : ℝ≥0) (r : ℝ) : ℝ :=
  (β : ℝ) * (((d : ℝ) + α) * r ^ (-((d : ℝ) + α) - 1))

/-- The per-edge pivotal difference `E_r[|C(0)|^p (ω ∪ {e}) - |C(0)|^p (ω \ {e})]` of the `p`-th
root cluster-moment observable under the cut-off law at scale `r` (sup norm on `ℤ^d`). The
difference is taken in `ℝ≥0∞` (truncated) before `toReal`, so a configuration whose inserted
cluster is infinite contributes `0`. It is `∫ CapFlux.capIncLim 0 e p`
(`pivotalDefect_eq_integral_capIncLim`). -/
def pivotalDefect (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (r : ℝ)
    (e : Sym2 (Fin d → ℤ)) : ℝ :=
  ∫ ω, (((cluster (insert e ω) (0 : Fin d → ℤ)).encard : ℝ≥0∞) ^ p -
    ((cluster (ω \ {e}) (0 : Fin d → ℤ)).encard : ℝ≥0∞) ^ p).toReal
    ∂(law (intensityProfile (cutoffKernel (normSeminorm ℝ (Fin d → ℝ))
      (powerLawProfile 1 ((d : ℝ) + α)) r) β))

/-- The per-edge weight `sel ‖x - y‖∞ · β |K'(r)| · exp (-β J_r(e))` of the pivotal flux at
scale `r` with radial selector `sel`, for the sup norm; it is `0` on loops `s(x, x)`. With
`sel = kernelSelStrict r` it is `CapFlux.plWeight` (`plWeight_eq_pivotalWeight`). -/
def pivotalWeight (d : ℕ) (α : ℝ) (β : ℝ≥0) (sel : ℝ → ℝ) (r : ℝ)
    (e : Sym2 (Fin d → ℤ)) : ℝ :=
  (radialKernel (normSeminorm ℝ (Fin d → ℝ)) sel e : ℝ) *
    (powerLawRate d α β r *
      Real.exp (-(β : ℝ) * (cutoffKernel (normSeminorm ℝ (Fin d → ℝ))
        (powerLawProfile 1 ((d : ℝ) + α)) r e : ℝ)))

/-- The whole weighted pivotal flux `∑ₑ pivotalWeight e · pivotalDefect e` at scale `r` with
radial selector `sel`. The sum is a `tsum`, so it is `0` when the family is not summable. -/
def pivotalFlux (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (sel : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑' e : Sym2 (Fin d → ℤ), pivotalWeight d α β sel r e * pivotalDefect d α β p r e

/-- The pivotal flux with the **strict-ball** selector at its own scale (the derivative on a
corner-free window). -/
def fluxOpen (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (r : ℝ) : ℝ :=
  pivotalFlux d α β p (kernelSelStrict r) r

/-- The pivotal flux with the **closed-ball** selector at scale `n` (the right limit at `n`). -/
def fluxClosedAt (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (n : ℝ) : ℝ :=
  pivotalFlux d α β p (kernelSelClosed n) n

/-- The real `p`-th root moment `E_r[|C(0)|^p]` of the cut-off law at scale `r` (sup norm), as
the `toReal` of the lower integral; it is `0` when the moment is infinite. It is definitionally
`(rootMoment μ_r 0 p).toReal` (`momToReal_eq_rootMoment_toReal`). -/
def momToReal (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (r : ℝ) : ℝ :=
  (∫⁻ ω, ((cluster ω (0 : Fin d → ℤ)).encard : ℝ≥0∞) ^ p
    ∂(law (intensityProfile (cutoffKernel (normSeminorm ℝ (Fin d → ℝ))
      (powerLawProfile 1 ((d : ℝ) + α)) r) β))).toReal


end PercLib.Models.LongRange
