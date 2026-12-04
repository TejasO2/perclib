/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.LongRange.RestorationDerivativeGeneral

/-!
# Definitions for the radius-one corner computation

These abbreviations and the real-valued moment retain the canonical sup-norm power-law cut-off
percolation law on the entire infinite lattice. They do not introduce a finite-graph proxy or a
new intensity assumption. The proof statements that constrain this model are in `MomentCorner`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open PercLib.Percolation.Bond PercLib.Probability PercLib.Analysis
open scoped ENNReal NNReal Topology

namespace PercLib.Models.LongRange.Corner

variable {d : ℕ}

/-- The power-law profile `s ↦ s^(-(d+α))`, with normalising constant `1` (the wiki articles use
`1/(d+α)`). -/
noncomputable abbrev prof (d : ℕ) (α : ℝ) : ℝ → ℝ :=
  PercLib.Models.LongRange.powerLawProfile 1 ((d : ℝ) + α)

/-- The sup norm on `ℝ^d` as a seminorm; it is applied to `ℤ^d` through the cast. -/
noncomputable abbrev snorm (d : ℕ) : Seminorm ℝ (Fin d → ℝ) := normSeminorm ℝ (Fin d → ℝ)

/-- The cut-off bond law `μ_{β,r}` of Definition I.1.5 (Hutchcroft, arXiv:2508.18807) for the
sup-norm power-law profile `prof d α`. -/
noncomputable abbrev mu (d : ℕ) (α : ℝ) (β : ℝ≥0) (r : ℝ) : Measure (Config (Fin d → ℤ)) :=
  law (intensityProfile (PercLib.Models.LongRange.cutoffKernel (d := d) (snorm d) (prof d α) r) β)

/-- The real `p`-th root moment `E_{μ_r} |C(0)|^p`, as a Bochner integral of `toReal`. An infinite
cluster contributes `0`, and the value is `0` if the integrand is not integrable; it equals
`(rootMoment (mu d α β r) 0 p).toReal` when `C(0)` is a.s. finite and that moment is finite. -/
noncomputable def moment (d : ℕ) (α : ℝ) (β : ℝ≥0) (p : ℕ) (r : ℝ) : ℝ :=
  ∫ ω, (((cluster ω (0 : Fin d → ℤ)).encard : ℝ≥0∞) ^ p).toReal ∂(mu d α β r)


end PercLib.Models.LongRange.Corner
