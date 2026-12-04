/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Fourier transform on the integer lattice

The positive-sign Fourier transform of coefficients on the integer lattice is their series
against the characters of the dual unit torus.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The positive-sign transform. For an absolutely summable coefficient function the series
converges absolutely at every point of the torus. -/
noncomputable def latticeFourier {d : Type*} [Fintype d] (f : (d → ℤ) → ℂ)
    (θ : UnitAddTorus d) : ℂ :=
  ∑' x, f x • UnitAddTorus.mFourier x θ

/-- The same transform in radians, where each coordinate has period `2π`. -/
noncomputable def latticeFourierRadians {d : Type*} [Fintype d] (f : (d → ℤ) → ℂ)
    (k : d → ℝ) : ℂ :=
  latticeFourier f (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))

/-- The zeroth convolution power is unit mass at the origin. Successive powers convolve
on the right with `f`. -/
noncomputable def latticeConvolutionPow {d : Type*} (f : (d → ℤ) → ℂ) :
    ℕ → (d → ℤ) → ℂ
  | 0 => by
      classical
      exact fun x => if x = 0 then 1 else 0
  | n + 1 => fun x => ∑' y, latticeConvolutionPow f n y * f (x - y)

end PercLib.Analysis
