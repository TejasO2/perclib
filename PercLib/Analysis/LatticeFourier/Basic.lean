/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Defs
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.Analysis.Fourier.Torus.Decay

/-! # Fourier inversion on the dual torus

Absolute summability gives a continuous transform with a uniform bound. The Fourier
coefficient at `x` recovers `f x` because Mathlib uses the negative character in its integral.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PercLib.Analysis

variable {d : Type*} [Fintype d] {f g : (d → ℤ) → ℂ}

theorem continuous_latticeFourier (hf : Summable fun x => ‖f x‖) :
    Continuous (latticeFourier f) :=
  continuous_tsum (fun x => (mFourier x).continuous.const_smul (f x)) hf
    (fun x θ => by simp [norm_smul])

theorem norm_latticeFourier_le (hf : Summable fun x => ‖f x‖) (θ : UnitAddTorus d) :
    ‖latticeFourier f θ‖ ≤ ∑' x, ‖f x‖ := by
  have hnorm (x : d → ℤ) : ‖f x • mFourier x θ‖ = ‖f x‖ := by simp [norm_smul]
  simpa only [latticeFourier, hnorm] using
    (norm_tsum_le_tsum_norm (f := fun x => f x • mFourier x θ)
      (by simpa only [hnorm] using hf))

theorem mFourierCoeff_latticeFourier (hf : Summable fun x => ‖f x‖) (x : d → ℤ) :
    mFourierCoeff (latticeFourier f) x = f x :=
  TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hf x

theorem eq_of_latticeFourier_ae_eq (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) (h : latticeFourier f =ᵐ[volume] latticeFourier g) : f = g := by
  funext x
  rw [← mFourierCoeff_latticeFourier hf x, ← mFourierCoeff_latticeFourier hg x]
  apply integral_congr_ae
  filter_upwards [h] with θ hθ
  rw [hθ]

/-- Parseval's pairing for absolutely summable lattice coefficients. -/
theorem hasSum_latticeFourier_pairing (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    HasSum (fun x => f x * conj (g x))
      (∫ θ, latticeFourier f θ * conj (latticeFourier g θ)) := by
  let F : C(UnitAddTorus d, ℂ) := ⟨latticeFourier f, continuous_latticeFourier hf⟩
  let G : C(UnitAddTorus d, ℂ) := ⟨latticeFourier g, continuous_latticeFourier hg⟩
  have hfCoeff (x : d → ℤ) : mFourierCoeff (F.toLp 2 volume ℂ) x = f x :=
    (mFourierCoeff_toLp F x).trans (mFourierCoeff_latticeFourier hf x)
  have hgCoeff (x : d → ℤ) : mFourierCoeff (G.toLp 2 volume ℂ) x = g x :=
    (mFourierCoeff_toLp G x).trans (mFourierCoeff_latticeFourier hg x)
  have hIntegral :
      (∫ θ, conj ((G.toLp 2 volume ℂ) θ) * (F.toLp 2 volume ℂ) θ) =
        ∫ θ, latticeFourier f θ * conj (latticeFourier g θ) := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toAEEqFun volume, G.coeFn_toAEEqFun volume] with θ hF hG
    change (F.toLp 2 volume ℂ) θ = F θ at hF
    change (G.toLp 2 volume ℂ) θ = G θ at hG
    rw [hF, hG, mul_comm]
  simpa only [hfCoeff, hgCoeff, hIntegral, mul_comm] using
    hasSum_prod_mFourierCoeff (G.toLp 2 volume ℂ) (F.toLp 2 volume ℂ)

/-- Plancherel's identity for absolutely summable lattice coefficients. -/
theorem hasSum_sq_norm_latticeFourier (hf : Summable fun x => ‖f x‖) :
    HasSum (fun x => ‖f x‖ ^ 2) (∫ θ, ‖latticeFourier f θ‖ ^ 2) := by
  let F : C(UnitAddTorus d, ℂ) := ⟨latticeFourier f, continuous_latticeFourier hf⟩
  have hCoeff (x : d → ℤ) : mFourierCoeff (F.toLp 2 volume ℂ) x = f x :=
    (mFourierCoeff_toLp F x).trans (mFourierCoeff_latticeFourier hf x)
  have hIntegral : (∫ θ, ‖(F.toLp 2 volume ℂ) θ‖ ^ 2) =
      ∫ θ, ‖latticeFourier f θ‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toAEEqFun volume] with θ hF
    change (F.toLp 2 volume ℂ) θ = F θ at hF
    rw [hF]
  simpa only [hCoeff, hIntegral] using hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)

end PercLib.Analysis
