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

theorem continuous_latticeFourierRadians (hf : Summable fun x => ‖f x‖) :
    Continuous (latticeFourierRadians f) := by
  apply (continuous_latticeFourier hf).comp
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' 1).comp ((continuous_apply i).div_const _)

theorem norm_latticeFourierRadians_le (hf : Summable fun x => ‖f x‖) (k : d → ℝ) :
    ‖latticeFourierRadians f k‖ ≤ ∑' x, ‖f x‖ :=
  norm_latticeFourier_le hf _

/-- Shifting each coordinate by an integer multiple of `2π` leaves the transform unchanged. -/
theorem latticeFourierRadians_add_period (k : d → ℝ) (m : d → ℤ) :
    latticeFourierRadians f (fun i => k i + (m i : ℝ) * (2 * Real.pi)) =
      latticeFourierRadians f k := by
  unfold latticeFourierRadians
  congr 1
  funext i
  have hp : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [add_div, mul_div_cancel_right₀ _ hp, AddCircle.coe_add]
  rw [← mul_one (m i : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem latticeFourierRadians_eq_tsum (k : d → ℝ) :
    latticeFourierRadians f k =
      ∑' x, f x * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  classical
  unfold latticeFourierRadians latticeFourier
  congr 1
  funext x
  simp only [smul_eq_mul]
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp <;> ring

end PercLib.Analysis
