/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Analysis.Fourier.Torus.Decay

/-! # Fourier inversion on the dual torus

Absolute summability gives a continuous transform with a uniform bound. The Fourier
coefficient at `x` recovers `f x` because Mathlib uses the negative character in its integral.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate Pointwise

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

theorem mFourier_radians (x : d → ℤ) (k : d → ℝ) :
    mFourier x (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp <;> ring


theorem latticeFourierRadians_eq_tsum (k : d → ℝ) :
    latticeFourierRadians f k =
      ∑' x, f x * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  simp only [latticeFourierRadians, latticeFourier, smul_eq_mul, mFourier_radians]

/-- Integrating a function of the radian coordinates over the dual torus is normalized
Lebesgue integration over the box of side length `2π`. -/
theorem integral_torus_eq_radian_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : UnitAddTorus d → E) :
    (∫ θ, F θ) = ((2 * Real.pi) ^ Fintype.card d)⁻¹ •
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        F (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  classical
  let R : ℝ := 2 * Real.pi
  have hR : 0 < R := Real.two_pi_pos
  let S : Set (d → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  let G : (d → ℝ) → E := fun k => F (fun i => ((k i / R : ℝ) : UnitAddCircle))
  have hG (x : d → ℝ) : G (R • x) = F (fun i => x i) := by
    unfold G
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne']
  have hS : R • S = Set.pi Set.univ (fun _ => Set.Ioc (-Real.pi) Real.pi) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [S, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Pi.smul_apply,
      smul_eq_mul, ← div_eq_inv_mul, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [lt_div_iff₀ hR, div_le_iff₀ hR]
    have hleft : (-1 / 2 : ℝ) * R = -Real.pi := by dsimp [R]; ring
    have hright : (-1 / 2 + 1 : ℝ) * R = Real.pi := by dsimp [R]; ring
    rw [hleft, hright]
  calc
    (∫ θ, F θ) = ∫ x in S, G (R • x) := by
      simpa only [hG, S] using UnitAddTorus.integral_preimage F (fun _ => -1 / 2)
    _ = (R ^ Fintype.card d)⁻¹ • ∫ k in R • S, G k := by
      simpa only [Module.finrank_pi] using
        Measure.setIntegral_comp_smul_of_pos volume G S hR
    _ = _ := by
      rw [hS, setIntegral_congr_set (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : d => volume))]
      rfl

theorem latticeFourierRadians_inversion (hf : Summable fun x => ‖f x‖) (x : d → ℤ) :
    f x = ((2 * Real.pi) ^ Fintype.card d)⁻¹ •
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        latticeFourierRadians f k * Complex.exp (-Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  rw [← mFourierCoeff_latticeFourier hf x]
  unfold mFourierCoeff
  rw [integral_torus_eq_radian_box]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  change mFourier (-x) _ * latticeFourierRadians f k = _
  rw [mul_comm, mFourier_radians]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Convolution preserves absolute summability and transforms to pointwise multiplication. -/
theorem latticeFourier_convolution (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    (Summable fun x => ‖∑' y, f y * g (x - y)‖) ∧
      (∀ θ, latticeFourier (fun x => ∑' y, f y * g (x - y)) θ =
        latticeFourier f θ * latticeFourier g θ) ∧
      (∑' x, ‖∑' y, f y * g (x - y)‖) ≤ (∑' x, ‖f x‖) * (∑' y, ‖g y‖) := by
  let e : ((d → ℤ) × (d → ℤ)) ≃ ((d → ℤ) × (d → ℤ)) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => Prod.ext (by abel) rfl
      right_inv := fun p => Prod.ext rfl (by abel) }
  have hsum : Summable fun p : (d → ℤ) × (d → ℤ) => ‖f p.2 * g (p.1 - p.2)‖ :=
    e.summable_iff.mpr (hf.mul_norm hg)
  have hle (x : d → ℤ) : ‖∑' y, f y * g (x - y)‖ ≤ ∑' y, ‖f y * g (x - y)‖ :=
    norm_tsum_le_tsum_norm (hsum.prod_factor x)
  have hc := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum.prod
  refine ⟨hc, ?_, ?_⟩
  swap
  · calc
      (∑' x, ‖∑' y, f y * g (x - y)‖) ≤ ∑' x, ∑' y, ‖f y * g (x - y)‖ :=
        hc.tsum_le_tsum hle hsum.prod
      _ = ∑' p : (d → ℤ) × (d → ℤ), ‖f p.2 * g (p.1 - p.2)‖ := hsum.tsum_prod.symm
      _ = ∑' p : (d → ℤ) × (d → ℤ), ‖f p.1 * g p.2‖ := e.tsum_eq _
      _ = (∑' x, ‖f x‖) * (∑' y, ‖g y‖) := by
        simp only [norm_mul]
        exact (hf.tsum_mul_tsum hg
          (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))).symm
  intro θ
  let a : (d → ℤ) → ℂ := fun x => f x * mFourier x θ
  let b : (d → ℤ) → ℂ := fun x => g x * mFourier x θ
  have ha : Summable fun x => ‖a x‖ := by simpa [a, norm_mul] using hf
  have hb : Summable fun x => ‖b x‖ := by simpa [b, norm_mul] using hg
  have hprod : Summable fun p : (d → ℤ) × (d → ℤ) => a p.2 * b (p.1 - p.2) :=
    e.summable_iff.mpr (summable_mul_of_summable_norm ha hb)
  simp only [latticeFourier, smul_eq_mul]
  change (∑' x, (∑' y, f y * g (x - y)) * mFourier x θ) = (∑' x, a x) * ∑' y, b y
  rw [tsum_mul_tsum_of_summable_norm ha hb]
  calc
    (∑' x, (∑' y, f y * g (x - y)) * mFourier x θ) =
        ∑' x, ∑' y, a y * b (x - y) := by
      congr 1
      funext x
      rw [((hsum.prod_factor x).of_norm).tsum_mul_right]
      congr 1
      funext y
      dsimp [a, b]
      rw [show mFourier x θ = mFourier y θ * mFourier (x - y) θ by
        rw [← mFourier_add, show y + (x - y) = x by abel]]
      ring
    _ = ∑' p : (d → ℤ) × (d → ℤ), a p.2 * b (p.1 - p.2) := hprod.tsum_prod.symm
    _ = ∑' p : (d → ℤ) × (d → ℤ), a p.1 * b p.2 := e.tsum_eq _

/-- Equality almost everywhere on the radian box determines the lattice coefficients. -/
theorem eq_of_latticeFourierRadians_ae_eq (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖)
    (h : latticeFourierRadians f =ᵐ[volume.restrict
      (Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi))] latticeFourierRadians g) : f = g := by
  funext x
  rw [latticeFourierRadians_inversion hf x, latticeFourierRadians_inversion hg x]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

theorem latticeFourierRadians_pairing (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    HasSum (fun x => f x * conj (g x))
      (((2 * Real.pi) ^ Fintype.card d)⁻¹ •
        ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          latticeFourierRadians f k * conj (latticeFourierRadians g k)) := by
  have h := hasSum_latticeFourier_pairing hf hg
  rw [integral_torus_eq_radian_box] at h
  exact h

theorem hasSum_sq_norm_latticeFourierRadians (hf : Summable fun x => ‖f x‖) :
    HasSum (fun x => ‖f x‖ ^ 2)
      (((2 * Real.pi) ^ Fintype.card d)⁻¹ •
        ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ‖latticeFourierRadians f k‖ ^ 2) := by
  have h := hasSum_sq_norm_latticeFourier hf
  rw [integral_torus_eq_radian_box] at h
  exact h

theorem latticeFourierRadians_convolution (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) (k : d → ℝ) :
    latticeFourierRadians (fun x => ∑' y, f y * g (x - y)) k =
      latticeFourierRadians f k * latticeFourierRadians g k :=
  (latticeFourier_convolution hf hg).2.1 _

/-- The transform of an absolutely summable real even function is its real cosine series. -/
theorem latticeFourierRadians_eq_cosine_tsum {u : (d → ℤ) → ℝ}
    (hu : Summable fun x => ‖u x‖) (heven : Function.Even u) (k : d → ℝ) :
    latticeFourierRadians (fun x => (u x : ℂ)) k =
      ((∑' x, u x * Real.cos (∑ i, k i * (x i : ℝ))) : ℂ) := by
  classical
  let t : (d → ℤ) → ℝ := fun x => ∑ i, k i * (x i : ℝ)
  let a : (d → ℤ) → ℂ := fun x => (u x : ℂ) * Complex.exp (Complex.I * (t x : ℂ))
  have ht (x : d → ℤ) : t (-x) = -t x := by
    simp [t, mul_neg, Finset.sum_neg_distrib]
  have ha : Summable a := Summable.of_norm (by simpa [a, norm_mul, Complex.norm_exp_I_mul_ofReal]
    using hu)
  have hneg : Summable (fun x => a (-x)) := (Equiv.neg (d → ℤ)).summable_iff.mpr ha
  have havg (x : d → ℤ) :
      ((u x * Real.cos (t x) : ℝ) : ℂ) = (a x + a (-x)) * (2 : ℂ)⁻¹ := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos]
    simp only [a, ht, heven, Complex.ofReal_neg, Complex.cos, div_eq_mul_inv]
    rw [mul_comm (Complex.I) (t x : ℂ), mul_comm (Complex.I) (-(t x : ℂ))]
    ring
  rw [latticeFourierRadians_eq_tsum, Complex.ofReal_tsum]
  change (∑' x, a x) = ∑' x, ((u x * Real.cos (t x) : ℝ) : ℂ)
  simp_rw [havg]
  rw [(ha.add hneg).tsum_mul_right, ha.tsum_add hneg, (Equiv.neg (d → ℤ)).tsum_eq a]
  ring

/-- Convolution powers remain absolutely summable, and their transforms are ordinary powers. -/
theorem latticeFourier_convolutionPow (hf : Summable fun x => ‖f x‖) (n : ℕ) :
    (Summable fun x => ‖latticeConvolutionPow f n x‖) ∧
      ∀ θ, latticeFourier (latticeConvolutionPow f n) θ = latticeFourier f θ ^ n := by
  classical
  induction n with
  | zero =>
      constructor
      · apply summable_of_hasFiniteSupport
        refine (Set.finite_singleton (0 : d → ℤ)).subset ?_
        intro x hx
        by_contra hn
        have hx0 : x ≠ 0 := fun hz => hn (Set.mem_singleton_iff.mpr hz)
        exact hx (by simp [latticeConvolutionPow, hx0])
      · intro θ
        rw [pow_zero, latticeFourier, tsum_eq_single 0]
        · simp [latticeConvolutionPow, mFourier_zero]
        · intro x hx
          simp [latticeConvolutionPow, hx]
  | succ n ih =>
      have h := latticeFourier_convolution ih.1 hf
      refine ⟨h.1, fun θ => ?_⟩
      change latticeFourier (fun x => ∑' y, latticeConvolutionPow f n y * f (x - y)) θ = _
      rw [h.2.1 θ, ih.2 θ, pow_succ]

end PercLib.Analysis
