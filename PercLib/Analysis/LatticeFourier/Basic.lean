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
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Analysis.Fourier.Monomial
public import TauCeti.Analysis.Fourier.Torus.Decay
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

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
    (fun x θ => by simp [smul_eq_mul])

theorem norm_latticeFourier_le (hf : Summable fun x => ‖f x‖) (θ : UnitAddTorus d) :
    ‖latticeFourier f θ‖ ≤ ∑' x, ‖f x‖ := by
  have hnorm (x : d → ℤ) : ‖f x • mFourier x θ‖ = ‖f x‖ := by simp [smul_eq_mul]
  simpa only [latticeFourier, hnorm] using
    (norm_tsum_le_tsum_norm (f := fun x => f x • mFourier x θ)
      (by simpa only [hnorm] using hf))

theorem mFourierCoeff_latticeFourier (hf : Summable fun x => ‖f x‖) (x : d → ℤ) :
    mFourierCoeff (latticeFourier f) x = f x :=
  TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hf x

theorem eq_of_latticeFourier_ae_eq (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖)
    (h : latticeFourier f =ᵐ[volume] latticeFourier g) : f = g := by
  funext x
  rw [← mFourierCoeff_latticeFourier hf x, ← mFourierCoeff_latticeFourier hg x]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  apply integral_congr_ae
  filter_upwards [h] with θ hθ
  rw [hθ]

/-- Parseval's pairing for absolutely summable lattice coefficients. -/
theorem hasSum_latticeFourier_pairing (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    HasSum (fun x => f x * conj (g x))
      (∫ θ, latticeFourier f θ * conj (latticeFourier g θ)) := by
  let H : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
  have hH : H = volume := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  let _ : IsFiniteMeasure H :=
    hH ▸ inferInstanceAs (IsFiniteMeasure (volume : Measure (UnitAddTorus d)))
  let F : C(UnitAddTorus d, ℂ) := ⟨latticeFourier f, continuous_latticeFourier hf⟩
  let G : C(UnitAddTorus d, ℂ) := ⟨latticeFourier g, continuous_latticeFourier hg⟩
  have hfCoeff (x : d → ℤ) : mFourierCoeff (F.toLp 2 H ℂ) x = f x :=
    by with_unfolding_all exact (mFourierCoeff_toLp F x).trans (mFourierCoeff_latticeFourier hf x)
  have hgCoeff (x : d → ℤ) : mFourierCoeff (G.toLp 2 H ℂ) x = g x :=
    by with_unfolding_all exact (mFourierCoeff_toLp G x).trans (mFourierCoeff_latticeFourier hg x)
  have hIntegral :
      (∫ θ, conj ((G.toLp 2 H ℂ) θ) * (F.toLp 2 H ℂ) θ ∂H) =
        ∫ θ, latticeFourier f θ * conj (latticeFourier g θ) ∂H := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toAEEqFun H, G.coeFn_toAEEqFun H] with θ hF hG
    change (F.toLp 2 H ℂ) θ = F θ at hF
    change (G.toLp 2 H ℂ) θ = G θ at hG
    rw [hF, hG, mul_comm]
    rfl
  have h : HasSum (fun x => conj (mFourierCoeff (G.toLp 2 H ℂ) x) *
      mFourierCoeff (F.toLp 2 H ℂ) x)
      (∫ θ, conj ((G.toLp 2 H ℂ) θ) * (F.toLp 2 H ℂ) θ ∂H) := by
    with_unfolding_all exact hasSum_prod_mFourierCoeff (G.toLp 2 H ℂ) (F.toLp 2 H ℂ)
  rw [hIntegral] at h
  simp only [hfCoeff, hgCoeff] at h
  rw [hH] at h
  simpa only [mul_comm (conj (g _))] using h

/-- Plancherel's identity for absolutely summable lattice coefficients. -/
theorem hasSum_sq_norm_latticeFourier (hf : Summable fun x => ‖f x‖) :
    HasSum (fun x => ‖f x‖ ^ 2) (∫ θ, ‖latticeFourier f θ‖ ^ 2) := by
  let H : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
  have hH : H = volume := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  let _ : IsFiniteMeasure H :=
    hH ▸ inferInstanceAs (IsFiniteMeasure (volume : Measure (UnitAddTorus d)))
  let F : C(UnitAddTorus d, ℂ) := ⟨latticeFourier f, continuous_latticeFourier hf⟩
  have hCoeff (x : d → ℤ) : mFourierCoeff (F.toLp 2 H ℂ) x = f x :=
    by with_unfolding_all exact (mFourierCoeff_toLp F x).trans (mFourierCoeff_latticeFourier hf x)
  have hIntegral : (∫ θ, ‖(F.toLp 2 H ℂ) θ‖ ^ 2 ∂H) =
      ∫ θ, ‖latticeFourier f θ‖ ^ 2 ∂H := by
    apply integral_congr_ae
    filter_upwards [F.coeFn_toAEEqFun H] with θ hF
    change (F.toLp 2 H ℂ) θ = F θ at hF
    rw [hF]
    rfl
  have h : HasSum (fun x => ‖mFourierCoeff (F.toLp 2 H ℂ) x‖ ^ 2)
      (∫ θ, ‖(F.toLp 2 H ℂ) θ‖ ^ 2 ∂H) := by
    with_unfolding_all exact hasSum_sq_mFourierCoeff (F.toLp 2 H ℂ)
  rw [hIntegral] at h
  simp only [hCoeff] at h
  rwa [hH] at h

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
  field_simp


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
    simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Pi.smul_apply,
      smul_eq_mul, ← div_eq_inv_mul, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [lt_div_iff₀ hR, div_le_iff₀ hR]
    have hleft : (-1 / 2 : ℝ) * R = -Real.pi := by dsimp [R]; ring
    have hright : (-1 / 2 + 1 : ℝ) * R = Real.pi := by dsimp [R]; ring
    rw [hleft, hright]
  calc
    (∫ θ, F θ) = ∫ x in S, G (R • x) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      have h : (∫ θ, F θ ∂Measure.pi (fun _ => AddCircle.haarAddCircle)) =
          ∫ x in S, F (fun i => x i) := by
        with_unfolding_all exact UnitAddTorus.integral_preimage F (fun _ => -1 / 2)
      simpa only [hG] using h
    _ = (R ^ Fintype.card d)⁻¹ • ∫ k in R • S, G k := by
      simpa only [Module.finrank_pi] using
        Measure.setIntegral_comp_smul_of_pos volume G S hR
    _ = _ := by
      rw [hS]
      congr 1
      apply setIntegral_congr_set
      rw [volume_pi]
      exact Measure.pi_Ioc_ae_eq_pi_Icc

theorem latticeFourierRadians_inversion (hf : Summable fun x => ‖f x‖) (x : d → ℤ) :
    f x = ((2 * Real.pi) ^ Fintype.card d)⁻¹ •
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        latticeFourierRadians f k * Complex.exp (-Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  rw [← mFourierCoeff_latticeFourier hf x]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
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
      left_inv := fun p => Prod.ext (sub_add_cancel p.1 p.2 |> (add_comm p.2 (p.1 - p.2)).trans) rfl
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_left p.1 p.2) }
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
      _ = ∑' p : (d → ℤ) × (d → ℤ), ‖f p.1 * g p.2‖ := e.tsum_eq (fun p => ‖f p.1 * g p.2‖)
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
      rw [← tsum_mul_right]
      congr 1
      funext y
      dsimp [a, b]
      rw [show mFourier x θ = mFourier y θ * mFourier (x - y) θ by
        rw [← mFourier_add, (add_comm y (x - y)).trans (sub_add_cancel x y)]]
      ring
    _ = ∑' p : (d → ℤ) × (d → ℤ), a p.2 * b (p.1 - p.2) := hprod.tsum_prod.symm
    _ = ∑' p : (d → ℤ) × (d → ℤ), a p.1 * b p.2 := e.tsum_eq (fun p => a p.1 * b p.2)

/-- Equality almost everywhere on the radian box determines the lattice coefficients. -/
theorem eq_of_latticeFourierRadians_ae_eq (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖)
    (h : latticeFourierRadians f =ᵐ[volume.restrict
      (Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi))] latticeFourierRadians g) :
    f = g := by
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
    simp only [a, ht, heven x, Complex.ofReal_neg, Complex.cos, div_eq_mul_inv]
    rw [mul_comm (Complex.I) (t x : ℂ), mul_comm (Complex.I) (-(t x : ℂ))]
    ring
  rw [latticeFourierRadians_eq_tsum]
  push_cast
  have hcast (x : d → ℤ) : (∑ i, (k i : ℂ) * (x i : ℂ)) = (t x : ℂ) := by
    simp [t]
  simp_rw [hcast, ← Complex.ofReal_cos, ← Complex.ofReal_mul, havg]
  change (∑' x, a x) = ∑' x, (a x + a (-x)) * (2 : ℂ)⁻¹
  have hreindex : (∑' x, a (-x)) = ∑' x, a x := (Equiv.neg (d → ℤ)).tsum_eq a
  rw [(ha.add hneg).tsum_mul_right, ha.tsum_add hneg, hreindex]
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

theorem latticeFourierRadians_convolutionPow (hf : Summable fun x => ‖f x‖)
    (n : ℕ) (k : d → ℝ) :
    latticeFourierRadians (latticeConvolutionPow f n) k = latticeFourierRadians f k ^ n :=
  (latticeFourier_convolutionPow hf n).2 _

/-- A jointly absolutely summable series of coefficient functions commutes with the transform. -/
theorem latticeFourier_tsum {ι : Type*} {F : ι → (d → ℤ) → ℂ}
    (hF : Summable fun p : ι × (d → ℤ) => ‖F p.1 p.2‖) :
    (Summable fun x => ‖∑' n, F n x‖) ∧
      ∀ θ, latticeFourier (fun x => ∑' n, F n x) θ =
        ∑' n, latticeFourier (F n) θ := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => norm_tsum_le_tsum_norm (hF.prod_symm.prod_factor x)) hF.prod_symm.prod, ?_⟩
  intro θ
  have hnorm : Summable fun p : ι × (d → ℤ) => ‖F p.1 p.2 * mFourier p.2 θ‖ := by
    simpa only [norm_mul, norm_mFourier_apply, mul_one] using hF
  simp only [latticeFourier, smul_eq_mul]
  simp_rw [← tsum_mul_right]
  exact hnorm.of_norm.tsum_comm

/-- At zero frequency the transform is the sum of the coefficients. -/
theorem latticeFourier_zero : latticeFourier f 0 = ∑' x, f x := by
  simp [latticeFourier, mFourier]

/-- A geometric sum of convolution powers of a probability law is absolutely summable.
Its mass and Fourier transform are the geometric sums at zero and at the given frequency. -/
theorem latticeFourier_resolvent {D : (d → ℤ) → ℝ} (hD : Summable D)
    (hD₀ : ∀ x, 0 ≤ D x) (hD₁ : ∑' x, D x = 1) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    let f : (d → ℤ) → ℂ := fun x => D x
    let G : (d → ℤ) → ℂ := fun x => ∑' n, (μ : ℂ) ^ n * latticeConvolutionPow f n x
    (Summable fun x => ‖G x‖) ∧
      (∑' x, G x) = ((1 - μ)⁻¹ : ℝ) ∧
      ∀ θ, latticeFourier G θ = (1 - (μ : ℂ) * latticeFourier f θ)⁻¹ := by
  classical
  dsimp only
  let f : (d → ℤ) → ℂ := fun x => D x
  have hnorm (x : d → ℤ) : ‖f x‖ = D x := by
    simp [f, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD₀ x)]
  have hf : Summable fun x => ‖f x‖ := by simpa only [hnorm] using hD
  have hf₁ : ∑' x, ‖f x‖ = 1 := by simpa only [hnorm] using hD₁
  have hp (n : ℕ) : ∑' x, ‖latticeConvolutionPow f n x‖ ≤ 1 := by
    induction n with
    | zero =>
        rw [tsum_eq_single 0]
        · simp [latticeConvolutionPow]
        · intro x hx
          simp [latticeConvolutionPow, hx]
    | succ n ih =>
        have h := (latticeFourier_convolution (latticeFourier_convolutionPow hf n).1 hf).2.2
        simpa only [latticeConvolutionPow, hf₁, mul_one] using
          h.trans (by simpa only [hf₁, mul_one] using ih)
  let F : ℕ → (d → ℤ) → ℂ := fun n x => (μ : ℂ) ^ n * latticeConvolutionPow f n x
  have hF (n : ℕ) : Summable fun x => ‖F n x‖ := by
    simpa only [F, norm_mul] using
      (latticeFourier_convolutionPow hf n).1.mul_left ‖(μ : ℂ) ^ n‖
  have hμnorm (n : ℕ) : ‖(μ : ℂ) ^ n‖ = μ ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ₀]
  have hFsum : Summable fun p : ℕ × (d → ℤ) => ‖F p.1 p.2‖ := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨hF, Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one hμ₀ hμ₁)⟩
    intro n
    simp only [F, norm_mul, hμnorm, tsum_mul_left]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp n) (pow_nonneg hμ₀ n)
  have htransform := latticeFourier_tsum hFsum
  have hFreq (θ : UnitAddTorus d) :
      latticeFourier (fun x => ∑' n, F n x) θ =
        (1 - (μ : ℂ) * latticeFourier f θ)⁻¹ := by
    rw [htransform.2 θ]
    have heq (n : ℕ) : latticeFourier (F n) θ =
        ((μ : ℂ) * latticeFourier f θ) ^ n := by
      simp only [F, latticeFourier, smul_eq_mul, mul_assoc, tsum_mul_left, mul_pow]
      congr 1
      exact (latticeFourier_convolutionPow hf n).2 θ
    simp_rw [heq]
    apply tsum_geometric_of_norm_lt_one
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ₀]
    calc μ * ‖latticeFourier f θ‖ ≤ μ * 1 :=
      mul_le_mul_of_nonneg_left (hf₁ ▸ norm_latticeFourier_le hf θ) hμ₀
    _ < 1 := by rwa [mul_one]
  refine ⟨htransform.1, ?_, hFreq⟩
  have hzero : latticeFourier f 0 = 1 := by
    rw [latticeFourier_zero]
    change (∑' x, (D x : ℂ)) = 1
    rw [← Complex.ofReal_tsum, hD₁, Complex.ofReal_one]
  have hmass := hFreq 0
  rw [latticeFourier_zero (f := fun x => ∑' n, F n x), hzero, mul_one] at hmass
  exact hmass.trans (by push_cast; rfl)

/-- The lattice resolvent is the inverse Fourier coefficient of the geometric multiplier. -/
theorem latticeFourierRadians_resolvent_inversion {D : (d → ℤ) → ℝ} (hD : Summable D)
    (hD₀ : ∀ x, 0 ≤ D x) (hD₁ : ∑' x, D x = 1) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (x : d → ℤ) :
    let f : (d → ℤ) → ℂ := fun x => D x
    (∑' n, (μ : ℂ) ^ n * latticeConvolutionPow f n x) =
      ((2 * Real.pi) ^ Fintype.card d)⁻¹ •
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        Complex.exp (-Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) /
          (1 - (μ : ℂ) * latticeFourierRadians f k) := by
  dsimp only
  obtain ⟨hG, -, htransform⟩ := latticeFourier_resolvent hD hD₀ hD₁ hμ₀ hμ₁
  rw [latticeFourierRadians_inversion hG x]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  simp only [latticeFourierRadians, htransform, div_eq_mul_inv, mul_comm]

end PercLib.Analysis
