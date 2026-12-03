/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-11-27, against pinned mathlib. No upstream proof is copied.
Mathematical reference: the convex comparison of negatively dependent sums with their
independent copies (C. M. Newman, *Asymptotic independence and limit theorems for positively
and negatively dependent random variables*, IMS Lecture Notes 5 (1984)), combined with the
Lindeberg central limit theorem; see P. Billingsley, *Probability and Measure*, 3rd ed.,
Theorems 25.10, 25.12 and 27.2 for the weak-convergence facts used.
-/
module

public import PercLib.Probability.Lindeberg
public import PercLib.Probability.ConvexOrder
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A central limit theorem for ordered negatively dependent sums

For each `n` let `Z n 0, …, Z n (k n - 1)` be square-integrable real random variables such that
each `Z n i` is negatively quadrant dependent with the preceding partial sum. Write `D n` for
the centred row sum and `V n > 0` for the sum of the variances. Under the Lindeberg condition
relative to `V n`, the normalised sums `D n / √(V n)` are tight, their squares are uniformly
integrable, and every subsequential weak limit is dominated in the convex order by a standard
Gaussian. If moreover `Var (D n) / V n → 1`, then `D n / √(V n)` and `D n / √(Var (D n))`
converge in distribution to a standard Gaussian, with convergence of the absolute moments of
every order `0 < r ≤ 2`.

The proof compares each row with independent copies of its summands, realised as the coordinates
of an infinite product measure. The independent sums satisfy the Lindeberg central limit
theorem, the convex comparison for negatively dependent sums transfers integrability and the
convex order, and the weak-limit results for the convex order identify the limits.

## Main results

* `ProbabilityTheory.unifIntegrableAlong_of_tendsto_integral`: weak convergence together with
  convergence of `∫ g` for a nonnegative continuous `g` gives uniform integrability of `g`.
* `ProbabilityTheory.isTightMeasureSet_range_of_integral_sq_le`: bounded second moments give
  tightness.
* `ProbabilityTheory.tendsto_map_const_mul_of_tendsto`: rescaling by factors tending to `1`
  preserves weak convergence under a first-moment bound.
* `ProbabilityTheory.isTightMeasureSet_negDep_sum`,
  `ProbabilityTheory.unifIntegrableAlong_sq_negDep_sum`,
  `ProbabilityTheory.convexOrder_gaussian_of_tendsto_negDep_sum`,
  `ProbabilityTheory.tendstoInDistribution_negDep_sum`: the four conclusions of the theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Complex PercLib.Probability
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Generic weak-convergence facts on the real line -/

section Generic

/-- The hinge integrals `∫ (|g| - K)₊` of an integrable function tend to zero as `K → ∞`. -/
theorem tendsto_integral_max_abs_sub_atTop {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hg : Integrable g ν) :
    Tendsto (fun K : ℝ => ∫ x, max (|g x| - K) 0 ∂ν) atTop (𝓝 0) := by
  have key : Tendsto (fun K : ℝ => ∫ x, max (|g x| - K) 0 ∂ν) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · exact Eventually.of_forall fun K => by
        have := hg.aestronglyMeasurable
        fun_prop
    · filter_upwards [eventually_ge_atTop 0] with K hK
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (abs_nonneg _)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((eventually_ge_atTop |g x|).mono fun K hK => by
          simp [max_eq_right (by linarith : |g x| - K ≤ 0)])
  simpa using key

/-- If `μs → μ` weakly and `∫ g dμs n → ∫ g dμ` for a nonnegative continuous `g` integrable
for every measure involved, then `g` is uniformly integrable along `μs`. -/
theorem unifIntegrableAlong_of_tendsto_integral {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hint : ∀ n, Integrable g (μs n : Measure ℝ))
    (hgμ : Integrable g (μ : Measure ℝ))
    (hlim : Tendsto (fun n => ∫ x, g x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure ℝ)))) :
    UnifIntegrableAlong g fun n => (μs n : Measure ℝ) := by
  refine unifIntegrableAlong_of_integral_max_sub_le hg.measurable hint fun ε hε => ?_
  have hsplit : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Integrable g ν → ∀ K,
      ∫ x, max (|g x| - K) 0 ∂ν = ∫ x, g x ∂ν - ∫ x, min (g x) K ∂ν := by
    intro ν _ hν K
    have hmin : Integrable (fun x => min (g x) K) ν :=
      Integrable.mono' (hν.abs.add (integrable_const |K|))
        (hg.min continuous_const).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_min_le_max_abs_abs).trans (max_le (by simp [abs_nonneg])
            (by simp [abs_nonneg])))
    rw [← integral_sub hν hmin]
    congr 1
    ext x
    rw [abs_of_nonneg (hg0 x)]
    rcases le_total (g x) K with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]; ring
    · rw [max_eq_left (by linarith), min_eq_right h]
  obtain ⟨K0, hK0, hK0ε⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_integral_max_abs_sub_atTop hgμ).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hUI1 : UnifIntegrableAlong (fun _ : ℝ => (1 : ℝ)) fun n => (μs n : Measure ℝ) :=
    ⟨fun n => integrable_const 1, fun ε' hε' => ⟨1, fun n => by simp [hε'.le]⟩⟩
  have hmin := tendsto_integral_of_unifIntegrableAlong hμ continuous_const
    (hg.min continuous_const) (A := K0) (B := 0)
    (fun x => by
      rw [abs_of_nonneg (le_min (hg0 x) hK0)]
      simp) hUI1
  have hlimh := hlim.sub hmin
  rw [← hsplit _ hgμ K0] at hlimh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlimh.eventually (gt_mem_nhds (by linarith :
    ∫ x, max (|g x| - K0) 0 ∂(μ : Measure ℝ) < ε)))
  have hfin : ∀ᶠ K in atTop, K0 ≤ K ∧ ∀ n ∈ Finset.range N,
      ∫ x, max (|g x| - K) 0 ∂(μs n : Measure ℝ) ≤ ε :=
    (eventually_ge_atTop K0).and ((Filter.eventually_all_finset _).2 fun n _ =>
      (tendsto_integral_max_abs_sub_atTop (hint n)).eventually (ge_mem_nhds hε))
  obtain ⟨K, hKK0, hK⟩ := hfin.exists
  refine ⟨K, fun n => ?_⟩
  by_cases hn : n < N
  · exact hK n (Finset.mem_range.2 hn)
  · refine le_trans (integral_mono (f := fun x => max (|g x| - K) 0)
      (g := fun x => max (|g x| - K0) 0) ((hint n).abs.sub (integrable_const K)).pos_part
      ((hint n).abs.sub (integrable_const K0)).pos_part fun x => ?_) ?_
    · exact max_le_max (by linarith) le_rfl
    · rw [hsplit _ (hint n) K0]
      exact (hN n (not_lt.1 hn)).le

/-- Uniform integrability of `x ↦ x ^ 2` along probability measures gives uniform integrability
of `x ↦ x`. -/
theorem unifIntegrableAlong_id_of_sq {ι : Type*} {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (h : UnifIntegrableAlong (fun x : ℝ => x ^ 2) ν) :
    UnifIntegrableAlong (fun x : ℝ => x) ν := by
  refine ⟨fun i => ?_, fun ε hε => ?_⟩
  · refine Integrable.mono' ((integrable_const 1).add (h.1 i))
      continuous_id.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  obtain ⟨K, hK⟩ := h.2 ε hε
  refine ⟨max K 1, fun i => le_trans ?_ (hK i)⟩
  have hs1 : MeasurableSet {x : ℝ | max K 1 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hs2 : MeasurableSet {x : ℝ | K < |x ^ 2|} :=
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_pow 2)).measurable
  rw [← integral_indicator hs1, ← integral_indicator hs2]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((h.1 i).abs.indicator hs2)
    (ae_of_all _ fun x => ?_)
  · exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
  · by_cases hx : max K 1 < |x|
    · have h1 : 1 < |x| := lt_of_le_of_lt (le_max_right _ _) hx
      have hK1 : K < |x| := lt_of_le_of_lt (le_max_left _ _) hx
      have hx2 : |x ^ 2| = |x| ^ 2 := by rw [abs_pow]
      have hlt : |x| < |x ^ 2| := by rw [hx2]; nlinarith
      rw [Set.indicator_of_mem (show x ∈ {x : ℝ | max K 1 < |x|} from hx),
        Set.indicator_of_mem (show x ∈ {x : ℝ | K < |x ^ 2|} from by
          change K < |x ^ 2|; linarith)]
      exact hlt.le
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | max K 1 < |x|} from hx)]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) x

/-- A family of probability measures on `ℝ` with uniformly bounded second moments is tight. -/
theorem isTightMeasureSet_range_of_integral_sq_le {ι : Type*} {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {C : ℝ}
    (hint : ∀ i, Integrable (fun x : ℝ => x ^ 2) (ν i)) (hC : ∀ i, ∫ x, x ^ 2 ∂ν i ≤ C) :
    IsTightMeasureSet (Set.range ν) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hb : ∀ r : ℝ, 0 < r → ∀ i, ν i {x | r < ‖x‖} ≤ ENNReal.ofReal (C / r ^ 2) := by
    intro r hr i
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν i) fun x => sq_nonneg x)
      (hint i) (r ^ 2)
    have hsub : {x : ℝ | r < ‖x‖} ⊆ {x : ℝ | r ^ 2 ≤ x ^ 2} := fun x hx => by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
      nlinarith [sq_abs x, abs_nonneg x]
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    linarith [hC i]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ => 0) (h := fun r : ℝ => ENNReal.ofReal (C / r ^ 2)) ?_
    (Eventually.of_forall fun _ => bot_le) ?_
  · rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop two_ne_zero))
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine iSup₂_le fun ρ hρ => ?_
    obtain ⟨i, rfl⟩ := hρ
    exact hb r hr i

/-- `|e^{ia} - e^{ib}| ≤ |a - b|`. -/
theorem norm_exp_ofReal_mul_I_sub_exp_le (a b : ℝ) :
    ‖cexp (a * I) - cexp (b * I)‖ ≤ |a - b| := by
  have h : cexp (a * I) - cexp (b * I) = cexp (b * I) * (cexp (((a - b : ℝ)) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_ofReal_mul_I_sub_one_le _

/-- Rescaling by factors tending to `1` preserves weak convergence of probability measures on
`ℝ` with uniformly bounded first absolute moments. -/
theorem tendsto_map_const_mul_of_tendsto {ρs : ℕ → ProbabilityMeasure ℝ}
    {ρ : ProbabilityMeasure ℝ} (hρ : Tendsto ρs atTop (𝓝 ρ)) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) {M : ℝ}
    (hint : ∀ n, Integrable (fun x : ℝ => x) (ρs n : Measure ℝ))
    (hM : ∀ n, ∫ x, |x| ∂(ρs n : Measure ℝ) ≤ M) :
    Tendsto (fun n => (ρs n).map (fun x => c n * x)) atTop (𝓝 ρ) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun] at hρ ⊢
  intro t
  have hbd : ∀ n, ‖charFun (((ρs n).map (fun x => c n * x) :
      ProbabilityMeasure ℝ) : Measure ℝ) t - charFun (ρs n : Measure ℝ) t‖ ≤
      |c n - 1| * |t| * M := by
    intro n
    have hI : ∀ s : ℝ, Integrable (fun x : ℝ => cexp (s * x * I)) (ρs n : Measure ℝ) :=
      fun s => Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [show (s : ℂ) * x * I = ((s * x : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I])
    have hI' : Integrable (fun x : ℝ => cexp (t * ↑(c n * x) * I)) (ρs n : Measure ℝ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [show (t : ℂ) * ↑(c n * x) * I = ((t * (c n * x) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I])
    rw [ProbabilityMeasure.toMeasure_map, charFun_apply_real, charFun_apply_real,
      integral_map (measurable_const_mul (c n)).aemeasurable (by fun_prop),
      ← integral_sub hI' (hI _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖cexp (t * ↑(c n * x) * I) - cexp (t * x * I)‖ ∂(ρs n : Measure ℝ)
        ≤ ∫ x, |c n - 1| * |t| * |x| ∂(ρs n : Measure ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hint n).abs.const_mul _) (ae_of_all _ fun x => ?_)
          have := norm_exp_ofReal_mul_I_sub_exp_le (t * (c n * x)) (t * x)
          simp only
          rw [show (t : ℂ) * ↑(c n * x) * I = ((t * (c n * x) : ℝ) : ℂ) * I by push_cast; ring,
            show (t : ℂ) * ↑x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring]
          refine this.trans (le_of_eq ?_)
          rw [show t * (c n * x) - t * x = (c n - 1) * t * x by ring, abs_mul, abs_mul]
      _ = |c n - 1| * |t| * ∫ x, |x| ∂(ρs n : Measure ℝ) := integral_const_mul _ _
      _ ≤ |c n - 1| * |t| * M := mul_le_mul_of_nonneg_left (hM n) (by positivity)
  have hzero : Tendsto (fun n => |c n - 1| * |t| * M) atTop (𝓝 0) := by
    have : Tendsto (fun n => |c n - 1|) atTop (𝓝 0) := by
      simpa using (hc.sub_const 1).abs
    simpa using (this.mul_const |t|).mul_const M
  have hdiff : Tendsto (fun n => charFun (((ρs n).map (fun x => c n * x) :
      ProbabilityMeasure ℝ) : Measure ℝ) t - charFun (ρs n : Measure ℝ) t) atTop (𝓝 0) :=
    squeeze_zero_norm hbd hzero
  simpa using hdiff.add (hρ t)

theorem integrable_sq_gaussianReal :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id' (by simp)]
    at h
  exact_mod_cast h

end Generic

/-! ### Comparison of a normalised negatively dependent array with independent copies -/

section Comparison

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {k : ℕ → ℕ} {W : ∀ n, ℕ → Ω n → ℝ}

/-- A normalised array of centred square-integrable variables, each negatively quadrant
dependent with its preceding partial sum and satisfying the Lindeberg condition, is dominated
in the convex order, row by row, by laws with second moment `1` which converge weakly to a
standard Gaussian (the laws of the sums of independent copies). -/
theorem exists_convexOrder_tendsto_gaussian_of_lindeberg
    (hmeas : ∀ n, ∀ i < k n, Measurable (W n i)) (h2 : ∀ n, ∀ i < k n, MemLp (W n i) 2 (μ n))
    (h0 : ∀ n, ∀ i < k n, ∫ ω, W n i ω ∂μ n = 0)
    (h1 : ∀ n, ∑ i ∈ range (k n), ∫ ω, W n i ω ^ 2 ∂μ n = 1)
    (htail : ∀ n, ∀ i, 1 ≤ i → i < k n → ∀ u v,
      (μ n).real ({ω | u ≤ ∑ j ∈ range i, W n j ω} ∩ {ω | v ≤ W n i ω}) ≤
        (μ n).real {ω | u ≤ ∑ j ∈ range i, W n j ω} * (μ n).real {ω | v ≤ W n i ω})
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ i ∈ range (k n),
      ∫ ω in {ω | ε < |W n i ω|}, W n i ω ^ 2 ∂μ n) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ProbabilityMeasure ℝ,
      Tendsto ρ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ∧
      (∀ n, Integrable (fun x : ℝ => x ^ 2) (ρ n : Measure ℝ)) ∧
      (∀ n, ∫ x, x ^ 2 ∂(ρ n : Measure ℝ) = 1) ∧
      ∀ n, ConvexOrder ((μ n).map fun ω => ∑ i ∈ range (k n), W n i ω) (ρ n) := by
  classical
  set W' : ∀ n, ℕ → Ω n → ℝ := fun n i ω => if i < k n then W n i ω else 0 with hW'
  have hW'm : ∀ n i, Measurable (W' n i) := fun n i => by
    by_cases hi : i < k n
    · simpa [hW', hi] using hmeas n i hi
    · simp [hW', hi]
  have hW'eq : ∀ n i, i < k n → W' n i = W n i := fun n i hi => by
    funext ω; simp [hW', hi]
  set ν : ℕ × ℕ → Measure ℝ := fun p => (μ p.1).map (W' p.1 p.2) with hν
  set P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi ν with hP
  have hev : ∀ p, P.map (fun x => x p) = ν p := fun p => Measure.infinitePi_map_eval ν p
  have hind : iIndepFun (fun p (x : ℕ × ℕ → ℝ) => x p) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (by fun_prop)]
    simp only [hev]
    exact Measure.map_id
  have hevm : ∀ p : ℕ × ℕ, Measurable fun x : ℕ × ℕ → ℝ => x p := fun p => measurable_pi_apply p
  -- transfer of integrals of the coordinates
  have hmapW : ∀ n i, i < k n → P.map (fun x => x (n, i)) = (μ n).map (W n i) := fun n i hi => by
    rw [hev, hν]; simp only; rw [hW'eq n i hi]
  have hint_eq : ∀ n i, i < k n → ∀ F : ℝ → ℝ, Continuous F →
      ∫ x, F (x (n, i)) ∂P = ∫ ω, F (W n i ω) ∂μ n := fun n i hi F hF => by
    rw [← integral_map (hevm _).aemeasurable hF.aestronglyMeasurable, hmapW n i hi,
      integral_map (hmeas n i hi).aemeasurable hF.aestronglyMeasurable]
  have hmemLp : ∀ n i, i < k n → MemLp (fun x : ℕ × ℕ → ℝ => x (n, i)) 2 P := fun n i hi => by
    have : MemLp (fun y : ℝ => y) 2 (P.map fun x => x (n, i)) := by
      rw [hmapW n i hi]
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas n i hi).aemeasurable).2
        (h2 n i hi)
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hevm _).aemeasurable).1 this
  have hset : ∀ n i, i < k n → ∀ ε : ℝ,
      ∫ x in {x : ℕ × ℕ → ℝ | ε < |x (n, i)|}, x (n, i) ^ 2 ∂P =
        ∫ ω in {ω | ε < |W n i ω|}, W n i ω ^ 2 ∂μ n := fun n i hi ε => by
    have hS : MeasurableSet {y : ℝ | ε < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have e1 := setIntegral_map (μ := P) (f := fun y : ℝ => y ^ 2) hS
      (by fun_prop) (hevm (n, i)).aemeasurable
    have e2 := setIntegral_map (μ := μ n) (f := fun y : ℝ => y ^ 2) hS
      (by fun_prop) (hmeas n i hi).aemeasurable
    rw [hmapW n i hi] at e1
    exact e1.symm.trans e2
  -- the independent sums
  set Y : ℕ → (ℕ × ℕ → ℝ) → ℝ := fun n x => ∑ i ∈ range (k n), x (n, i) with hY
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    simp only [hY]; exact Finset.measurable_sum _ fun i _ => hevm _
  have hindrow : ∀ n, iIndepFun ((range (k n)).restrict fun i (x : ℕ × ℕ → ℝ) => x (n, i)) P :=
    fun n => hind.precomp (g := fun i : range (k n) => (n, (i : ℕ)))
      (fun a b hab => Subtype.ext (by simpa using hab))
  have hTD := tendstoInDistribution_sum_of_lindeberg (P := P) (P' := gaussianReal 0 1)
    (Y := id) ⟨aemeasurable_id, Measure.map_id⟩ (s := fun n => range (k n))
    (X := fun n i x => x (n, i)) hindrow (fun n i _ => hevm _)
    (fun n i hi => hmemLp n i (Finset.mem_range.1 hi))
    (fun n i hi => by
      rw [show ∫ x, x (n, i) ∂P = ∫ ω, W n i ω ∂μ n from
        hint_eq n i (Finset.mem_range.1 hi) id continuous_id]; exact h0 n i (Finset.mem_range.1 hi))
    (fun n => by
      rw [← h1 n]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hint_eq n i (Finset.mem_range.1 hi) (fun y => y ^ 2) (continuous_pow 2))
    (fun ε hε => by
      refine (hL ε hε).congr fun n => Finset.sum_congr rfl fun i hi => ?_
      exact (hset n i (Finset.mem_range.1 hi) ε).symm)
  refine ⟨fun n => ⟨P.map (Y n), inferInstance⟩, ?_, ?_, ?_, ?_⟩
  · have := hTD.tendsto
    simpa [Measure.map_id] using this
  · intro n
    change Integrable (fun x : ℝ => x ^ 2) (P.map (Y n))
    rw [integrable_map_measure (by fun_prop) (hYm n).aemeasurable]
    have : MemLp (Y n) 2 P := memLp_finsetSum _ fun i hi => hmemLp n i (Finset.mem_range.1 hi)
    exact this.integrable_sq
  · intro n
    change ∫ x, x ^ 2 ∂(P.map (Y n)) = 1
    rw [integral_map (hYm n).aemeasurable (by fun_prop)]
    have hmean : ∀ i ∈ range (k n), ∫ x, x (n, i) ∂P = 0 := fun i hi => by
      rw [show ∫ x, x (n, i) ∂P = ∫ ω, W n i ω ∂μ n from
        hint_eq n i (Finset.mem_range.1 hi) id continuous_id]; exact h0 n i (Finset.mem_range.1 hi)
    have hYmean : ∫ x, Y n x ∂P = 0 := by
      simp only [hY]
      rw [integral_finsetSum _ fun i hi =>
        (hmemLp n i (Finset.mem_range.1 hi)).integrable one_le_two]
      exact Finset.sum_eq_zero hmean
    have hvar := IndepFun.variance_sum (μ := P) (s := range (k n))
      (X := fun i (x : ℕ × ℕ → ℝ) => x (n, i))
      (fun i hi => hmemLp n i (Finset.mem_range.1 hi))
      (fun i _ j _ hij => hind.indepFun (by simpa using hij))
    rw [variance_of_integral_eq_zero (by fun_prop) (by simpa [Finset.sum_apply] using hYmean)]
      at hvar
    rw [← h1 n]
    simp only [Finset.sum_apply] at hvar
    rw [show (fun x => Y n x ^ 2) = fun x => (∑ i ∈ range (k n), x (n, i)) ^ 2 from rfl, hvar]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [variance_of_integral_eq_zero (hevm _).aemeasurable (hmean i hi)]
    exact hint_eq n i (Finset.mem_range.1 hi) (fun y => y ^ 2) (continuous_pow 2)
  · intro n
    have hXm : Measurable fun ω => ∑ i ∈ range (k n), W n i ω :=
      Finset.measurable_sum _ fun i hi => hmeas n i (Finset.mem_range.1 hi)
    have hcmp := fun (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) =>
      convex_comparison_sum_of_tail_le (μ := μ n) (μ' := P) (Z := W n)
        (Z' := fun i x => x (n, i)) (n := k n) (fun i hi => hmeas n i hi)
        (fun i hi => (h2 n i hi).integrable one_le_two) (fun i _ => hevm _) (htail n)
        (hind.precomp (g := fun i : Fin (k n) => (n, (i : ℕ)))
          (fun a b hab => Fin.ext (by simpa using hab)))
        (fun i hi => hmapW n i hi) hφ
    have hXint : Integrable (fun ω => ∑ i ∈ range (k n), W n i ω) (μ n) :=
      integrable_finsetSum _ fun i hi => (h2 n i (Finset.mem_range.1 hi)).integrable one_le_two
    have hYint : Integrable (Y n) P :=
      integrable_finsetSum _ fun i hi => (hmemLp n i (Finset.mem_range.1 hi)).integrable one_le_two
    refine ⟨(integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).2 hXint,
      (integrable_map_measure aestronglyMeasurable_id (hYm n).aemeasurable).2 hYint,
      fun φ hφ hφi => ?_⟩
    have hφc : Continuous φ :=
      continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
    change Integrable φ (P.map (Y n)) at hφi
    rw [integrable_map_measure hφc.aestronglyMeasurable (hYm n).aemeasurable] at hφi
    obtain ⟨-, -, h⟩ := hcmp φ hφ
    obtain ⟨hi, hle⟩ := h hφi
    refine ⟨(integrable_map_measure hφc.aestronglyMeasurable hXm.aemeasurable).2 hi, ?_⟩
    change ∫ x, φ x ∂((μ n).map _) ≤ ∫ x, φ x ∂(P.map (Y n))
    rw [integral_map hXm.aemeasurable hφc.aestronglyMeasurable,
      integral_map (hYm n).aemeasurable hφc.aestronglyMeasurable]
    exact hle

end Comparison

section GaussianLimit

/-- Generic form of the Gaussian limit: if `D n / √(V n)` (with `D n` centred) is dominated in the
convex order by laws of second moment `1` converging weakly to a standard Gaussian, and
`Var (D n) / V n → 1`, then `D n / √(V n)` and `D n / √(Var (D n))` converge in distribution to
a standard Gaussian, `Var (D n)` is eventually positive, and absolute moments of order
`0 < r ≤ 2` converge. -/
theorem tendstoInDistribution_of_convexOrder_of_tendsto_variance
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ∀ n, Ω n → ℝ} {V : ℕ → ℝ}
    (hDm : ∀ n, Measurable (D n)) (hDmean : ∀ n, ∫ ω, D n ω ∂μ n = 0) (hV : ∀ n, 0 < V n)
    {ρ : ℕ → ProbabilityMeasure ℝ} (hρ : Tendsto ρ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩))
    (hint : ∀ n, Integrable (fun x : ℝ => x ^ 2) (ρ n : Measure ℝ))
    (hone : ∀ n, ∫ x, x ^ 2 ∂(ρ n : Measure ℝ) = 1)
    (hcx : ∀ n, ConvexOrder ((μ n).map fun ω => D n ω / √(V n)) (ρ n))
    (hvar : Tendsto (fun n => variance (D n) (μ n) / V n) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => D n ω / √(V n)) atTop id μ (gaussianReal 0 1) ∧
      (∀ᶠ n in atTop, 0 < variance (D n) (μ n)) ∧
      TendstoInDistribution (fun n ω => D n ω / √(variance (D n) (μ n))) atTop id μ
        (gaussianReal 0 1) ∧
      ∀ r : ℝ, 0 < r → r ≤ 2 →
        Tendsto (fun n => ∫ ω, |D n ω / √(V n)| ^ r ∂μ n) atTop
          (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) ∧
        Tendsto (fun n => ∫ ω, |D n ω / √(variance (D n) (μ n))| ^ r ∂μ n) atTop
          (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) := by
  classical
  have hsV : ∀ n, 0 < √(V n) := fun n => Real.sqrt_pos.2 (hV n)
  have hXm : ∀ n, Measurable fun ω => D n ω / √(V n) := fun n => (hDm n).div_const _
  have hT : IsTightMeasureSet (Set.range fun n => (μ n).map fun ω => D n ω / √(V n)) := by
    refine isTightMeasureSet_range_of_integral_sq_le (C := 1) (fun n => ?_) fun n => ?_
    · exact (hcx n).integrable_of_integrable (even_two.convexOn_pow) (hint n)
    · rw [← hone n]
      exact (hcx n).integral_le (even_two.convexOn_pow) (hint n)
  have hUIX : UnifIntegrableAlong (fun x : ℝ => x ^ 2) fun n =>
      (μ n).map fun ω => D n ω / √(V n) := by
    refine ConvexOrder.unifIntegrableAlong hcx (by fun_prop) convexOn_abs_sq ?_
    exact unifIntegrableAlong_of_tendsto_integral hρ (continuous_pow 2) (fun x => sq_nonneg x)
      hint integrable_sq_gaussianReal (by simp [hone, integral_sq_gaussianReal])
  have hsecond : ∀ n, ∫ x, x ^ 2 ∂((μ n).map fun ω => D n ω / √(V n)) =
      variance (D n) (μ n) / V n := fun n => by
    rw [integral_map (hXm n).aemeasurable (by fun_prop),
      variance_of_integral_eq_zero (hDm n).aemeasurable (hDmean n)]
    simp only [div_pow, Real.sq_sqrt (hV n).le]
    rw [integral_div]
  set ρX : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(μ n).map fun ω => D n ω / √(V n),
    inferInstance⟩ with hρX
  have hUI2ρ : UnifIntegrableAlong (fun x : ℝ => x ^ 2) fun n => (ρ n : Measure ℝ) :=
    unifIntegrableAlong_of_tendsto_integral hρ (continuous_pow 2) (fun x => sq_nonneg x)
      hint integrable_sq_gaussianReal (by simp [hone, integral_sq_gaussianReal])
  have hUI1ρ := unifIntegrableAlong_id_of_sq hUI2ρ
  -- convergence of the whole sequence
  have hconv : Tendsto ρX atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    have hcomp : IsCompact (closure (Set.range ρX)) := by
      refine isCompact_closure_of_isTightMeasureSet ?_
      convert hT using 1
      ext m
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, rfl⟩
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨a, -, ψ, hψ, ha⟩ := hcomp.tendsto_subseq' (x := ρX ∘ ns)
      (Frequently.of_forall fun n => subset_closure ⟨ns n, rfl⟩)
    have hns' : Tendsto (ns ∘ ψ) atTop atTop := hns.comp hψ.tendsto_atTop
    have hgap : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ (ns (ψ n)) : Measure ℝ) -
        ∫ x, x ^ 2 ∂(ρX (ns (ψ n)) : Measure ℝ)) atTop (𝓝 0) := by
      have hg : Tendsto (fun n => 1 - variance (D (ns (ψ n))) (μ (ns (ψ n))) / V (ns (ψ n)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hvar.comp hns')
      refine hg.congr fun n => ?_
      rw [hone, ← hsecond]
      rfl
    have heq := ConvexOrder.eq_of_tendsto_of_tendsto_sub (μs := fun n => ρX (ns (ψ n)))
      (νs := fun n => ρ (ns (ψ n))) (fun n => hcx _) ha (hρ.comp hns')
      ⟨fun n => hUI1ρ.1 _, fun ε hε => let ⟨K, hK⟩ := hUI1ρ.2 ε hε; ⟨K, fun n => hK _⟩⟩
      ⟨fun n => hUI2ρ.1 _, fun ε hε => let ⟨K, hK⟩ := hUI2ρ.2 ε hε; ⟨K, fun n => hK _⟩⟩ hgap
    refine ⟨ψ, ?_⟩
    rw [← heq.2]
    exact ha
  have hTD : TendstoInDistribution (fun n ω => D n ω / √(V n)) atTop id μ (gaussianReal 0 1) :=
    ⟨fun n => (hXm n).aemeasurable, aemeasurable_id, by simpa [Measure.map_id] using hconv⟩
  -- the actual variance
  have hpos : ∀ᶠ n in atTop, 0 < variance (D n) (μ n) :=
    (hvar.eventually (lt_mem_nhds one_pos)).mono fun n hn =>
      (div_pos_iff_of_pos_right (hV n)).1 hn
  set c : ℕ → ℝ := fun n => √(V n) / √(variance (D n) (μ n)) with hc
  have hc1 : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => V n / variance (D n) (μ n)) atTop (𝓝 1) := by
      simpa using hvar.inv₀ one_ne_zero
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    simp only [Real.sqrt_one] at h2
    refine h2.congr fun n => ?_
    simp [hc, Real.sqrt_div (hV n).le]
  have hident : ∀ n, (fun ω => D n ω / √(variance (D n) (μ n))) =
      fun ω => c n * (D n ω / √(V n)) := fun n => by
    funext ω
    by_cases h : √(variance (D n) (μ n)) = 0
    · simp [hc, h]
    · simp only [hc]
      field_simp [h, (hsV n).ne']
  have hlaw : ∀ n, (⟨(μ n).map fun ω => D n ω / √(variance (D n) (μ n)), inferInstance⟩ :
      ProbabilityMeasure ℝ) = (ρX n).map fun x => c n * x := fun n => by
    apply Subtype.ext
    change _ = Measure.map _ ((μ n).map fun ω => D n ω / √(V n))
    rw [Measure.map_map (measurable_const_mul _) (hXm n), hident n]
    rfl
  have hsq_le : ∀ n, ∫ x, x ^ 2 ∂(ρX n : Measure ℝ) ≤ 1 := fun n => by
    rw [← hone n]
    exact (hcx n).integral_le (even_two.convexOn_pow) (hint n)
  have hidX := unifIntegrableAlong_id_of_sq hUIX
  have hM : ∀ n, ∫ x, |x| ∂(ρX n : Measure ℝ) ≤ 1 := fun n => by
    have hi2 : Integrable (fun x : ℝ => x ^ 2) (ρX n : Measure ℝ) := hUIX.1 n
    calc ∫ x, |x| ∂(ρX n : Measure ℝ) ≤ ∫ x, (1 / 2 + x ^ 2 / 2) ∂(ρX n : Measure ℝ) :=
          integral_mono (hidX.1 n).abs ((integrable_const _).add (hi2.div_const 2))
            fun x => by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      _ = 1 / 2 + (∫ x, x ^ 2 ∂(ρX n : Measure ℝ)) / 2 := by
          rw [integral_add (integrable_const _) (hi2.div_const 2), integral_div]
          simp [integral_div]
      _ ≤ 1 := by linarith [hsq_le n]
  have hconv' := tendsto_map_const_mul_of_tendsto hconv hc1 (fun n => hidX.1 n) hM
  have hTD' : TendstoInDistribution (fun n ω => D n ω / √(variance (D n) (μ n))) atTop id μ
      (gaussianReal 0 1) :=
    ⟨fun n => ((hDm n).div_const _).aemeasurable, aemeasurable_id, by
      simpa [Measure.map_id, hlaw] using hconv'⟩
  refine ⟨hTD, hpos, hTD', fun r hr hr2 => ?_⟩
  have hcont : Continuous fun x : ℝ => |x| ^ r := continuous_abs.rpow_const fun _ => Or.inr hr.le
  have hmom : Tendsto (fun n => ∫ ω, |D n ω / √(V n)| ^ r ∂μ n) atTop
      (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) := by
    have := tendsto_integral_of_unifIntegrableAlong hconv (continuous_pow 2) hcont
      (A := 1) (B := 1) (fun x => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r), abs_of_nonneg (sq_nonneg x)]
        rcases le_total |x| 1 with h | h
        · have := Real.rpow_le_one (abs_nonneg x) h hr.le
          nlinarith [sq_nonneg x]
        · have := Real.rpow_le_rpow_of_exponent_le h hr2
          rw [Real.rpow_two, sq_abs] at this
          linarith) hUIX
    refine this.congr fun n => ?_
    exact integral_map (hXm n).aemeasurable hcont.aestronglyMeasurable
  refine ⟨hmom, ?_⟩
  have hcr : Tendsto (fun n => c n ^ r) atTop (𝓝 1) := by
    simpa using hc1.rpow_const (Or.inl one_ne_zero)
  refine (by simpa using hcr.mul hmom : Tendsto (fun n => c n ^ r *
    ∫ ω, |D n ω / √(V n)| ^ r ∂μ n) atTop _).congr fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h := congrFun (hident n) ω
  simp only at h ⊢
  rw [h, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

end GaussianLimit

/-! ### Ordered negatively dependent sums -/

section NegDep

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {k : ℕ → ℕ} {Z : ∀ n, ℕ → Ω n → ℝ}
  (hmeas : ∀ n, ∀ i < k n, Measurable (Z n i)) (h2 : ∀ n, ∀ i < k n, MemLp (Z n i) 2 (μ n))
  (hnqd : ∀ n, ∀ i < k n, ∀ u v,
    (μ n).real ({ω | u ≤ ∑ j ∈ range i, Z n j ω} ∩ {ω | v ≤ Z n i ω}) ≤
      (μ n).real {ω | u ≤ ∑ j ∈ range i, Z n j ω} * (μ n).real {ω | v ≤ Z n i ω})
  (hV : ∀ n, 0 < ∑ i ∈ range (k n), variance (Z n i) (μ n))
  (hL : ∀ ε > 0, Tendsto (fun n =>
    (∑ i ∈ range (k n), ∫ ω in {ω | ε * √(∑ i ∈ range (k n), variance (Z n i) (μ n)) <
        |Z n i ω - ∫ ω', Z n i ω' ∂μ n|}, (Z n i ω - ∫ ω', Z n i ω' ∂μ n) ^ 2 ∂μ n) /
      ∑ i ∈ range (k n), variance (Z n i) (μ n)) atTop (𝓝 0))

include hmeas h2 hnqd hV hL

/-- The normalised sums `D n / √(V n)` are dominated in the convex order by laws of second
moment `1` converging weakly to a standard Gaussian. -/
theorem exists_convexOrder_negDep_sum :
    ∃ ρ : ℕ → ProbabilityMeasure ℝ,
      Tendsto ρ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ∧
      (∀ n, Integrable (fun x : ℝ => x ^ 2) (ρ n : Measure ℝ)) ∧
      (∀ n, ∫ x, x ^ 2 ∂(ρ n : Measure ℝ) = 1) ∧
      ∀ n, ConvexOrder ((μ n).map fun ω =>
        (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
          √(∑ i ∈ range (k n), variance (Z n i) (μ n))) (ρ n) := by
  set V : ℕ → ℝ := fun n => ∑ i ∈ range (k n), variance (Z n i) (μ n) with hVdef
  set m : ∀ n, ℕ → ℝ := fun n i => ∫ ω', Z n i ω' ∂μ n with hm
  have hsV : ∀ n, 0 < √(V n) := fun n => Real.sqrt_pos.2 (hV n)
  obtain ⟨ρ, h1, h2', h3, h4⟩ := exists_convexOrder_tendsto_gaussian_of_lindeberg
    (μ := μ) (k := k) (W := fun n i ω => (Z n i ω - m n i) / √(V n))
    (fun n i hi => ((hmeas n i hi).sub_const _).div_const _)
    (fun n i hi => by
      simpa [div_eq_inv_mul] using ((h2 n i hi).sub (memLp_const (m n i))).const_mul (√(V n))⁻¹)
    (fun n i hi => by
      simp only [hm]
      rw [integral_div, integral_sub ((h2 n i hi).integrable one_le_two) (integrable_const _)]
      simp)
    (fun n => by
      simp only [div_pow]
      rw [← div_self (hV n).ne', hVdef, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_div, variance_eq_integral (hmeas n i (Finset.mem_range.1 hi)).aemeasurable]
      congr 1
      exact Real.sq_sqrt (hV n).le)
    (fun n i hi1 hi u v => by
      have hset1 : {ω | u ≤ ∑ j ∈ range i, (Z n j ω - m n j) / √(V n)} =
          {ω | u * √(V n) + ∑ j ∈ range i, m n j ≤ ∑ j ∈ range i, Z n j ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, ← Finset.sum_div, Finset.sum_sub_distrib,
          le_div_iff₀ (hsV n)]
        constructor <;> intro h <;> linarith
      have hset2 : {ω | v ≤ (Z n i ω - m n i) / √(V n)} =
          {ω | v * √(V n) + m n i ≤ Z n i ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, le_div_iff₀ (hsV n)]
        constructor <;> intro h <;> linarith
      simp only [hset1, hset2]
      exact hnqd n i hi _ _)
    (fun ε hε => by
      refine (hL ε hε).congr fun n => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hset : {ω | ε < |(Z n i ω - m n i) / √(V n)|} =
          {ω | ε * √(V n) < |Z n i ω - m n i|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos (hsV n), lt_div_iff₀ (hsV n)]
      simp only [hset, div_pow]
      rw [integral_div]
      congr 1
      exact (Real.sq_sqrt (hV n).le).symm)
  refine ⟨ρ, h1, h2', h3, fun n => ?_⟩
  have := h4 n
  simp only [← Finset.sum_div] at this
  exact this

/-- **Tightness.** The normalised sums `D n / √(V n)` are tight. -/
theorem isTightMeasureSet_negDep_sum :
    IsTightMeasureSet (Set.range fun n => (μ n).map fun ω =>
      (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
        √(∑ i ∈ range (k n), variance (Z n i) (μ n))) := by
  obtain ⟨ρ, -, hint, hone, hcx⟩ := exists_convexOrder_negDep_sum hmeas h2 hnqd hV hL
  refine isTightMeasureSet_range_of_integral_sq_le (C := 1) (fun n => ?_) fun n => ?_
  · exact (hcx n).integrable_of_integrable (even_two.convexOn_pow) (hint n)
  · rw [← hone n]
    exact (hcx n).integral_le (even_two.convexOn_pow) (hint n)

/-- **Uniform integrability of the squares** of the normalised sums `D n / √(V n)`. -/
theorem unifIntegrableAlong_sq_negDep_sum :
    UnifIntegrableAlong (fun x : ℝ => x ^ 2) fun n => (μ n).map fun ω =>
      (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
        √(∑ i ∈ range (k n), variance (Z n i) (μ n)) := by
  obtain ⟨ρ, hρ, hint, hone, hcx⟩ := exists_convexOrder_negDep_sum hmeas h2 hnqd hV hL
  refine ConvexOrder.unifIntegrableAlong hcx (by fun_prop) convexOn_abs_sq ?_
  exact unifIntegrableAlong_of_tendsto_integral hρ (continuous_pow 2) (fun x => sq_nonneg x)
    hint integrable_sq_gaussianReal (by simp [hone, integral_sq_gaussianReal])

/-- **Subsequential limits.** Every subsequential weak limit of the normalised sums
`D n / √(V n)` is dominated by a standard Gaussian in the convex order. -/
theorem convexOrder_gaussian_of_tendsto_negDep_sum {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨(μ (φ n)).map fun ω =>
      (∑ i ∈ range (k (φ n)), (Z (φ n) i ω - ∫ ω', Z (φ n) i ω' ∂μ (φ n))) /
        √(∑ i ∈ range (k (φ n)), variance (Z (φ n) i) (μ (φ n))), inferInstance⟩) atTop
          (𝓝 ν)) :
    ConvexOrder ν (gaussianReal 0 1) := by
  obtain ⟨ρ, hρ, hint, hone, hcx⟩ := exists_convexOrder_negDep_sum hmeas h2 hnqd hV hL
  have hUI2 : UnifIntegrableAlong (fun x : ℝ => x ^ 2) fun n => (ρ n : Measure ℝ) :=
    unifIntegrableAlong_of_tendsto_integral hρ (continuous_pow 2) (fun x => sq_nonneg x)
      hint integrable_sq_gaussianReal (by simp [hone, integral_sq_gaussianReal])
  have hUI : UnifIntegrableAlong (fun x : ℝ => x) fun n => (ρ (φ n) : Measure ℝ) :=
    ⟨fun n => (unifIntegrableAlong_id_of_sq hUI2).1 (φ n), fun ε hε =>
      let ⟨K, hK⟩ := (unifIntegrableAlong_id_of_sq hUI2).2 ε hε; ⟨K, fun n => hK (φ n)⟩⟩
  refine ConvexOrder.of_tendsto ?_ hlim (hρ.comp hφ.tendsto_atTop) hUI
  exact fun n => hcx (φ n)


/-- **Gaussian limit.** If moreover `Var (D n) / V n → 1`, then `D n / √(V n)` converges in
distribution to a standard Gaussian, `Var (D n) > 0` for all large `n`, the same holds with the
denominator `√(Var (D n))`, and for `0 < r ≤ 2` the absolute `r`-th moments of both normalised
sums converge to that of the standard Gaussian. -/
theorem tendstoInDistribution_negDep_sum
    (hvar : Tendsto (fun n =>
      variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n) /
        ∑ i ∈ range (k n), variance (Z n i) (μ n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
        √(∑ i ∈ range (k n), variance (Z n i) (μ n))) atTop id μ (gaussianReal 0 1) ∧
      (∀ᶠ n in atTop,
        0 < variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n)) ∧
      TendstoInDistribution (fun n ω => (∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
        √(variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n)))
        atTop id μ (gaussianReal 0 1) ∧
      ∀ r : ℝ, 0 < r → r ≤ 2 →
        Tendsto (fun n => ∫ ω, |(∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
          √(∑ i ∈ range (k n), variance (Z n i) (μ n))| ^ r ∂μ n) atTop
          (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) ∧
        Tendsto (fun n => ∫ ω, |(∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) /
          √(variance (fun ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n)) (μ n))| ^ r
            ∂μ n) atTop (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1)) := by
  obtain ⟨ρ, hρ, hint, hone, hcx⟩ := exists_convexOrder_negDep_sum hmeas h2 hnqd hV hL
  refine tendstoInDistribution_of_convexOrder_of_tendsto_variance
    (D := fun n ω => ∑ i ∈ range (k n), (Z n i ω - ∫ ω', Z n i ω' ∂μ n))
    (V := fun n => ∑ i ∈ range (k n), variance (Z n i) (μ n))
    (fun n => Finset.measurable_sum _ fun i hi => (hmeas n i (Finset.mem_range.1 hi)).sub_const _)
    (fun n => ?_) hV hρ hint hone hcx hvar
  rw [integral_finsetSum (f := fun i ω => Z n i ω - ∫ ω', Z n i ω' ∂μ n) _ fun i hi =>
    ((h2 n i (Finset.mem_range.1 hi)).integrable one_le_two).sub (integrable_const _)]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [integral_sub ((h2 n i (Finset.mem_range.1 hi)).integrable one_le_two)
    (integrable_const _)]
  simp

end NegDep

end ProbabilityTheory
