/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrappers for critical nearest-neighbour bond percolation on `ℤ²`, proved from
`PercLib/Models/Planar/CriticalProbability.lean`, `PercLib/Models/Planar/RSW.lean`,
`PercLib/Models/Planar/Arms/OneArm.lean`, `PercLib/Models/Planar/Arms/TwoPoint.lean`,
`PercLib/Models/Planar/Arms/IncipientCluster.lean` and
`PercLib/Models/Planar/Arms/ThreePoint.lean`. No new definitions.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Models.Planar.Arms.IncipientCluster
public import PercLib.Models.Planar.Arms.OneArm
public import PercLib.Models.Planar.Arms.ThreePoint
public import PercLib.Models.Planar.Arms.TwoPoint
public import PercLib.Models.Planar.CriticalProbability
public import PercLib.Models.Planar.RSW

/-!
# Critical bond percolation on `ℤ²`: correspondence

Wiki correspondence for the planar results of the critical-exponents and size-biased-laws
articles: the Harris–Kesten theorem with the RSW estimate, the one-arm scale bounds, the
comparison of the two-point function with the square of the one-arm probability, Kesten's
incipient infinite cluster, and the logarithmic exponent of the three-point function. Each
theorem restates, as one conjunction, results proved under their own names in the imported
modules; other code uses those results, not these conjunctions.

Conventions. A configuration is a set of open pairs and its law is `law q`. Nearest-neighbour
bond percolation at `p = 1/2` is a profile `q` with `q e = 1/2` on the edges of `ℤ²`; events
that read only the edges, `crossing` and `armEvent`, need nothing off the edges, and the
two-point function `tau q 0 x` of the open graph needs `q = 0` off the edges. In the intensity
parametrisation `p = 1 - e^{-β}` on the edges and `0` elsewhere, with kernel
`(zdGraph 2).edgeSet.indicator 1`, `p = 1/2` is `β = log 2`. The one-arm probability
`A(r) = P(0 ↔ ∂B_r)` is the probability of `armEvent 0 r`, and `‖x‖∞` is
`max (x 0).natAbs (x 1).natAbs`.

## Main results

* `rootCriticalIntensity_eq_log_two_and_exists_pos_le_law_crossing`
* `exists_armEvent_bounds_and_tendsto_law_armEvent_zero`
* `exists_tau_comparable_armEvent_sq_and_exponents`
* `exists_measure_tendsto_cond_armEvent_and_cond_cluster_infinite`
* `tendsto_neg_log_law_conn_inter_conn_div_log_of_tendsto_log_div_log`
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology PercLib.Percolation.Bond PercLib.Models.Site
  PercLib.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PercLib.Models.Planar

/-- **The Harris–Kesten theorem and the RSW estimate.** For nearest-neighbour bond percolation
on `ℤ²`, `p_c = 1/2`: with kernel `(zdGraph 2).edgeSet.indicator 1` and edge probability
`1 - e^{-β}`, the critical intensity at every root is `log 2`. At `p = 1/2`, for each integer
`k ≥ 2` there is `c_k > 0` such that for every integer `n ≥ 1` the rectangle
`[0, 2kn] × [0, 2n]` has an open left-to-right crossing, using edges inside the rectangle, with
probability at least `c_k`. The corresponding statements in other positions and orientations:
for each `k` there is `c > 0` such that for every `n ≥ 1` and every corner `lo`, the `kn × n`
box at `lo` is crossed from left to right, and the `n × kn` box at `lo` from bottom to top, with
probability at least `c`. -/
@[tag "WD31"]
theorem rootCriticalIntensity_eq_log_two_and_exists_pos_le_law_crossing :
    (∀ x : LatticeSite 2,
      rootCriticalIntensity ((zdGraph 2).edgeSet.indicator 1) x =
        ENNReal.ofReal (Real.log 2)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ c : ℝ≥0∞, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ n : ℕ, 1 ≤ n → c ≤ law q (crossing 0 0 ![2 * (k : ℤ) * n, 2 * n])) ∧
    ∀ k : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (i : Fin 2) (lo : LatticeSite 2) (n : ℕ), 1 ≤ n →
        c ≤ law q (crossing i lo
          (lo + if i = 0 then ![(k : ℤ) * n, n] else ![(n : ℤ), k * n])) :=
  ⟨rootCriticalIntensity_indicator_edgeSet_eq_log_two, exists_pos_le_law_crossing_zero,
    exists_pos_le_law_crossing⟩

/-- **One-arm scale bounds.** For nearest-neighbour bond percolation on `ℤ²` at `p = 1/2`, with
`A(r) = P(0 ↔ ∂B_r)`, there are constants `c, C, a, b > 0` such that for all integers
`1 ≤ r ≤ R`: `A(2r) ≥ c A(r)` and `c (R/r)^{-b} A(r) ≤ A(R) ≤ C (R/r)^{-a} A(r)`. In particular
`A(r)` lies between two positive polynomial bounds, `c R^{-b} ≤ A(R) ≤ C R^{-a}` for `R ≥ 1`,
and tends to zero; and there is almost surely no infinite open cluster at `p_c = 1/2`. -/
@[tag "XB1U"]
theorem exists_armEvent_bounds_and_tendsto_law_armEvent_zero :
    (∃ c C a b : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < b ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        c * (law q).real (armEvent 0 r) ≤ (law q).real (armEvent 0 (2 * r)) ∧
        c * ((R : ℝ) / r) ^ (-b) * (law q).real (armEvent 0 r) ≤ (law q).real (armEvent 0 R) ∧
        (law q).real (armEvent 0 R) ≤ C * ((R : ℝ) / r) ^ (-a) * (law q).real (armEvent 0 r)) ∧
    (∃ c C a b : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < b ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ, 1 ≤ R →
        c * (R : ℝ) ^ (-b) ≤ (law q).real (armEvent 0 R) ∧
        (law q).real (armEvent 0 R) ≤ C * (R : ℝ) ^ (-a)) ∧
    (∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      Tendsto (fun r : ℕ => law q (armEvent 0 r)) atTop (𝓝 0)) ∧
    ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      law q {ω | ∃ x, (cluster (ω ∩ (zdGraph 2).edgeSet) x).Infinite} = 0 :=
  ⟨exists_armEvent_bounds, exists_armEvent_polynomial_bounds,
    fun _ hq => tendsto_law_armEvent_zero hq,
    fun _ hq => law_exists_cluster_infinite_eq_zero_of_half hq⟩

/-- **The two-point function is comparable to the square of the one-arm probability.** For
critical nearest-neighbour bond percolation on `ℤ²` (every edge open with probability `1/2`, no
other pair ever open), there are constants `0 < c_* ≤ C_* < ∞` such that every `x ≠ 0`, with
`r = ‖x‖∞`, satisfies `c_* A(r)² ≤ τ(0, x) ≤ C_* A(r)²`. Consequently the logarithmic one-arm
limit `lim -log A(r) / log r` exists if and only if the logarithmic two-point limit
`lim -log τ(0, x) / log ‖x‖` exists over all vertices tending to infinity (along the cofinite
filter); for every real `L` the first limit is `L` exactly when the second is `2L`, which with
`1/ρ = L` and `η = 2L` (conventions of tag BLNL) is `η = 2/ρ`; and every one-arm limit lies in
`[a, b]` with `a > 0`, so `ρ` is finite and positive. More strongly, for each real `s`,
`A(r) ≍ r^{-s}` is equivalent to `τ(0, x) ≍ ‖x‖^{-2s}`, uniformly in `x ≠ 0`. -/
@[tag "Y8K3"]
theorem exists_tau_comparable_armEvent_sq_and_exponents :
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ x : LatticeSite 2, x ≠ 0 →
        c * (law q).real (armEvent 0 (max (x 0).natAbs (x 1).natAbs)) ^ 2 ≤
          (tau q 0 x).toReal ∧
        (tau q 0 x).toReal ≤
          C * (law q).real (armEvent 0 (max (x 0).natAbs (x 1).natAbs)) ^ 2) ∧
    (∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ((∃ L : ℝ, Tendsto (fun r : ℕ => -Real.log ((law q).real (armEvent 0 r)) / Real.log r)
          atTop (𝓝 L)) ↔
        ∃ M : ℝ, Tendsto (fun x : LatticeSite 2 => -Real.log (tau q 0 x).toReal / Real.log ‖x‖)
          cofinite (𝓝 M))) ∧
    (∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ L : ℝ,
        Tendsto (fun r : ℕ => -Real.log ((law q).real (armEvent 0 r)) / Real.log r) atTop
          (𝓝 L) ↔
        Tendsto (fun x : LatticeSite 2 => -Real.log (tau q 0 x).toReal / Real.log ‖x‖) cofinite
          (𝓝 (2 * L))) ∧
    (∃ a b : ℝ, 0 < a ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ L : ℝ,
      Tendsto (fun r : ℕ => -Real.log ((law q).real (armEvent 0 r)) / Real.log r) atTop (𝓝 L) →
        a ≤ L ∧ L ≤ b) ∧
    ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ s : ℝ,
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
          c * (r : ℝ) ^ (-s) ≤ (law q).real (armEvent 0 r) ∧
            (law q).real (armEvent 0 r) ≤ C * (r : ℝ) ^ (-s)) ↔
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : LatticeSite 2, x ≠ 0 →
          c * ‖x‖ ^ (-(2 * s)) ≤ (tau q 0 x).toReal ∧
            (tau q 0 x).toReal ≤ C * ‖x‖ ^ (-(2 * s))) :=
  ⟨exists_tau_comparable_armEvent_sq,
    fun _ hq hq0 => exists_tendsto_neg_log_law_armEvent_div_log_iff hq hq0,
    fun _ hq hq0 => tendsto_neg_log_law_armEvent_div_log_iff hq hq0,
    exists_pos_le_of_tendsto_neg_log_law_armEvent_div_log,
    fun _ hq hq0 => exists_armEvent_rpow_bounds_iff_exists_tau_rpow_bounds hq hq0⟩

/-- **Kesten's incipient infinite cluster.** For nearest-neighbour bond percolation on `ℤ²`,
with `Q_r = [-r, r]²`, there is a probability law `ν` such that for every cylinder event `A`
(determined by the pairs in a finite set `F`),
`ν(A) = lim_{r → ∞} P_{p_c}(A | 0 ↔ Q_r^c) = lim_{p ↓ p_c} P_p(A | |K_0| = ∞)`; under `ν`
exactly one infinite open cluster exists and it contains zero. Here `p = 1 - e^{-β}` on the
edges and `0` elsewhere, so `p_c = 1/2` is `β = log 2` and `p ↓ p_c` is `β ↓ log 2`, and
`0 ↔ Q_r^c` is `armEvent 0 (r + 1)`. -/
@[tag "FM8D"]
theorem exists_measure_tendsto_cond_armEvent_and_cond_cluster_infinite :
    ∃ ν : Measure (Config (LatticeSite 2)), IsProbabilityMeasure ν ∧
      (∀ (F : Finset (Sym2 (LatticeSite 2))) (A : Set (Config (LatticeSite 2))),
        (∀ ω, ω ∈ A ↔ ω ∩ ↑F ∈ A) →
        Tendsto (fun r : ℕ => (law (intensityProfile ((zdGraph 2).edgeSet.indicator 1)
            ⟨Real.log 2, (Real.log_pos one_lt_two).le⟩))[|armEvent 0 (r + 1)] A)
          atTop (𝓝 (ν A)) ∧
        Tendsto (fun β : ℝ≥0 => (law (intensityProfile ((zdGraph 2).edgeSet.indicator 1)
            β))[|{ω | (cluster (ω ∩ (zdGraph 2).edgeSet) 0).Infinite}] A)
          (𝓝[>] ⟨Real.log 2, (Real.log_pos one_lt_two).le⟩) (𝓝 (ν A))) ∧
      ν {ω | (cluster (ω ∩ (zdGraph 2).edgeSet) 0).Infinite ∧
        ∀ x, (cluster (ω ∩ (zdGraph 2).edgeSet) x).Infinite →
          cluster (ω ∩ (zdGraph 2).edgeSet) x = cluster (ω ∩ (zdGraph 2).edgeSet) 0} = 1 :=
  exists_incipientInfiniteCluster

/-- **The three-point logarithmic exponent retains the smallest pair scale.** For critical
nearest-neighbour bond percolation on `ℤ²` (every edge open with probability `1/2`, no other
pair ever open), suppose that `A(r) = r^{-α+o(1)}`, written as `-log A(r) / log r → α`. Let
`(aₙ, bₙ, cₙ)` be a sequence of distinct triples whose largest pair distance `Rₙ` tends to
infinity and whose smallest pair distance `sₙ` satisfies `log sₙ / log Rₙ → λ`, all distances in
`‖·‖∞`. Then `-log t(aₙ, bₙ, cₙ) / log Rₙ → α (2 + λ)`, that is
`t(aₙ, bₙ, cₙ) = Rₙ^{-α(2+λ)+o(1)}`, where `t(a, b, c)` is the probability that `a`, `b`, `c` lie
in one open cluster, the event `conn a b ∩ conn a c`. The condition `λ ∈ [0, 1]` is not assumed:
it follows from `1 ≤ sₙ ≤ Rₙ`. -/
@[tag "UQ4B"]
theorem tendsto_neg_log_law_conn_inter_conn_div_log_of_tendsto_log_div_log :
    ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → (∀ e ∉ (zdGraph 2).edgeSet, q e = 0) →
      ∀ α lam : ℝ,
      Tendsto (fun r : ℕ => -Real.log ((law q).real (armEvent 0 r)) / Real.log r) atTop
        (𝓝 α) →
      ∀ (a b c : ℕ → LatticeSite 2) (dab dac dbc : ℕ → ℕ),
      (∀ n, dab n = max (a n 0 - b n 0).natAbs (a n 1 - b n 1).natAbs) →
      (∀ n, dac n = max (a n 0 - c n 0).natAbs (a n 1 - c n 1).natAbs) →
      (∀ n, dbc n = max (b n 0 - c n 0).natAbs (b n 1 - c n 1).natAbs) →
      (∀ n, a n ≠ b n ∧ a n ≠ c n ∧ b n ≠ c n) →
      Tendsto (fun n => max (max (dab n) (dac n)) (dbc n)) atTop atTop →
      Tendsto (fun n => Real.log ((min (min (dab n) (dac n)) (dbc n) : ℕ) : ℝ) /
        Real.log ((max (max (dab n) (dac n)) (dbc n) : ℕ) : ℝ)) atTop (𝓝 lam) →
      Tendsto (fun n => -Real.log ((law q).real (conn (a n) (b n) ∩ conn (a n) (c n))) /
        Real.log ((max (max (dab n) (dac n)) (dbc n) : ℕ) : ℝ)) atTop (𝓝 (α * (2 + lam))) :=
  fun _ hq hq0 _ _ hα _ _ _ _ _ _ hdab hdac hdbc hne hRtop hlam =>
    tendsto_neg_log_law_conn_inter_conn_div_log_of_distinct hq hq0 hα hdab hdac hdbc hne hRtop
      hlam

end PercLib.Models.Planar
