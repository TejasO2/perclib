---
id: integer-lattice-fourier
title: Fourier transform of summable functions on Z^d - inversion, Plancherel, convolution
difficulty: medium
kind: interface
labels: []
---

# Fourier transform of summable functions on ℤ^d: inversion, Plancherel, convolution

## Goal

Mathlib and Tau Ceti develop Fourier series on the torus `UnitAddTorus d` starting from the
function on the torus (`mFourierCoeff`, `mFourierBasis`, Parseval for `L²`, Fourier
multipliers). Lattice models work in the opposite direction: they start from a summable
function `f` on `ℤ^d` (a step distribution, a two-point function, a Green function) and pass to
its transform `f̂(k) = ∑_x f(x) e^{ik·x}` on `[-π,π]^d`. This task provides that direction once,
in both the torus and the `[-π,π]^d` coordinates, so that later lattice estimates can quote it
instead of re-deriving character orthogonality each time.

## Target

Let `d` be a finite type (or `d : ℕ` with `Fin d`). For `f ∈ ℓ¹(ℤ^d)` (complex or real valued)
define `f̂(k) = ∑_x f(x) e^{i k·x}` for `k ∈ ℝ^d` (equivalently a continuous function on the
torus `(ℝ/2πℤ)^d`; on `UnitAddTorus d` this is `θ ↦ ∑_x f(x) mFourier x θ`).

(a) **Continuity and bounds.** `f̂` is continuous, `2π`-periodic in each coordinate, and
    `‖f̂‖_∞ ≤ ‖f‖₁`. If `f` is real and even, `f̂` is real and equals `∑_x f(x) cos(k·x)`.

(b) **Inversion.** For every `x ∈ ℤ^d`,
    `f(x) = (2π)^{-d} ∫_{[-π,π]^d} f̂(k) e^{-ik·x} dk`; on the torus,
    `mFourierCoeff f̂ x = f(-x)` or `f(x)` according to the sign convention chosen (state it).

(c) **Plancherel.** `∑_x |f(x)|² = (2π)^{-d} ∫_{[-π,π]^d} |f̂(k)|² dk`;
    and for `f, g ∈ ℓ¹`, `∑_x f(x) conj(g(x)) = (2π)^{-d} ∫ f̂ conj(ĝ)`.

(d) **Convolution theorem.** For `f, g ∈ ℓ¹`, `f ⋆ g ∈ ℓ¹` with `(f ⋆ g)^ = f̂ ĝ`; hence
    `(f^{⋆n})^ = f̂^n` for convolution powers.

(e) **Resolvent of a probability law.** If `D ≥ 0` with `∑_x D(x) = 1` and `0 ≤ μ < 1`, then
    `G_μ = ∑_{n ≥ 0} μ^n D^{⋆n}` is in `ℓ¹` with `∑_x G_μ(x) = (1 - μ)⁻¹` and
    `Ĝ_μ(k) = (1 - μ D̂(k))⁻¹`; consequently
    `G_μ(x) = (2π)^{-d} ∫_{[-π,π]^d} e^{-ik·x} / (1 - μ D̂(k)) dk`.

(f) **Uniqueness.** If `f, g ∈ ℓ¹` and `f̂ = ĝ` almost everywhere on `[-π,π]^d`, then `f = g`.

Lean sketch for (b) and (d) (spelling free):

```lean
theorem latticeFourier_inversion {d : ℕ} {f : (Fin d → ℤ) → ℂ} (hf : Summable f) (x : Fin d → ℤ) :
    f x = ((2 * π) ^ d)⁻¹ *
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-π) π),
        (∑' y, f y * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ))) *
          Complex.exp (-Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))

theorem latticeFourier_conv {d : ℕ} {f g : (Fin d → ℤ) → ℂ} (hf : Summable f) (hg : Summable g)
    (k : Fin d → ℝ) :
    ∑' x, (∑' y, f y * g (x - y)) * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) =
      (∑' x, f x * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))) *
      (∑' x, g x * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)))
```

A definition of the transform (`latticeFourier`, in a `Defs.lean`) is allowed and encouraged;
give both the torus form and the `[-π,π]^d` form with a lemma relating them
(`UnitAddTorus.integral_preimage` and `measurePreserving_equivPiIoc` do the change of variables).

## Literature

Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge (2004), Chapter I
(§1–2) and the multi-dimensional remarks; W. Rudin, *Fourier Analysis on Groups*, Wiley (1962),
§1.2–1.6 (the dual pair `ℤ^d` / `𝕋^d`); G. F. Lawler and V. Limic, *Random Walk: A Modern
Introduction*, Cambridge (2010), §2.1. Route: (b) by summing the orthogonality relation of
characters under the integral (dominated by `‖f‖₁`); (c) from Mathlib's
`hasSum_sq_mFourierCoeff` applied to `f̂` once (b) identifies its coefficients; (d) by Fubini
for absolutely summable double series; (e) from (d) and the geometric series.

## Owned files

- New `PercLib/Analysis/LatticeFourier/Defs.lean` (the transform, if a definition is used).
- New `PercLib/Analysis/LatticeFourier/Basic.lean`.
- Their import lines in `PercLib.lean`.

## Allowed inputs

Mathlib's `Mathlib.Analysis.Fourier.AddCircleMulti` (`mFourier`, `mFourierCoeff`,
`hasSum_sq_mFourierCoeff`, `hasSum_mFourier_series_of_summable`, `integral_preimage`);
Tau Ceti's `TauCeti.Analysis.Fourier.Torus` modules (search there first: if any of (a)–(f) exists,
use it and say so; in particular `TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier` in
`TauCeti.Analysis.Fourier.Torus.Decay` already gives the torus form of (b) for absolutely summable coefficients, so
(b) on the torus is a bridge to it); `PercLib/Analysis/LazyWalkThresholds.lean` (`integral_ball_exp_inner`,
character orthogonality on the box); `PercLib/Analysis/DiscreteConvolution.lean`.

## Stop condition

Done when (a)–(f) are proved, in both the torus and the `[-π,π]^d` forms. If something in
(a)–(f) is already in Mathlib or Tau Ceti, add only the missing bridge and list the existing
names in the pull request.

## Hand-off

Pull request description: the statements in full, the sign convention, what was searched
(Mathlib, Tau Ceti), build result.
