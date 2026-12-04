---
id: schur-test-l2
title: Schur test for nonnegative kernels on l² of countable sets
difficulty: medium
kind: interface
labels: []
---

# Schur test for nonnegative kernels on ℓ² of countable sets

## Goal
Prove the Schur test for nonnegative kernels on ℓ² of countable sets, as stated under Target.

## Target

Let `X, Y` be countable types, `K : X → Y → ℝ≥0`, and `p : X → ℝ`, `q : Y → ℝ` strictly
positive. Suppose there are `α, β ≥ 0` with

    ∑'_y K(x,y) q(y) ≤ α p(x)   for all x,     ∑'_x K(x,y) p(x) ≤ β q(y)   for all y.

Then for every `g ∈ ℓ²(Y)` the series `(T g)(x) = ∑'_y K(x,y) g(y)` converges absolutely,
`T g ∈ ℓ²(X)`, and `‖T g‖₂ ≤ √(α β) ‖g‖₂`. In particular `T` defines a bounded linear map
`ℓ²(Y) →L[ℝ] ℓ²(X)` of norm at most `√(αβ)`. Also wanted, as a corollary: the special case
`p = q = 1` (row sums `≤ α`, column sums `≤ β`), and the complex-valued version (`g` complex,
same bound), since kernels with phases `K(x,y) e^{iθ(x,y)}` are bounded by `|K|`.

Lean sketch (spelling free):

```lean
theorem schur_test {X Y : Type*} [Countable X] [Countable Y]
    (K : X → Y → ℝ≥0) (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (α β : ℝ) (hrow : ∀ x, ∑' y, (K x y : ℝ) * q y ≤ α * p x)
    (hcol : ∀ y, ∑' x, (K x y : ℝ) * p x ≤ β * q y) (g : lp (fun _ : Y => ℝ) 2) :
    ∃ Tg : lp (fun _ : X => ℝ) 2,
      (∀ x, HasSum (fun y => (K x y : ℝ) * g y) (Tg x)) ∧ ‖Tg‖ ≤ Real.sqrt (α * β) * ‖g‖
```

(Summability hypotheses implicit in the `∑'` above must be made explicit, or the sums taken in
`ℝ≥0∞`.)

## Literature

I. Schur, J. reine angew. Math. 140 (1911) 1–28; P. R. Halmos and V. S. Sunder, *Bounded
Integral Operators on L² Spaces*, Springer (1978), Theorem 5.2. Proof: Cauchy–Schwarz with
the weights `K q` and `K / q`.

## Owned files
- New `PercLib/Analysis/SchurTest.lean` (general lemmas in Mathlib namespaces, D-35 / ruling 32.2).
- Its import line in `PercLib.lean`.

## Allowed inputs

Mathlib `lp`, `tsum`; `PercLib/Analysis/HadamardOperator.lean` (existing `ℓ²` operator
conventions in the library). Search Mathlib for an existing Schur test first and report.

## Stop condition

Done when the weighted statement and its two corollaries are proved.

## Hand-off
Pull request description: the statements in full, what was searched (Mathlib, Tau Ceti), build result.
