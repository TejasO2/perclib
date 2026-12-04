---
id: partition-functional-derivative
title: Intensity derivative of a partition functional as a sum over pairs of clusters
difficulty: medium
kind: interface
labels: [requested]
---

# Intensity derivative of a partition functional as a sum over pairs of clusters

## Goal
Prove the statement below. No wiki assertion tag is required.

## Target

Let `V` be a finite type and `J : Sym2 V → ℝ≥0` with `J s(v,v) = 0`. Let `λ : ℝ → Sym2 V → ℝ≥0`
be a differentiable family of pair intensities with derivative `w t e = ∂_t λ t e`, and let
`P_t` be independent bond percolation in which the pair `e` is open with probability
`1 - exp(-λ t e)` (the library's `intensityProfile`). Write `π(ω)` for the partition of `V`
into open clusters. For disjoint `A, B ⊆ V` put `W_t(A,B) = ∑_{a∈A, b∈B} w t s(a,b)`, and for
two distinct blocks `A, B` of a partition `π` write `π^{A∪B}` for `π` with `A` and `B` merged.

**Statement.** For every `f : Setoid V → ℝ`,

    d/dt E_t[f(π)] = E_t[ ∑_{ {A,B} ⊂ π, A ≠ B } W_t(A,B) · (f(π^{A∪B}) - f(π)) ],

the sum being over unordered pairs of distinct blocks.

Lean sketch (spelling free):

```lean
theorem hasDerivAt_expectation_partition [Fintype V] [DecidableEq V]
    (lam : ℝ → Sym2 V → ℝ≥0) (w : Sym2 V → ℝ) (t : ℝ)
    (hlam : ∀ e, HasDerivAt (fun s => (lam s e : ℝ)) (w e) t) (f : Setoid V → ℝ) :
    HasDerivAt (fun s => ∫ ω, f (clusterSetoid ω) ∂(bondLaw (intensityProfile' (lam s))))
      (∫ ω, ∑ AB in distinctBlockPairs (clusterSetoid ω),
          crossWeight w AB * (f (merge (clusterSetoid ω) AB) - f (clusterSetoid ω))
        ∂(bondLaw (intensityProfile' (lam t)))) t
```

## Literature

Russo's formula in the parametrisation `1 - e^{-λ}` with the closed indicator kept (already in
the library as `hasDerivAt_integral_intensityProfile`, `PercLib/Percolation/Bond/MomentDerivatives.lean`);
grouping the closed pairs by the two clusters they join gives the statement.

## Owned files

`PercLib/Percolation/Bond/PartitionDerivative.lean` (new), plus one import line in `PercLib.lean`.

## Allowed inputs

`PercLib/Percolation/Bond/MomentDerivatives.lean` (the cluster-moment derivative
`hasDerivAt_moment_of_transitive` should become a corollary with `f(π) = ∑_A |A|^{k+1}`),
`PercLib/Probability/PartitionSizeMoments.lean`, `PercLib/Percolation/Bond/ClusterPartition.lean`.

## Stop condition

Done when the statement is proved and the existing moment derivative is re-derived from it or
shown to agree with it.
