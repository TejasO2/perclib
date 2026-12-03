/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Correspondence wrapper for the total-progeny law of the Galton–Watson process with zero or two
offspring, proved in `PercLib.Probability.GaltonWatson.ZeroTwo`. Mathematical reference:
M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl.
Probab. 6 (1969) 682–686. No new definitions.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Probability.GaltonWatson.ZeroTwo

/-!
# Galton–Watson process: zero or two offspring

## Main results

* `PercLib.Probability.totalProgeny_law_and_asymptotics_of_zero_two`: for the offspring law
  with mass `1/2` at `0` and at `2`, the exact law of the total progeny, its local equivalent
  along odd sizes and its tail equivalent along all sizes.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Real
open scoped ENNReal

namespace PercLib.Probability

/-- **Total progeny with zero or two offspring.** If each individual has no child or two
children, with probability one half each, then the total progeny `T` is odd almost surely,
with `P(T = 2k + 1) = (k + 1)⁻¹ C(2k, k) 2^{-(2k+1)}`, a Catalan number over `2^{2k+1}`.
Along odd sizes `n = 2k + 1`, `P(T = n)` is asymptotic to `√(2/π) n^{-3/2}`, while over all
sizes `P(T ≥ n)` is asymptotic to `√(2/π) n^{-1/2}`. -/
@[tag "AGPB"]
theorem totalProgeny_law_and_asymptotics_of_zero_two (p : PMF ℕ) (h0 : p 0 = 2⁻¹)
    (h2 : p 2 = 2⁻¹) :
    (∀ k : ℕ, (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)} =
        ((k : ℝ) + 1)⁻¹ * ((2 * k).choose k : ℝ) * 2⁻¹ ^ (2 * k + 1)) ∧
      (∀ k : ℕ, galtonWatsonMeasure p {ω | totalProgeny ω = (2 * k + 2 : ℕ)} = 0) ∧
      ((fun k : ℕ => (galtonWatsonMeasure p).real {ω | totalProgeny ω = (2 * k + 1 : ℕ)})
        ~[atTop] fun k : ℕ => √(2 / π) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ((fun n : ℕ => (galtonWatsonMeasure p).real {ω | (n : ℝ≥0∞) ≤ totalProgeny ω})
        ~[atTop] fun n : ℕ => √(2 / π) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
  ⟨galtonWatsonMeasure_real_totalProgeny_eq_two_mul_add_one_of_zero_two h0 h2,
    galtonWatsonMeasure_totalProgeny_eq_two_mul_add_two_of_zero_two h0 h2,
    galtonWatsonMeasure_real_totalProgeny_odd_isEquivalent_of_zero_two h0 h2,
    galtonWatsonMeasure_real_natCast_le_totalProgeny_isEquivalent_of_zero_two h0 h2⟩

end PercLib.Probability
