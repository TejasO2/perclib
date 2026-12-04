/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Intrinsic balls, spheres and one-arm probabilities

Balls and spheres use graph distance in the open graph. The intrinsic one-arm event
is the event that the corresponding sphere is nonempty.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The vertices within open-graph distance `r` of `o`. -/
def intrinsicBall (ω : Config V) (o : V) (r : ℕ) : Set V :=
  {x | (openGraph ω).edist o x ≤ r}

/-- The vertices at open-graph distance exactly `r` from `o`. -/
def intrinsicSphere (ω : Config V) (o : V) (r : ℕ) : Set V :=
  {x | (openGraph ω).edist o x = r}

/-- The measure of a nonempty intrinsic sphere. The supremum of this quantity over
deterministic restrictions of the bond configuration is `subgraphOneArmProb`. -/
@[tag "8W1Q"]
def oneArmProb (μ : Measure (Config V)) (o : V) (r : ℕ) : ℝ≥0∞ :=
  μ {ω | (intrinsicSphere ω o r).Nonempty}

/-- The supremum of intrinsic one-arm probabilities over deterministic spanning subgraphs. -/
def subgraphOneArmProb (q : Sym2 V → unitInterval) (o : V) (r : ℕ) : ℝ≥0∞ :=
  ⨆ H : SimpleGraph V, law q {ω | (intrinsicSphere (ω ∩ H.edgeSet) o r).Nonempty}

@[simp] theorem mem_intrinsicBall {ω : Config V} {o x : V} {r : ℕ} :
    x ∈ intrinsicBall ω o r ↔ (openGraph ω).edist o x ≤ r :=
  Iff.rfl

@[simp] theorem mem_intrinsicSphere {ω : Config V} {o x : V} {r : ℕ} :
    x ∈ intrinsicSphere ω o r ↔ (openGraph ω).edist o x = r :=
  Iff.rfl

theorem oneArmProb_def (μ : Measure (Config V)) (o : V) (r : ℕ) :
    oneArmProb μ o r = μ {ω | (intrinsicSphere ω o r).Nonempty} :=
  rfl

theorem subgraphOneArmProb_def (q : Sym2 V → unitInterval) (o : V) (r : ℕ) :
    subgraphOneArmProb q o r =
      ⨆ H : SimpleGraph V, law q {ω | (intrinsicSphere (ω ∩ H.edgeSet) o r).Nonempty} :=
  rfl

theorem intrinsicSphere_subset_intrinsicBall (ω : Config V) (o : V) (r : ℕ) :
    intrinsicSphere ω o r ⊆ intrinsicBall ω o r :=
  fun _ hx => (mem_intrinsicSphere.mp hx).le

theorem intrinsicBall_mono (ω : Config V) (o : V) {r s : ℕ} (hrs : r ≤ s) :
    intrinsicBall ω o r ⊆ intrinsicBall ω o s :=
  fun _ hx => (mem_intrinsicBall.mp hx).trans (by exact_mod_cast hrs)

theorem intrinsicBall_mono_config {ω ω' : Config V} (h : ω ⊆ ω') (o : V) (r : ℕ) :
    intrinsicBall ω o r ⊆ intrinsicBall ω' o r :=
  fun _ hx => (SimpleGraph.edist_anti (openGraph_mono h)).trans (mem_intrinsicBall.mp hx)

theorem mem_intrinsicBall_zero (ω : Config V) (o : V) : o ∈ intrinsicBall ω o 0 := by
  simp [SimpleGraph.edist_self]

theorem oneArmProb_le_subgraphOneArmProb (q : Sym2 V → unitInterval) (o : V) (r : ℕ) :
    oneArmProb (law q) o r ≤ subgraphOneArmProb q o r := by
  have htop (ω : Config V) : openGraph (ω ∩ (⊤ : SimpleGraph V).edgeSet) = openGraph ω := by
    ext x y
    simp [openGraph_adj_iff, and_comm]
  unfold oneArmProb subgraphOneArmProb
  refine le_trans (le_of_eq ?_) (le_iSup (fun H : SimpleGraph V =>
    law q {ω | (intrinsicSphere (ω ∩ H.edgeSet) o r).Nonempty}) ⊤)
  simp only [intrinsicSphere, htop]

/-- Adding the missing edge of a three-vertex path empties its sphere at radius two. -/
theorem intrinsicSphere_path_three :
    let ω : Config (Fin 3) := {s(0, 1), s(1, 2)}
    (2 : Fin 3) ∈ intrinsicSphere ω 0 2 ∧
      intrinsicSphere (insert s(0, 2) ω) 0 2 = ∅ := by
  dsimp only
  constructor
  · rw [mem_intrinsicSphere]
    change _ = (2 : ℕ∞)
    rw [SimpleGraph.edist_eq_two_iff]
    refine ⟨by decide, ?_, ⟨1, ?_⟩⟩
    · simp [openGraph_adj_iff]
    · simp [SimpleGraph.mem_commonNeighbors, openGraph_adj_iff]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    fin_cases x <;>
      simp [mem_intrinsicSphere, SimpleGraph.edist_eq_two_iff, openGraph_adj_iff]

end PercLib.Percolation.Bond
