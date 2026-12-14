/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai

/-! # P007, `lem:gl-reduction`: removing the optimal arm from the Graves–Lai problem

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:gl-reduction`] Let `E` be a class and `ν` an instance with a unique
optimal arm `a⋆`. Let `Alt₀(ν; E) := {ν' ∈ Alt(ν; E) : ν'_{a⋆} = ν_{a⋆}}` be the alternatives
that keep the law of the optimal arm. Then `C(ν; E)` equals the infimum, over finite nonnegative
weights `w ∈ [0, ∞)^{α \ {a⋆}}` satisfying `∑_{a ≠ a⋆} w_a KL(ν_a, ν'_a) ≥ 1` for every
`ν' ∈ Alt₀(ν; E)`, of `∑_{a ≠ a⋆} w_a Δ_a`.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` (for `Finset.univ.erase aStar`), and a measurable space so
  that instances are kernels `Kernel α ℝ`.
* A class is a set `E` of instances and each instance is a family of laws of `𝒫_1` (hypotheses
  `hE`, `hν`: probability measures with `Integrable id`).
* "Unique optimal arm `a⋆`" is `∀ a ≠ aStar, 0 < gap ν a`; `Alt(ν; E)` is `alt E ν` (which agrees
  with the paper's set under a unique optimal arm, `mem_alt_iff_of_unique`), and `Alt₀(ν; E)` is
  written inline as `ν' ∈ alt E ν` with `ν' aStar = ν aStar`.
* Finite weights `w ∈ [0, ∞)^{α \ {a⋆}}` are written as `w : α → NNReal` with sums over
  `Finset.univ.erase aStar`; the coordinate `w aStar` appears in neither the constraints nor the
  objective, so the infimum is identical. -/
theorem Incognita.Statements.P007.gravesLai_reduction {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] {E : Set (ProbabilityTheory.Kernel α ℝ)}
    (hE : ∀ ν' ∈ E, ∀ a, MeasureTheory.IsProbabilityMeasure (ν' a) ∧
      MeasureTheory.Integrable id (ν' a))
    {ν : ProbabilityTheory.Kernel α ℝ}
    (hν : ∀ a, MeasureTheory.IsProbabilityMeasure (ν a) ∧ MeasureTheory.Integrable id (ν a))
    {aStar : α} (haStar : ∀ a ≠ aStar, 0 < Bandits.gap ν a) :
    Incognita.StochasticBandits.gravesLai E ν =
      ⨅ w ∈ {w : α → NNReal | ∀ ν' ∈ Incognita.StochasticBandits.alt E ν, ν' aStar = ν aStar →
          1 ≤ ∑ a ∈ Finset.univ.erase aStar,
            (w a : ENNReal) * InformationTheory.klDiv (ν a) (ν' a)},
        ∑ a ∈ Finset.univ.erase aStar,
          (w a : ENNReal) * ENNReal.ofReal (Bandits.gap ν a) := by
  sorry
