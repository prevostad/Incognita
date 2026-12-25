/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:dichotomy`(i): the price of the second batch ahead

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:dichotomy`(i)] Let `g` be any grid, `π` a learner batched on `g` and
consistent at its batch ends, `ν ∈ 𝒫` and `a` a sub-optimal arm. For every infinite set `J` of
positive integers such that `E_ν[N_a(t_{ℓ+1})] = O(log t_{ℓ+2})` as `ℓ → ∞` in `J`,
`liminf_{ℓ → ∞, ℓ ∈ J} E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. "As `ℓ → ∞` in `J`" is written as there. -/
theorem Incognita.Statements.P014.dichotomy_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {J : Set ℕ} (hJ : J.Infinite) (hJ1 : ∀ ℓ ∈ J, 1 ≤ ℓ)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J →
      ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t (ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ J →
        c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  sorry
