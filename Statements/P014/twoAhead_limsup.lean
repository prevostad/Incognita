/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:asym`: asymptotic form of the explicit bound

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:asym`] Let `ν ∈ 𝒫` have a sub-optimal arm, and let Assumption `ass:level`
hold for `TwoAhead` on a grid, for some `X ≥ 1` and some `i₀`. For every sub-optimal arm `a` of `ν`,
`limsup_{t → ∞} 𝒦_a E_ν[N_a(t)] / lev_t ≤ 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`; `t → ∞` along all the rounds. -/
theorem Incognita.Statements.P014.twoAhead_limsup {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hfit : ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧ TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {a : α} (ha : 0 < gap ν a) :
    ∀ c > (1 : ℝ), ∀ᶠ t in atTop,
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
        (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν))) / lev t < c := by
  sorry
