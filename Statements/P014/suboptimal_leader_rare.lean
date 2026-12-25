/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:leader`: the leader is rarely wrong

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:leader`] In the setting of Assumption `ass:level`, for every `ℓ ≥ i₀ + 2`,
`P_ν(b_ℓ is sub-optimal) ≤ C₁ e^(-Δ_min h_{ℓ-1} / 12) t_{ℓ+1}^(-(1 + Δ_min / 6))`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* The paper's index `e` is `ℓ`, since `e` is the numbering of the arms. The leader `b_ℓ` is written
  as in `Incognita.Statements.P014.every_target_reached`, and `h_{ℓ-1} = lev (g.t (ℓ - 1))`.
* The probability is the real number `Measure.real`. The constant `C₁` of Definition `def:const` is
  `TwoAhead.leaderConst K m⋆ Δ_min`, with `Δ_min = minGap ν`. -/
theorem Incognita.Statements.P014.suboptimal_leader_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ℓ : ℕ} (hℓ : i₀ + 2 ≤ ℓ) :
    (trajMeasure (twoAhead e g lev U) (Environment.bandit ν)).real
        {ω | 0 < gap ν (TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω))} ≤
      TwoAhead.leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) *
        Real.exp (-(minGap ν * lev (g.t (ℓ - 1)) / 12)) *
        (g.t (ℓ + 1) : ℝ) ^ (-(1 + minGap ν / 6)) := by
  sorry
