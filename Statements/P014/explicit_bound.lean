/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `thm:explicit`: the explicit bound at every round

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:explicit`] Let `ν ∈ 𝒫`, `X ≥ 1` and `i₀ ≥ 1`, and let the levels `lev`
and the nets `U` of `TwoAhead` fit the grid `g` from rank `i₀` (Assumption `ass:level`). Then, for
every sub-optimal arm `a` and every round `t ≥ t_1`,
`E_ν[N_a(t)] ≤ lev_t / 𝒦_a + 2 X^(1/3) lev_t^(2/3) / 𝒦_a + t_{i₀+3} + 𝓡(ν, a, X)`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting of `TwoAhead`, common to the frozen statements on this algorithm:
* The algorithm is `twoAhead e g lev U`, for any levels and nets that satisfy the conditions of
  Definition `def:algo` (`TwoAhead.IsInput g lev U`). The numbering `e` of the arms is the fixed
  order of this definition; the claim holds for each of them. `[Nonempty α]` is implied by `hK`.
* Assumption `ass:level` is `hν`, a sub-optimal arm, `hX`, `hi₀` and `hfit`: the conditions
  (C1)-(C4) are `TwoAhead.LevelFits g lev U (minGap ν) X i₀`, with `minGap ν` the smallest positive
  gap.
* `t` is the paper's round, numbered from `1`: `N_a(t)` counts the pulls of the paper's rounds
  `1, …, t`, the Lean rounds `< t`, so that it is `pullCount IT.action a t`; `lev_t = lev t`.

The remainder `𝓡(ν, a, X)` of Definition `def:const` is `TwoAhead.instanceRemainder ν a X`. -/
theorem Incognita.Statements.P014.explicit_bound {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {t : ℕ} (ht : g.t 1 ≤ t) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)) ≤
      lev t / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        g.t (i₀ + 3) + TwoAhead.instanceRemainder ν a X := by
  sorry
