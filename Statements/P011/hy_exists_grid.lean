/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Profile

/-! # P011, `cor:hy`: HY is above the trivial level on some grid extending any prefix

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Corollary `cor:hy`, strict inequality] Let `x ∈ (1, ∞)`, `ν ∈ 𝒫`, `a` a sub-optimal
arm of `ν`, and let `π` be HY with its default parameters, run on each grid. Then for every prefix
`p` there is an eventually exact grid `g ∈ 𝒢_x` that extends `p` on which
`liminf_(t → ∞) E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, instances, `𝒦_inf`, rounds, the encoding of `liminf u > L`), those of
`Incognita.Statements.P011.main_exists_grid` (prefixes, `Grid.Extends`,
`Grid.IsEventuallyExact`), and HY with its default parameters on the grid `g` is
`Incognita.BatchedBandits.hy 1 2 g`, as in `Incognita.Statements.P011.hy_levels` (`[Nonempty α]`,
implied by `hK`, is needed to define it). -/
theorem Incognita.Statements.P011.hy_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α] {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t := by
  sorry
