/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Profile

/-! # P011, `thm:main`: (iii), the trivial level of the regret is not attained on every grid

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Theorem `thm:main`(iii), item (ii) for the regret] Let `x ∈ (1, ∞)`, let
`π = (π^g)_g` be a learner of `𝓜_0`, let `ν ∈ 𝒫` and let `a` be a sub-optimal arm of `ν`. Assume
that, for every grid `g ∈ 𝒢_x`, (H1) `π^g` is consistent at the batch ends of `g`, and (H2) holds
for every sub-optimal arm `c` of `ν`. Then, for every prefix `p`, there is an eventually exact grid
`g ∈ 𝒢_x` that extends `p` such that `liminf_(t → ∞) R_(ν, π^g)(t) / log t > x S(ν)`, where
`S(ν) = ∑_(c : Δ_c > 0) Δ_c / 𝒦_inf(ν_c, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, consistency, instances, `𝒦_inf`,
rounds, the encodings of `liminf`, `limsup` and (H2)), those of
`Incognita.Statements.P011.main_exists_grid` (prefixes, `Grid.Extends`,
`Grid.IsEventuallyExact`), and those of `Incognita.Statements.P011.main_regret_lower` (the regret
as `∑_c Δ_c E_ν[N_c(t)]`, `S(ν)`, (H2) for every sub-optimal arm, which contains (H2) for `a`). -/
theorem Incognita.Statements.P011.main_regret_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) → ∀ c : α, 0 < Bandits.gap ν c →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c' > x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
            Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
              (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  sorry
