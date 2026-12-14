/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.Instances

/-! # P011, `cor:hy`: the learner HY is in 𝓜_0, between the two levels on every grid

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Corollary `cor:hy`, membership and levels on every grid] Let `x ∈ (1, ∞)`, `ν ∈ 𝒫`,
`a` a sub-optimal arm of `ν`, and let `π` be HY with its default parameters [INC-P000, Definition
`def:hy`], run on each grid. Then `π ∈ 𝓜_0` and, for every grid `g ∈ 𝒢_x`,
`x / 𝒦_inf(ν_a, m⋆) ≤ liminf_t E_ν[N_a(t)] / log t ≤ limsup_t E_ν[N_a(t)] / log t
  = x² / 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, instances, `𝒦_inf`, rounds, the
encodings of `liminf` and `limsup`), and:
* HY with its default parameters, run on the grid `g`, is `Incognita.BatchedBandits.hy 1 2 g`:
  `HY(w₀, β, ω^dy, ϑ, γ)` with `w₀ = 1`, `β = 2` and the default `ω^dy`, `ϑ`, `γ` (`Grid.hyOmega`,
  `Grid.hyTheta`, `Grid.hyGamma`), as in [INC-P000] (`Incognita.Statements.P000.hy_infoModel_zero`).
  `[Nonempty α]` (implied by `hK`) is needed to define it.
* The middle inequality `liminf ≤ limsup` holds for every real sequence and is not written; the
  statement is the first inequality (`liminf ≥ x / 𝒦_inf`) and the equality of the `limsup`, as
  `limsup ≤ x² / 𝒦_inf` and `limsup ≥ x² / 𝒦_inf`.
* The strict inequality on some eventually exact grid extending any prefix is the other frozen
  statement of this corollary, `Incognita.Statements.P011.hy_exists_grid`. -/
theorem Incognita.Statements.P011.hy_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α] {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
      (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
        (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
    ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        (∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t) ∧
        (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t < c) ∧
        (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∃ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t) := by
  sorry
