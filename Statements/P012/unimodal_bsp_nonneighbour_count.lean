/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, after `cor:unimodal`: `BSP(ε)` pulls the non-neighbours `o(log t_ℓ)` times

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC4 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:unimodal`, the exploration of the non-neighbours in the text after it]
Let `ε ∈ (0, 1)`, `x ∈ (1, ∞)` and a grid with ratio limit `x`. Under `BSP(ε)` on the class `Θ_U` of
the unimodal Bernoulli instances of a graph `G`, for every `θ ∈ Θ_U` and every sub-optimal arm `b`
that is not a neighbour of `a⋆(θ)` in `G`, `E_θ[N_b(t_ℓ)] / log t_ℓ → 0`: the exploration of the
non-neighbours is sub-logarithmic.

Differences of form with the paper: those listed in the docstrings of
`Incognita.Statements.P012.bsp_infoModel_zero` (the learner) and
`Incognita.Statements.P012.unimodal_constants` (the class). The paper says "only sub-logarithmic
exploration on non-neighbours"; the exploration is the expected number of pulls at the batch ends,
as in the regret that the same sentence bounds. The optimal arm, which is not a neighbour of itself,
is excluded by `b ≠ bestArm θ`. The limit is a limit of real numbers. -/
theorem Incognita.Statements.P012.unimodal_bsp_nonneighbour_count {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {b : α} (hb : b ≠ Bandits.bestArm θ) (hbG : ¬ G.Adj (Bandits.bestArm θ) b) :
    Filter.Tendsto (fun ℓ : ℕ ↦
        (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
            (Learning.Environment.bandit θ))) / Real.log (g.t ℓ))
      Filter.atTop (nhds 0) := by
  sorry
