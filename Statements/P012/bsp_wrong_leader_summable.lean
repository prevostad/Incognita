/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-leader`: the batches with a wrong leader are summable

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-leader`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio
limit `x`, and `θ ∈ Θ`. Under `BSP(ε)`, `∑_{j ≥ 1} B_{j+1} P_θ(ĉ_j ≠ a⋆(θ)) < ∞`.

Differences of form with the paper: those common to the frozen statements of P012 about `BSP`,
listed in the docstring of `Incognita.Statements.P012.bsp_batch_bounds`. The sum over `j ≥ 1` is a
sum over `j : ℕ` with `j + 1` in place of `j`, "`< ∞`" is `Summable` (the terms are non-negative),
and the probability is the real number `Measure.real`. -/
theorem Incognita.Statements.P012.bsp_wrong_leader_summable {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) *
      (Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
          (Learning.Environment.bandit θ)).real
        {τ | Incognita.BatchedBandits.BSP.leader e g (j + 1)
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (j + 1)) τ) ≠
            Bandits.bestArm θ} := by
  sorry
