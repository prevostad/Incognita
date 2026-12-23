/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `thm:struct-upper`(ii): the regret of `BSP(ε)` at a regular instance

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:struct-upper`(ii)] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, `x ∈ (1, ∞)` and a grid
with ratio limit `x`. For every regular instance `θ ∈ Θ`, under `BSP(ε)`,
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)`.

Differences of form with the paper: those listed in the docstring of
`Incognita.Statements.P012.bsp_infoModel_zero`; "regular" is `IsRegularIn Θ θ` (Definition
`def:regular`). The `limsup` and the product are in `ℝ≥0∞`, as `C(θ)`. -/
theorem Incognita.Statements.P012.bsp_limsup_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
        ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
            (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop ≤
      ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
