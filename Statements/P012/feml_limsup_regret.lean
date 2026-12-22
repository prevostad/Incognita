/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `thm:upper`(ii), `thm:main`(ii): the regret of `FEML(w, ε)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:upper`(ii), bound on the regret; Theorem `thm:main`(ii), bound on the
regret] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`, let `w` be a covering allocation
and `ε > 0`. On every grid with ratio limit `x ∈ [1, ∞)`, for every `θ ∈ Θ`, `FEML(w, ε)` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x c_w(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. The cost
`c_w(θ)` is `allocationCost w θ`. The arm `b` of the preamble of `thm:upper` does not occur in this
claim. -/
theorem Incognita.Statements.P012.feml_limsup_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop ≤
      ENNReal.ofReal ((1 + ε) * x * Incognita.BatchedBandits.allocationCost w θ) := by
  sorry
