/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `thm:upper`(i): the counts of `FEML(w, ε)` at the batch ends

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:upper`(i)] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`, let
`w` be a covering allocation and `ε > 0`. On every grid with ratio limit `x ∈ [1, ∞)`, for every
`θ ∈ Θ`, there is a constant `c`, which does not depend on `ℓ`, such that for every arm
`b ≠ a⋆(θ)` and every `ℓ ≥ 2`,
`E_θ[N_b(t_ℓ)] ≤ (1 + ε) w_b max_{2 ≤ i ≤ ℓ} x_i log t_i + c` under `FEML(w, ε)`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. The constant is
chosen after `Θ`, `w`, `ε`, `θ` and the grid, on which the paper says it depends, and before `b` and
`ℓ`. The maximum is `Finset.sup'` over the non-empty `Finset.Icc 2 ℓ`; `x_i` is `g.ratio i`. -/
theorem Incognita.Statements.P012.feml_count_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∃ c : ℝ, ∀ b, b ≠ Bandits.bestArm θ → ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
            (Learning.Environment.bandit θ)) ≤
        (1 + ε) * w b * (Finset.Icc 2 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ)
          (fun i ↦ g.ratio i * Real.log (g.t i)) + c := by
  sorry
