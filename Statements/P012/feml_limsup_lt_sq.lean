/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `thm:main`(iii): on a finite class the factor `x²` fails

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:main`(iii), second claim] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption
`ass:class`, let `w` be a covering allocation and `ε > 0`. On every grid with ratio limit
`x ∈ [1, ∞)`, for every `θ ∈ Θ`, if `C(θ) > 0` and `x > (1 + ε) c_w(θ) / C(θ)`, then `FEML(w, ε)` is
consistent at the batch ends on `Θ` and `limsup_ℓ R_θ(t_ℓ) / log t_ℓ < x² C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. The
structured constant `C(θ)` is `structuredConstant Θ θ ∈ ℝ≥0∞`, and the condition on `x` and the
conclusion are written in `ℝ≥0∞`; `C(θ) ≤ c_w(θ) < ∞` by the first claim of (iii)
(`Incognita.Statements.P012.structuredConstant_le_allocationCost`), so the quotient is that of the
paper. -/
theorem Incognita.Statements.P012.feml_limsup_lt_sq {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hC : 0 < Incognita.BatchedBandits.structuredConstant Θ θ)
    (hxC : ENNReal.ofReal ((1 + ε) * Incognita.BatchedBandits.allocationCost w θ) /
      Incognita.BatchedBandits.structuredConstant Θ θ < ENNReal.ofReal x) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop <
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
