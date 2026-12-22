/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:main`(i): on a finite class, the lower bound `x C(θ)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:main`(i)] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`,
let `w` be a covering allocation and `ε > 0`. For every `x ∈ [1, ∞)`, every grid with ratio limit
`x` and every `θ ∈ Θ`, every learner batched on the grid and consistent at its batch ends on `Θ`
satisfies `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `C(θ)` is
`structuredConstant Θ θ ∈ ℝ≥0∞` and `x C(θ)` is `ENNReal.ofReal x * C(θ)`; the ratio is taken in
`ℝ≥0∞` through `ENNReal.ofReal`. The covering allocation `w : α → ℝ≥0` (`IsCovering Θ w`) and the
margin `ε > 0` of the theorem's preamble are kept as hypotheses, although item (i) does not use
them. -/
theorem Incognita.Statements.P012.regret_lower_finite {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (hfin : Θ.Finite) {w : α → NNReal} (hw : Incognita.BatchedBandits.IsCovering Θ w)
    {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop := by
  sorry
