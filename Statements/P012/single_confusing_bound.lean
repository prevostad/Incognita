/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, after `thm:fluct`: the bound of `prop:lower`(i) for one confusing instance

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC9 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Interpretation" after it] Let `Θ ⊆ 𝒫` satisfy
Assumption `ass:class` (finite or not), take a grid with ratio limit `x ∈ [1, ∞)` and a learner
batched on it and consistent at its batch ends on `Θ`, and let `θ ∈ Θ`. Let `λ ∈ Λ(θ)` differ from
`θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. Then, for `λ` alone,
`liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x Δ_b(θ) / KL(θ_b, λ_b)`; and this bound is `x C(θ)` when `λ` is the
only confusing instance of `θ`.

Differences of form with the paper: the paper says that Proposition `prop:lower`(i) "gives the
bound `x Δ_b(θ) / KL(θ_b, λ_b)`" without writing of what; it is the bound on the quantity of Theorem
`thm:fluct`, `R_θ(t_ℓ) / log t_ℓ`, with a `liminf`, as in Proposition `prop:lower`. The theorem
takes `x > 1`; the proposition, and this statement, take `x ≥ 1`. The hypotheses on `λ` and `b`, the
regret and the quotients in `ℝ≥0∞` are written as in
`Incognita.Statements.P012.regret_limsup_bhattacharyya`. "The only confusing instance" is
`confusing Θ θ = {λ}`, a hypothesis of the last claim only. That the bound of the theorem is
strictly above this one when `θ_b` and `λ_b` are mutually absolutely continuous is
`Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv`. -/
theorem Incognita.Statements.P012.single_confusing_bound {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) ≤
      Filter.liminf (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ c, Bandits.gap θ c *
            ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    (Incognita.BatchedBandits.confusing Θ θ = {l} →
      ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) =
        ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ) := by
  sorry
