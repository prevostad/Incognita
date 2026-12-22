/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:fluct`: the last batch counts by its divergences to both instances

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:fluct`] Let `Θ` satisfy Assumption `ass:class`, take a grid with ratio
limit `x ∈ (1, ∞)` and a learner batched on it and consistent at its batch ends on `Θ`, let `θ ∈ Θ`,
`a = a⋆(θ)`, and assume that there is `c' < ∞` with `E_θ[N_b(t_ℓ)] ≤ c' log t_ℓ` for every `ℓ ≥ 1`
and every `b ≠ a`. Let `λ ∈ Λ(θ)` with `KL(θ_c, λ_c) < ∞` for every arm `c`, and let the tilt `λ⁰`
(laws on `[0, 1]`, `λ⁰_a = θ_a`) satisfy `KL(λ⁰_c, θ_c) < ∞` and `KL(λ⁰_c, λ_c) < ∞` for every arm
`c`. Then
`liminf_ℓ (1 / log t_{ℓ+1}) ∑_c (E_θ[N_c(t_{ℓ-1})] KL(θ_c, λ_c)
+ E_θ[M_{ℓ,c}] (KL(λ⁰_c, θ_c) + KL(λ⁰_c, λ_c))) ≥ 1`, with `M_{ℓ,c} = N_c(t_ℓ) - N_c(t_{ℓ-1})`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. The class, the
grid, the learner, `θ` and the tilt are those that the appendix fixes before the lemma (Definition
`def:tilted`). `Λ(θ)` is `confusing Θ θ`. `ℓ - 1` is the subtraction of `ℕ`: only `ℓ = 0` differs,
which does not matter for the `liminf`; `M_{ℓ,c}` is a difference of real numbers -/
theorem Incognita.Statements.P012.last_batch_both_instances {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {c' : ℝ}
    (hlog : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ Bandits.bestArm θ →
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)) ≤
        c' * Real.log (g.t ℓ))
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ)
    (hθl : ∀ c, InformationTheory.klDiv (θ c) (l c) ≠ ⊤)
    {l0 : ProbabilityTheory.Kernel α ℝ} (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (hl0θ : ∀ c, InformationTheory.klDiv (l0 c) (θ c) ≠ ⊤)
    (hl0l : ∀ c, InformationTheory.klDiv (l0 c) (l c) ≠ ⊤) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ c, (ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
            InformationTheory.klDiv (θ c) (l c) +
          ENNReal.ofReal (∫ ω, ((Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ) -
              Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
            (InformationTheory.klDiv (l0 c) (θ c) + InformationTheory.klDiv (l0 c) (l c)))) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  sorry
