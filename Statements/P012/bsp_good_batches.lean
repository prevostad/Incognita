/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-good`: good batches are certified and accurate

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-good`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio
limit `x`, and a regular instance `θ ∈ Θ` with `a = a⋆(θ)` and `η⋆ = η_σ(μ(θ), a, 0)`. Let
`δ_1 > 0` with `δ_1 ≤ (ε/20) η⋆_b` for every `b ≠ a` with `η⋆_b > 0` if `Λ(θ) ≠ ∅`, and `δ_1 = 0`
if `Λ(θ) = ∅`. Under `BSP(ε)`, let `𝒢_j` be the event that `ĉ_j = a`, `ĉ_j` is certified at `t_j`,
and `η̂_{j,b} ≤ η⋆_b + δ_1` for every `b ≠ a`. There is `ℓ_2 ≥ 3` such that
`∑_{j ≥ ℓ_2} (K + U_{j+1}) P_θ(ĉ_j = a, 𝒢_jᶜ) < ∞`.

Differences of form with the paper: those common to the frozen statements of P012 about `BSP`,
listed in the docstring of `Incognita.Statements.P012.bsp_batch_bounds`. `Λ(θ)` is `confusing Θ θ`,
a regular instance is `IsRegularIn Θ θ`, `η_σ` is `BSP.allocation` and `𝒢_j` is `BSP.IsGood` at the
history of the rounds `< t j`. The sum over `j ≥ ℓ_2` is a sum over `j : ℕ` with `ℓ_2 + j` in place
of `j`, "`< ∞`" is `Summable` (the terms are non-negative), and the probability is
`Measure.real`. -/
theorem Incognita.Statements.P012.bsp_good_batches {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ
      (Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
      (Incognita.BatchedBandits.meanVec θ) (Bandits.bestArm θ) 0) {δ₁ : ℝ}
    (hδ : (Incognita.BatchedBandits.confusing Θ θ).Nonempty →
      0 < δ₁ ∧ ∀ b, b ≠ Bandits.bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : Incognita.BatchedBandits.confusing Θ θ = ∅ → δ₁ = 0) :
    ∃ ℓ₂ : ℕ, 3 ≤ ℓ₂ ∧ Summable fun j : ℕ ↦
      (Fintype.card α + g.netSize 2 (ℓ₂ + j + 1) : ℝ) *
        (Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
          (Learning.Environment.bandit θ)).real
          {τ | Incognita.BatchedBandits.BSP.leader e g (ℓ₂ + j)
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (ℓ₂ + j)) τ) =
              Bandits.bestArm θ ∧
            ¬ Incognita.BatchedBandits.BSP.IsGood Θ e ε g θ δ₁ (ℓ₂ + j)
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (ℓ₂ + j)) τ)} := by
  sorry
