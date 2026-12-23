/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-continuity`: the allocation is continuous at a regular instance

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-continuity`] Let `θ ∈ Θ ⊆ Θ_B` be regular, `a = a⋆(θ)`, `m = μ(θ)`,
`Δ = min_{b ≠ a} (m_a - m_b)`, `η⋆ = η_σ(m, a, 0)` and
`d_0 = min(Δ/4, min_b m_b/2, min_b (1 - m_b)/2)`. Then `Δ > 0`, `d_0 > 0`, and:
(i) if `Λ(θ) = ∅`, there is `δ_0 ∈ (0, d_0)` such that `Λ_ρ(ϑ, a) = ∅` and `η_σ(ϑ, a, ρ) = 0`
whenever `max_b |ϑ_b - m_b| ≤ δ_0` and `ρ ∈ [0, δ_0]`;
(ii) for every `γ ∈ (0, 1)`, there is `δ_0 ∈ (0, d_0)` such that, for `ϑ ∈ (0, 1)^α` with
`max_b |ϑ_b - m_b| ≤ δ_0` and `ρ ∈ [0, δ_0]`,
`inf_{λ ∈ Λ_ρ(ϑ, a)} ∑_{b ≠ a} η⋆_b kl(ϑ_b, m_b(λ)) ≥ 1 - γ`;
(iii) for every `δ_1 > 0`, there is `δ_0 ∈ (0, d_0)` such that, for such `ϑ` and `ρ` with moreover
`|ϑ_a - m_a| ≤ ρ/2`, `|η_{σ,b}(ϑ, a, ρ) - η⋆_b| ≤ δ_1` for every `b ≠ a`.

Differences of form with the paper: those common to the statements on the strictly convex
allocation, listed in the docstring of `Incognita.Statements.P012.bsp_allocation_unique`;
`ε ∈ (0, 1)` and `σ` are those of the subsection of the paper. A regular instance is
`IsRegularIn Θ θ`. The maxima over the arms are bounds for every arm, the minima are infima over
finite non-empty types, and the infimum of (ii) is in `ℝ≥0∞` (`inf ∅ = ∞`). -/
theorem Incognita.Statements.P012.bsp_allocation_continuity {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) (hr : Incognita.BatchedBandits.IsRegularIn Θ θ)
    {a : α} (ha : a = Bandits.bestArm θ) {m : α → ℝ} (hm : m = Incognita.BatchedBandits.meanVec θ)
    {Δ : ℝ} (hΔ : Δ = ⨅ b : {b // b ≠ a}, (m a - m b)) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ σ m a 0) {d₀ : ℝ}
    (hd₀ : d₀ = min (Δ / 4) (min (⨅ b, m b / 2) (⨅ b, (1 - m b) / 2))) :
    (0 < Δ ∧ 0 < d₀) ∧
      (Incognita.BatchedBandits.confusing Θ θ = ∅ → ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ = ∅ ∧
            Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ = 0) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          ENNReal.ofReal (1 - γ) ≤ ⨅ l ∈ Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ,
            ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (η b) *
              LMLExplore.klBer (v b) (Incognita.BatchedBandits.meanVec l b)) ∧
      ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          |v a - m a| ≤ 1 / 2 * ρ →
            ∀ b, b ≠ a → |Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ b - η b| ≤ δ₁ := by
  sorry
