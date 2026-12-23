/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `lem:affine-regular`: regularity by affine rescaling

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:affine-regular`] Let `θ ∈ Θ ⊆ Θ_B`, `a = a⋆(θ)` and `m⋆ = m⋆(θ)`, which is
in `(0, 1)`. For `m' ∈ (0, 1)^α`, let `γ(m') = min(m⋆ / m'_a, (1 - m⋆) / (1 - m'_a))` and
`m̃_c(m') = m⋆ + γ(m') (m'_c - m'_a)`. Then `γ(m') ∈ (0, 1]`, `m̃(m') ∈ (0, 1)^α`,
`m̃_a(m') = m⋆`, and `m̃(m')` preserves every strict inequality between coordinates of `m'`,
hence has the same unique maximiser. If `(Ber(m̃_c(μ(λ))))_c ∈ Θ` for every `λ ∈ Θ` with
`a⋆(λ) ≠ a`, then `θ` is regular in `Θ`.

Differences of form with the paper: `a`, `m⋆`, `γ` and `m̃` are the variables `a`, `M`, `γ` and
`mt`, given by their defining equations. "The same unique maximiser" is: an arm above all the
others for `m'` is so for `m̃(m')`. The instance `(Ber(m̃_c))_c` is LMLExplore's
`bernoulliBandit p`, whose parameters `p : α → [0, 1]` are the numbers `m̃_c`: there is exactly
one such `p`, since `m̃ ∈ (0, 1)^α`. `μ(λ)` is `meanVec λ` and "regular" is `IsRegularIn Θ θ`. -/
theorem Incognita.Statements.P012.isRegularIn_of_affine_rescaling {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {a : α} (ha : a = Bandits.bestArm θ)
    {M : ℝ} (hM : M = ⨆ c, Incognita.BatchedBandits.meanVec θ c) {γ : (α → ℝ) → ℝ}
    (hγ : γ = fun m' ↦ min (M / m' a) ((1 - M) / (1 - m' a))) {mt : (α → ℝ) → α → ℝ}
    (hmt : mt = fun m' c ↦ M + γ m' * (m' c - m' a)) :
    M ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ m' : α → ℝ, (∀ c, m' c ∈ Set.Ioo (0 : ℝ) 1) →
      γ m' ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ c, mt m' c ∈ Set.Ioo (0 : ℝ) 1) ∧ mt m' a = M ∧
        (∀ b c, m' b < m' c → mt m' b < mt m' c) ∧
        ∀ c, (∀ b, b ≠ c → m' b < m' c) → ∀ b, b ≠ c → mt m' b < mt m' c) ∧
    ((∀ l ∈ Θ, Bandits.bestArm l ≠ a → ∀ p : α → unitInterval,
        (∀ c, (p c : ℝ) = mt (Incognita.BatchedBandits.meanVec l) c) →
          LMLExplore.Bandits.bernoulliBandit p ∈ Θ) →
      Incognita.BatchedBandits.IsRegularIn Θ θ) := by
  sorry
