/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, prop:exchange: information against one alternative

[INC-P021, Proposition (prop:exchange)]. Let `N'(T)` be a size rule for every `T`. Let
`(ν, ν'), (ν̃, ν̃') ∈ Θ` and let `a` be a suboptimal arm of `ν` such that `ν̃_k = ν_k` and
`ν̃'_{k,i} = ν'_{k,i}` for every `k ≠ a` and every `i`, `m(ν̃_a) > μ⋆`, and `κ = KL(ν_a, ν̃_a)` and
`κ'_i = KL(ν'_{a,i}, ν̃'_{a,i})` are finite. Consider a learner whose regret exponent at the single
instance `(ν̃, ν̃')` is at most `b̃ ∈ [0, 1]`. Then, for every `γ > 0`,
`ℙ(κ N_a(T) + ∑_i κ'_i N'_{a,i}(T) ≤ (1 - b̃ - γ) log T) → 0`.

Form: that of `Incognita.Statements.P021.lower_bound`. `(ν̃, ν̃')` is `(νt, νt')`, and `b̃` is `b`.
The divergences are finite, so `toReal` loses nothing. The learner is not assumed to be in a class
`𝒞(β, N')`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Proposition `prop:exchange`] **Information against one alternative**: a learner whose
regret exponent is at most `b` at an alternative where `a` is the best arm gathers, from the pulls
of `a` and from its sources, the information `(1 - b - γ) log T` against this alternative, with
probability tending to `1`. -/
theorem one_alternative {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α} {ν νt : Kernel α ℝ}
    {ν' νt' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    (hνt : (νt, νt') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hoff : ∀ k, k ≠ a → νt k = ν k) (hoff' : ∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i))
    (hbest : bestMean ν < (νt a)[id]) (hκ : klDiv (ν a) (νt a) < ∞)
    (hκ' : ∀ i, klDiv (ν' (a, i)) (νt' (a, i)) < ∞) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hπ : regretExponent νt' ρ νt π ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
          ∑ i, (klDiv (ν' (a, i)) (νt' (a, i))).toReal * sourceCount (a, i) x.1 ≤
        (1 - b - γ) * Real.log T}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P021
