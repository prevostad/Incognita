/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice
public import Incognita.TransferBandits.StructuredExamples
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `thm:price`(ii): no factor smaller than `Γ_{K-1}` -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:price`(ii)] Let `K ≥ 2` and `β < Γ_{K-1}`. There are a finite model
with `K` arms, Bernoulli laws and one source, a parameter `θ ∈ Θ_1`, deterministic sizes and
`s > 0` (the paper's `σ`) such that every consistent anytime learner satisfies
`limsup_{T → ∞, V_θ(c_T) ≥ s} E_θ[R_T] / (V_θ(c_T) log T) ≥ β`.

Form: the `K` arms are any type `α` with `K` elements. The model is `bernoulliSourceModel p q`, of
means `p` for the arms and `q` for the source, with a finite metric space of parameters; it
satisfies `ass:model`, which holds in the whole paper. The sizes are `n T`, `v T` is `V_θ(c_T)`,
and an anytime learner is one learner `π` for all the horizons. The upper limit along the horizons
with `v T ≥ s` supposes that there are infinitely many of them: this is the claim `∃ᶠ T`. The
ratio is in `[0, ∞]`. -/
theorem price_lower {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {β : ℝ≥0∞}
    (hβ : β < priceOfGoods (Fintype.card α - 1)) :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : Finite Θ) (p : Θ → α → I) (q : Θ → Unit → I) (θ : Θ)
      (n : ℕ → ℕ) (s : ℝ) (v : ℕ → ℝ≥0∞),
      (bernoulliSourceModel p q).HasContinuousDivergences ∧
      θ ∈ (bernoulliSourceModel p q).uniqueOptimal ∧ 0 < s ∧
      (∀ T, v T = (bernoulliSourceModel p q).value θ fun _ ↦ ENNReal.ofReal (n T / Real.log T)) ∧
      (∃ᶠ T in atTop, ENNReal.ofReal s ≤ v T) ∧
      ∀ π : PriorDataAlgorithm (Source Unit) α, (bernoulliSourceModel p q).IsConsistentLearner
          ((bernoulliSourceModel p q).sourcePrior fun T ↦ constSize fun _ ↦ n T) (fun _ ↦ π) →
        β ≤ limsup (fun T : ℕ ↦ ENNReal.ofReal
            (∫ x, onlineRegret ((bernoulliSourceModel p q).target θ) x.2 ∂(priorGame
              ((bernoulliSourceModel p q).sourcePrior (fun T ↦ constSize fun _ ↦ n T) T θ)
              ((bernoulliSourceModel p q).target θ) π T)) / (v T * ENNReal.ofReal (Real.log T)))
          (atTop ⊓ 𝓟 {T | ENNReal.ofReal s ≤ v T}) := by
  sorry

end Incognita.Statements.P018
