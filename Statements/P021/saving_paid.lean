/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, prop:paid: a saving must be paid

[INC-P021, Proposition (prop:paid)]. Consider any learner, any source strategy, an instance
`(ν, ν')`, an arm `a`, a real `x ≥ 0` and a law `Q` on `[0, 1]` with `κ = KL(ν_a, Q) ∈ (0, ∞)`. Let
`ν̃` be `ν` with `ν_a` replaced by `Q`. If `liminf_T ℙ(N_a(T) ≤ x log T) > 0`, then
`liminf_T log Ẽ[T - N_a(T)] / log T ≥ 1 - x κ`, where `Ẽ` is the expectation under `(ν̃, ν')`.

Form: that of `Incognita.Statements.P021.lower_bound` for the game. `ν̃` is `νt`, and `Q = νt a`.
The source strategy is a sequence of measurable size maps, with no stopping property. As in the
paper, `μ⋆ < 1` is not assumed. The lower limit of probabilities is in `ℝ≥0∞`. The conclusion
is written without logarithm: for every `c < 1 - x κ`, `T^c ≤ Ẽ[T - N_a(T)]` for all large `T`. This
is the paper's lower limit with `log 0 = -∞`, while Lean has `log 0 = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Proposition `prop:paid`] **A saving must be paid**: a learner that pulls `a` at most
`x log T` times, with a probability bounded below, pulls the other arms at least `T^{1 - xκ - o(1)}`
times in expectation when the law of `a` is replaced by a law at the divergence `κ`. -/
theorem saving_paid {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : ∀ T, Measurable (ρ T))
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α} {ν νt : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × Fin M))
    (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞) {x : ℝ} (hx : 0 ≤ x)
    (hsave : 0 < liminf (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {y | (onlineCount a y.2 : ℝ) ≤ x * Real.log T}) atTop) {c : ℝ}
    (hc : c < 1 - x * (klDiv (ν a) (νt a)).toReal) :
    ∀ᶠ T : ℕ in atTop,
      (T : ℝ) ^ c ≤ ∫ y, ((T : ℝ) - onlineCount a y.2) ∂(sourceGame ν' ρ νt π T) := by
  sorry

end Incognita.Statements.P021
