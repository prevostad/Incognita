/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, lem:opt-fast: the optimal arm with the bonus

[INC-P013, Lemma (lem:opt-fast)]. Let `ψ` be as in def:fast-schedule, `(M_t)_t` any nondecreasing
sequence of integers `M_t ≥ 1`, and let the learner be that of def:schedule run with `(M_t)_t` and
the rate `δ⁺_t = δ_t + (M_t + 1) ψ(M_t)`. Let `ε ∈ (0, 1]`, `η`, `θ`, `b₁ = η³/4`, `b₂ = 2θ³` as in
lem:opt-sched, `A = log (1/((1 - e^{-b₁})(1 - e^{-b₂})))` and
`C⋆ = sup_{m ≥ 1} exp ((m + 1)(A - ψ(m)))`. Then `C⋆ < ∞`; for every `t ≥ K` and every sequence of
source sizes, possibly random, `P(U_{i⋆}(t) < μ⋆ - ε) ≤ C⋆ e^{-δ_t}`; and, for every `T ≥ 3`,
`E 𝒜_T ≤ C⋆ (1 + log log T)`.

Form. The setting and the conventions are those of `Incognita.Statements.P013.refined_upper_bound`
and `Incognita.Statements.P013.optimal_arm_schedule`, without the arm `a`, which the lemma does not
use. `C⋆` is a supremum in `ℝ≥0∞` over `m + 1`, `m ∈ ℕ`. `P(U_{i⋆}(t) < μ⋆ - ε)` is computed in the
game of `t` rounds: the law of the first `t` rounds, which `U_{i⋆}(t)` reads, does not depend on the
horizon, for given sizes. The horizon is fixed in each bound, so that the sizes are one size map
`N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:opt-fast`] With the exploration bonus, on every nondecreasing sequence of
grids, `P(U_{i⋆}(t) < μ⋆ - ε) ≤ C⋆ e^{-δ_t}` for `t ≥ K` and `E 𝒜_T ≤ C⋆ (1 + log log T)` for
`T ≥ 3`, with `C⋆ < ∞`. -/
theorem optimal_arm_bonus {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {ψ : ℕ → ℝ} (hψ : IsBonus ψ) {M : ℕ → ℕ} (hM : MonotoneOn M (Set.Ici 1))
    (hM1 : ∀ t, 1 ≤ t → 1 ≤ M t) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {η θ A : ℝ}
    (hη : η = min 1 (L i - unitIpm 𝓕 (ν i) (ν' i))) (hθ : θ = min ε (η / 2))
    (hA : A = Real.log (1 / ((1 - Real.exp (-(η ^ 3 / 4))) * (1 - Real.exp (-(2 * θ ^ 3))))))
    {C : ℝ≥0∞} (hC : C = ⨆ m : ℕ, ENNReal.ofReal
      (Real.exp (((m + 1 : ℕ) + 1) * (A - ψ (m + 1))))) :
    C < ∞ ∧
    (∀ t : ℕ, Fintype.card α ≤ t → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) t
          {x | gridIndex 𝓕 L M (bonusRate ψ M) w t x i < ((bestMean ν - ε : ℝ) : EReal)}
        ∂(seedMeasure α) ≤ C * ENNReal.ofReal (Real.exp (-explorationRate t))) ∧
    ∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M (bonusRate ψ M) w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) T) ∂(seedMeasure α) ≤
      C * ENNReal.ofReal (1 + Real.log (Real.log T)) := by
  sorry

end Incognita.Statements.P013
