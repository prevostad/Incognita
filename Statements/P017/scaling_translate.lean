/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P017, `lem:scaling`(iii): the change of unit is continuous and exchanges the translations -/

@[expose] public section

/-- [INC-P017, Lemma `lem:scaling`(iii)] Let `t ∈ (0, 1]`. On `𝒲`, the map `Q ↦ Q^{[t]}` is weakly
continuous, and `(𝒯_c Q)^{[t]} = 𝒯_{c√t} Q^{[t]}` for every `c ∈ ℝ`. If `𝒯_c Q = Q`, then
`E_Q[ℓ_{g + c𝟙}(t) ψ] = E_Q[ℓ_g(t) ψ ∘ Φ_c]` for every `g ∈ ℝ^K` and every `𝓕_t`-measurable `ψ ≥ 0`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ` and `g + c𝟙` is `g + fun _ ↦ c`.
* `𝒲` is `LimitGame.IsLimitPolicy α` (Definition `def:limit`), `Q^{[t]}` is `rescaleUnit α t Q`
  (Definition `def:rescaled`), `𝒯_c Q` and `Φ_c` are P001's `LimitGame.translate α c Q` and
  `LimitGame.shiftMap α c` (Definition `def:translation`).
* Weak continuity: the map between the spaces `ProbabilityMeasure (Omega α)`, with the weak
  topology, that sends `Q` to `Q^{[t]}` is continuous on `𝒲`. It is given by its values, since
  `rescaleUnit` takes and gives a `Measure`.
* `ψ` has values in `[0, ∞]`, so it includes the nonnegative real functions of the paper, and the
  expectations are lower Lebesgue integrals. "`𝓕_t`-measurable" is
  `Measurable[LimitGame.filtration α t]`. -/
theorem Incognita.Statements.P017.scaling_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {t : unitInterval} (ht : 0 < t) :
    (∃ R : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) →
        MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
      (∀ Q, (R Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) =
        Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
      ContinuousOn R {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))}) ∧
    ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) (c : ℝ),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.rescaleUnit α t
          (Incognita.StochasticBandits.LimitGame.translate α c Q) =
        Incognita.StochasticBandits.LimitGame.translate α (c * Real.sqrt (t : ℝ))
          (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
      (Incognita.StochasticBandits.LimitGame.translate α c Q = Q →
        ∀ (g : α → ℝ) (ψ : Incognita.StochasticBandits.LimitGame.Omega α → ENNReal),
          @Measurable _ _ (Incognita.StochasticBandits.LimitGame.filtration α t) _ ψ →
          ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt
              (g + fun _ ↦ c) t ω) * ψ ω ∂Q =
            ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt g t ω) *
              ψ (Incognita.StochasticBandits.LimitGame.shiftMap α c ω) ∂Q) := by
  sorry
