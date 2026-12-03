/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-min`(ii): the Bayes risk of a prior

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-min`(ii)] For a Borel probability `Π` on `ℝ^K`,
`Q ↦ ∫ r(Q, h) Π(dh) ∈ [0, ∞]` is affine and lower semicontinuous on `𝒲`; if
`∫ ‖h‖_sp Π(dh) < ∞` (`‖h‖_sp = max_k h_k - min_k h_k`), it is finite and continuous.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`, `max_k h_k` is `⨆ k, h k` and `min_k h_k`
  is `⨅ k, h k`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`; the integrals are lower Lebesgue
  integrals, in `[0, ∞]`, and `∫ ‖h‖_sp Π(dh) < ∞` is `∫⁻ ofReal (max h - min h) ∂Π < ⊤`.
* Affine: `λ Q + (1 - λ) Q'` (weights in `ℝ≥0∞`, `λ ∈ [0, 1]`) has the Bayes risk
  `λ ∫ r(Q, h) Π(dh) + (1 - λ) ∫ r(Q', h) Π(dh)`. The topology on `𝒲` is the weak topology of
  `ProbabilityMeasure (Omega α)` (Section `sec:app-g-setting`), restricted to the limit
  policies. Finiteness is `≠ ⊤`. -/
theorem Incognita.Statements.P001.bayesRisk_semicontinuous
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior] :
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') h ∂prior =
          ENNReal.ofReal l * ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q h ∂prior +
            ENNReal.ofReal (1 - l) *
              ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q' h ∂prior) ∧
    LowerSemicontinuousOn
      (fun Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ↦
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
          ∂prior)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} ∧
    ((∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior) < ⊤ →
      (∀ Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        (∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
          ∂prior) ≠ ⊤) ∧
      ContinuousOn
        (fun Q : MeasureTheory.ProbabilityMeasure
            (Incognita.StochasticBandits.LimitGame.Omega α) ↦
          ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
            ∂prior)
        {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Q : MeasureTheory.Measure _)}) := by
  sorry
