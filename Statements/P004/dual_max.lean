/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `lem:optimizer`(a): the dual function attains its maximum, `𝒦_inf(P, μ)`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:optimizer`(a)] Let `P ∈ 𝒮` and `m(P) < μ < 1`; let `λ_max = 1/(1-μ)`
and `L(λ) = E_P log (1 - λ (X - μ))` for `λ ∈ [0, λ_max]`. Then `L` is well defined with values
in `[-∞, ∞)`, finite on `[0, λ_max)`, concave, and continuous on `[0, λ_max]` as a map into
`[-∞, ∞)`; it attains its maximum, and `max L = 𝒦_inf(P, μ) ∈ (0, ∞)`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, `𝒦_inf(P, μ)` is LMLExplore's
  `dInf semiBoundedLaws P μ` in `ℝ≥0∞`, seen in `EReal` where it is compared with `L`.
* `L(λ)` is `dualObjective P μ λ` (Definition `def:rate`, the decision 6 of `blueprint.md`): in
  `EReal`, the lower integral of the positive part of `log (1 - λ (x - μ))` minus that of its
  negative part, the logarithm of `0` being `-∞`. "Well defined with values in `[-∞, ∞)`" is the
  finiteness of the integral of the positive part, which makes the difference well defined and
  not `+∞`; "finite on `[0, λ_max)`" is `L(λ) ≠ ⊥` there (with the first claim, `L(λ) ∈ ℝ`).
* Concavity is the inequality `t L(λ₁) + (1 - t) L(λ₂) ≤ L(t λ₁ + (1 - t) λ₂)` for
  `λ₁, λ₂ ∈ [0, λ_max]` and `t ∈ [0, 1]`, in `EReal` (with `0 · (-∞) = 0`, so that the cases
  `t ∈ {0, 1}` say nothing); continuity is `ContinuousOn` for the order topology of `EReal`.
* "Attains its maximum and `max L = 𝒦_inf(P, μ)`" is `IsGreatest` of the image of
  `[0, λ_max]`. -/
theorem Incognita.Statements.P004.dual_max {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) :
    (∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
        ∫⁻ x, ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ∂P < ⊤) ∧
      (∀ lam ∈ Set.Ico 0 (1 / (1 - μ)),
        Incognita.StochasticBandits.dualObjective P μ lam ≠ ⊥) ∧
      (∀ lam₁ ∈ Set.Icc 0 (1 / (1 - μ)), ∀ lam₂ ∈ Set.Icc 0 (1 / (1 - μ)),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (t : EReal) * Incognita.StochasticBandits.dualObjective P μ lam₁ +
              ((1 - t : ℝ) : EReal) * Incognita.StochasticBandits.dualObjective P μ lam₂ ≤
            Incognita.StochasticBandits.dualObjective P μ (t * lam₁ + (1 - t) * lam₂)) ∧
      ContinuousOn (Incognita.StochasticBandits.dualObjective P μ) (Set.Icc 0 (1 / (1 - μ))) ∧
      IsGreatest (Incognita.StochasticBandits.dualObjective P μ '' Set.Icc 0 (1 / (1 - μ)))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ : ENNReal) :
          EReal) ∧
      0 < LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ < ⊤ := by
  sorry
