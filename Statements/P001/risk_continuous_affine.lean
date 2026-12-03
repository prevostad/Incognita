/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-cont`: the risk is bounded, continuous and affine

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-cont`] For limit policies `Q, Q'`, `h ∈ ℝ^K` and `λ ∈ [0, 1]`:
`0 ≤ r(Q, h) ≤ ‖h‖_sp := max_k h_k - min_k h_k`, the map `(Q, h) ↦ r(Q, h)` is continuous on
`𝒲 × ℝ^K`, and `r(λ Q + (1 - λ) Q', h) = λ r(Q, h) + (1 - λ) r(Q', h)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`, `max_k h_k` is `⨆ k, h k` and `min_k h_k`
  is `⨅ k, h k`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`, so `0 ≤ r` is automatic and the
  upper bound is `r(Q, h) ≤ ofReal (max h - min h)`.
* Continuity is for the weak topology on `ProbabilityMeasure (Omega α)` (the paper's topology of
  `𝒫(Ω)`) times the topology of `α → ℝ`, of the map into `[0, ∞]`, on the set of the pairs whose
  first component is a limit policy.
* The mixture `λ Q + (1 - λ) Q'` has its weights in `ℝ≥0∞`. -/
theorem Incognita.Statements.P001.risk_continuous_affine
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q → ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.risk α Q h ≤
          ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k)) ∧
    ContinuousOn
      (fun p : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ×
          (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.risk α (p.1 : MeasureTheory.Measure _) p.2)
      {p | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (p.1 : MeasureTheory.Measure _)} ∧
    ∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ (h : α → ℝ), ∀ l ∈ Set.Icc (0 : ℝ) 1,
        Incognita.StochasticBandits.LimitGame.risk α
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') h =
          ENNReal.ofReal l * Incognita.StochasticBandits.LimitGame.risk α Q h +
            ENNReal.ofReal (1 - l) * Incognita.StochasticBandits.LimitGame.risk α Q' h := by
  sorry
