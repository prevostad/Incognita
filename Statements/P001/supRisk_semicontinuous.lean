/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-min`(i): the worst-case risk on a set of instances

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-min`(i)] For a nonempty `H ⊆ ℝ^K`, `Q ↦ sup_{h ∈ H} r(Q, h)` is lower
semicontinuous on `𝒲`; if `H` is compact, then `sup_{h ∈ H} |r(Q_n, h) - r(Q, h)| → 0` whenever
`Q_n → Q` in `𝒲`, so this map is continuous and finite.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`. The topology on `𝒲` is the weak
  topology of `ProbabilityMeasure (Omega α)` (Section `sec:app-g-setting`), restricted to the
  limit policies (`LowerSemicontinuousOn`, `ContinuousOn`).
* The uniform convergence is that of the real numbers `(r(Q_n, h)).toReal` to `(r(Q, h)).toReal`
  on `H` (`TendstoUniformlyOn`); the risks are finite on a compact `H` (Lemma `lem:g-cont`, the
  frozen statement `risk_continuous_affine`), so this is the paper's
  `sup_{h ∈ H} |r(Q_n, h) - r(Q, h)| → 0`. Finiteness is `≠ ⊤`. -/
theorem Incognita.Statements.P001.supRisk_semicontinuous
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (hH : H.Nonempty) :
    LowerSemicontinuousOn
      (fun Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ↦
        ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} ∧
    (IsCompact H →
      (∀ (Qs : ℕ → MeasureTheory.ProbabilityMeasure
          (Incognita.StochasticBandits.LimitGame.Omega α))
        (Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
        (∀ n, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Qs n : MeasureTheory.Measure _)) →
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        Filter.Tendsto Qs Filter.atTop (nhds Q) →
        TendstoUniformlyOn
          (fun n h ↦ (Incognita.StochasticBandits.LimitGame.risk α
            (Qs n : MeasureTheory.Measure _) h).toReal)
          (fun h ↦ (Incognita.StochasticBandits.LimitGame.risk α
            (Q : MeasureTheory.Measure _) h).toReal) Filter.atTop H) ∧
      ContinuousOn
        (fun Q : MeasureTheory.ProbabilityMeasure
            (Incognita.StochasticBandits.LimitGame.Omega α) ↦
          ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h)
        {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Q : MeasureTheory.Measure _)} ∧
      ∀ Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        (⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α
          (Q : MeasureTheory.Measure _) h) ≠ ⊤) := by
  sorry
