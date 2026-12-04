/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # P001, `lem:g-act`(iv): mixtures of limit policies

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-act`(iv)] If `(Q_θ)_{θ ∈ Θ}` is a family of limit policies such that
`θ ↦ Q_θ(A)` is measurable for every Borel `A`, and `λ` is a probability on `Θ`, then
`Q̄ := ∫ Q_θ λ(dθ)` is a limit policy and `r(Q̄, h) = ∫ r(Q_θ, h) λ(dθ)` for every `h`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `Θ` is any measurable space (the paper's `Θ` carries the probability `λ`, so it is one).
* The mixture `∫ Q_θ λ(dθ)` is Mathlib's `Measure.bind λ Q`, whose value on a Borel set `A` is
  `∫ Q_θ(A) λ(dθ)` (the measurability hypothesis makes `θ ↦ Q_θ` a measurable map into the
  measures, so `bind` is not a junk value).
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`, and the integral of the risks is a
  lower Lebesgue integral. -/
theorem Incognita.Statements.P001.act_mixture
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Θ : Type*} [MeasurableSpace Θ]
    (Qθ : Θ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : ∀ θ, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qθ θ))
    (hmeas : ∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
      Measurable fun θ ↦ Qθ θ A)
    (lam : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure lam] :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (lam.bind Qθ) ∧
    ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α (lam.bind Qθ) h =
      ∫⁻ θ, Incognita.StochasticBandits.LimitGame.risk α (Qθ θ) h ∂lam := by
  sorry
