/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-act`(i): the translations of the limit game

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-act`(i)] For `c ∈ ℝ` and a limit policy `Q`: `𝒯_c Q` is a limit
policy and `r(𝒯_c Q, h) = r(Q, h - c𝟙)` for every `h`; `𝒯_a 𝒯_c Q = 𝒯_{a+c} Q` and `𝒯_0 Q = Q`,
so `𝒯_c` is a bijection of `𝒲`; `𝒯_c` is linear (it commutes with convex combinations and with the
mixtures `∫ Q_θ λ(dθ)` of (iv)) and weakly continuous on `𝒲`; and `c ↦ 𝒯_c Q(A)` is Borel for
every Borel `A ⊆ Ω`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ` and `h - c𝟙` is `h - fun _ ↦ c`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`), `𝒲` is the set of
  them; `r(Q, h)` is `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`. `𝒯_c Q` is
  `LimitGame.translate α c Q`, the image by `Φ_c(x, a) = (x + c a, a)` of `ℓ_{-c𝟙} · Q`, as in the
  lemma's setting; it is defined for every measure, and the claims are made on `𝒲`, as in the
  paper.
* "`𝒯_c` is a bijection of `𝒲`" is `Set.BijOn (translate α c) 𝒲 𝒲`.
* Linearity: for limit policies `Q, Q'` and `λ ∈ [0, 1]`,
  `𝒯_c (λ Q + (1 - λ) Q') = λ 𝒯_c Q + (1 - λ) 𝒯_c Q'` (weights in `ℝ≥0∞`); for a family
  `(Q_θ)_{θ ∈ Θ}` of limit policies with `θ ↦ Q_θ(A)` measurable for every Borel `A`, and a
  probability `λ` on `Θ`, `𝒯_c ∫ Q_θ λ(dθ) = ∫ 𝒯_c Q_θ λ(dθ)`. The mixture `∫ Q_θ λ(dθ)` is
  Mathlib's `Measure.bind λ Q`, whose value on a Borel set `A` is `∫ Q_θ(A) λ(dθ)`.
* Weak continuity on `𝒲`: for limit policies `Q_n → Q` in `ProbabilityMeasure (Omega α)` (the
  weak topology, Section `sec:app-g-setting`), `∫ φ d(𝒯_c Q_n) → ∫ φ d(𝒯_c Q)` for every bounded
  continuous `φ`. It is stated along sequences, which suffice since `𝒫(Ω)` is metrizable (Section
  `sec:app-g-setting`), and by the integrals of the test functions, since `𝒯_c` is a map of
  measures (it maps `𝒲` to probability measures by its first claim). -/
theorem Incognita.Statements.P001.act_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] (c : ℝ) :
    (∀ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.translate α c Q) ∧
        (∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.translate α c Q) h =
          Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c)) ∧
        (∀ a : ℝ, Incognita.StochasticBandits.LimitGame.translate α a
            (Incognita.StochasticBandits.LimitGame.translate α c Q) =
          Incognita.StochasticBandits.LimitGame.translate α (a + c) Q) ∧
        Incognita.StochasticBandits.LimitGame.translate α 0 Q = Q ∧
        ∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
          Measurable fun c' : ℝ ↦ Incognita.StochasticBandits.LimitGame.translate α c' Q A) ∧
    Set.BijOn (Incognita.StochasticBandits.LimitGame.translate α c)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q}
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q} ∧
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1,
        Incognita.StochasticBandits.LimitGame.translate α c
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') =
          ENNReal.ofReal l • Incognita.StochasticBandits.LimitGame.translate α c Q +
            ENNReal.ofReal (1 - l) • Incognita.StochasticBandits.LimitGame.translate α c Q') ∧
    (∀ {Θ : Type*} [MeasurableSpace Θ]
      (Qθ : Θ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
      (lam : MeasureTheory.Measure Θ), MeasureTheory.IsProbabilityMeasure lam →
      (∀ θ, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qθ θ)) →
      (∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
        Measurable fun θ ↦ Qθ θ A) →
      Incognita.StochasticBandits.LimitGame.translate α c (lam.bind Qθ) =
        lam.bind fun θ ↦ Incognita.StochasticBandits.LimitGame.translate α c (Qθ θ)) ∧
    ∀ (Qs : ℕ → MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α))
      (Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      (∀ n, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (Qs n : MeasureTheory.Measure _)) →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
      Filter.Tendsto Qs Filter.atTop (nhds Q) →
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Incognita.StochasticBandits.LimitGame.translate α c
            (Qs n : MeasureTheory.Measure _))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Incognita.StochasticBandits.LimitGame.translate α c
            (Q : MeasureTheory.Measure _)))) := by
  sorry
