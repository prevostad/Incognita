/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # P001, `lem:g-avg`: Hunt–Stein averaging over translations

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-avg`] Let `Q` be a limit policy, `V := sup_h r(Q, h) ∈ [0, ∞]` and,
for `C > 0`, `Q̄_C := (2C)⁻¹ ∫_{-C}^{C} 𝒯_c Q dc`. Then `Q̄_C` is a limit policy and
`r(Q̄_C, h) = (2C)⁻¹ ∫_{-C}^{C} r(Q, h - c𝟙) dc ≤ V`. Moreover `(Q̄_C)_{C > 0}` has weak limit
points as `C → ∞`, and every such limit point `Q̄` satisfies `𝒯_a Q̄ = Q̄` for every `a ∈ ℝ` and
`sup_h r(Q̄, h) ≤ V`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ` and `h - c𝟙` is `h - fun _ ↦ c`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`; `𝒯_c Q` is
  `LimitGame.translate α c Q` (Lemma `lem:g-act`).
* The average `Q̄_C` is any family `Qb` with
  `Qb C = (2C)⁻¹ • Measure.bind (Lebesgue on [-C, C]) (c ↦ 𝒯_c Q)` for every `C` (it exists: this
  is its definition), Mathlib's `bind` giving `Q̄_C(A) = (2C)⁻¹ ∫_{-C}^{C} 𝒯_c Q(A) dc` for a Borel
  `A`; the factor `(2C)⁻¹` is `ENNReal.ofReal (1 / (2 * C))`. The integral of the risks is a lower
  Lebesgue integral on `[-C, C]`.
* Weak limit points as `C → ∞`, in `𝒫(Ω)`, which is metrizable (Section `sec:app-g-setting`), are
  the limits of the sequences `Q̄_{C_n}` with `C_n → ∞`: they exist (a sequence `C_n → ∞` and a
  probability `Q̄` with `Q̄_{C_n} → Q̄`), and the claims hold for every such limit. Weak convergence
  of the measures `Q̄_{C_n}` to `Q̄ : ProbabilityMeasure (Omega α)` is the convergence of the
  integrals of every bounded continuous function. -/
theorem Incognita.Statements.P001.huntStein_average
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (Qb : ℝ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQb : ∀ C : ℝ, Qb C = ENNReal.ofReal (1 / (2 * C)) •
      (MeasureTheory.volume.restrict (Set.Icc (-C) C)).bind
        fun c ↦ Incognita.StochasticBandits.LimitGame.translate α c Q) :
    (∀ C : ℝ, 0 < C →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qb C) ∧
      ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.risk α (Qb C) h =
          ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C,
            Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c) ∧
        ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C,
            Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c) ≤
          ⨆ h', Incognita.StochasticBandits.LimitGame.risk α Q h') ∧
    (∃ (Cs : ℕ → ℝ)
      (Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Filter.Tendsto Cs Filter.atTop Filter.atTop ∧
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Qb (Cs n))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Q' : MeasureTheory.Measure _)))) ∧
    ∀ (Cs : ℕ → ℝ)
      (Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Filter.Tendsto Cs Filter.atTop Filter.atTop →
      (∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Qb (Cs n))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Q' : MeasureTheory.Measure _)))) →
      (∀ a : ℝ, Incognita.StochasticBandits.LimitGame.translate α a
        (Q' : MeasureTheory.Measure _) = Q') ∧
      (⨆ h, Incognita.StochasticBandits.LimitGame.risk α (Q' : MeasureTheory.Measure _) h) ≤
        ⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h := by
  sorry
