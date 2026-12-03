/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-V`: Vitali under weak convergence

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-V`] Let `Θ` be a metric space, `f : Θ × Ω → ℝ` continuous,
`θ_n → θ` in `Θ`, and `Q_n → Q` weakly with `sup_n E_{Q_n}[f(θ_n, ·)²] < ∞`. Then
`E_Q[f(θ, ·)²] < ∞` and `E_{Q_n}[f(θ_n, ·)] → E_Q[f(θ, ·)]`.

Differences of form with the paper:

* `Ω` is the canonical space `LimitGame.Omega α` of Definition `def:alloc` (the pairs of
  continuous paths `[0, 1] → ℝ^α`, with the compact-open topology), for a type of arms `α` with
  `[Finite α] [Nontrivial α]` (`K ≥ 2`, the convention of the appendix); the probabilities on
  `Ω` are `ProbabilityMeasure (Omega α)`, whose topology is the weak convergence.
* The second moments are lower Lebesgue integrals of `ENNReal.ofReal (f ^ 2)`, in `[0, ∞]`: the
  paper's expectations of nonnegative variables; the first moments are Bochner integrals (the
  conclusion includes their finiteness). -/
theorem Incognita.Statements.P001.vitali_weak
    {α : Type*} [Finite α] [Nontrivial α] {Θ : Type*} [MetricSpace Θ]
    {f : Θ × Incognita.StochasticBandits.LimitGame.Omega α → ℝ} (hf : Continuous f)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Filter.Tendsto θs Filter.atTop (nhds θ))
    {Qs : ℕ → MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)}
    {Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Filter.Tendsto Qs Filter.atTop (nhds Q))
    (hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (f (θs n, ω) ^ 2) ∂(Qs n : MeasureTheory.Measure _)) <
      ⊤) :
    ∫⁻ ω, ENNReal.ofReal (f (θ, ω) ^ 2) ∂(Q : MeasureTheory.Measure _) < ⊤ ∧
      Filter.Tendsto (fun n ↦ ∫ ω, f (θs n, ω) ∂(Qs n : MeasureTheory.Measure _)) Filter.atTop
        (nhds (∫ ω, f (θ, ω) ∂(Q : MeasureTheory.Measure _))) := by
  sorry
