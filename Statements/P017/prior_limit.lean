/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # P017, `lem:prior`: the limit of the least favourable priors -/

@[expose] public section

/-- [INC-P017, Lemma `lem:prior`] Under Assumption `ass:good` there are finitely supported
exchangeable probabilities `ρ^n` on `S = {g | ∑_k g_k = 0}`, `n ≥ 1`, with `b(ρ^n) ≥ V_K - 1/n`,
and a measure `ρ` on `S`, such that `∫ f dρ^n → ∫ f dρ` for every continuous `f` that tends to `0`
at infinity. The measure `ρ` is exchangeable, its mass is at most `1`, and `ρ({g : g_i ≠ g_k}) > 0`
for all `i ≠ k` (`(eq:nondeg)`).

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Of Assumption `ass:good`, only `V_K > V_{K-1}` is assumed (`V_{K-1}` is the value for the arms
  `Fin (|α| - 1)`; for `K = 2` there is one arm, whose value is `0`, the paper's `V_1`). The other
  part, a policy `Q` that is good at all times, is neither in the conclusion nor in the paper's
  proof, and Theorem `thm:strict` shows that there is none: with it, the statement would have no
  instance.
* `V_K` is `LimitGame.value α`, "exchangeable on `S`" is `LimitGame.IsExchangeablePrior`, and `b`
  is `LimitGame.invariantBayesValue α` (Definition `def:bayes`), in `[0, ∞]`. "Finitely supported"
  is: the complement of some finite set has measure `0`.
* The sequence starts at `0`: Lean's `ρs n` is the paper's `ρ^{n+1}`. `b(ρ^n) ≥ V_K - 1/n` is
  written `V_K ≤ b(ρ^n) + 1/n`.
* A measure on `S` is a measure on `ℝ^K` carried by `S`, so `f` is a continuous function on `ℝ^K`
  that tends to `0` at infinity (`ZeroAtInftyContinuousMap`). Such functions on the closed set `S`
  are the restrictions of those on `ℝ^K`. -/
theorem Incognita.Statements.P017.prior_limit
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (hV : Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1)) <
      Incognita.StochasticBandits.LimitGame.value α) :
    ∃ (ρs : ℕ → MeasureTheory.Measure (α → ℝ)) (ρ : MeasureTheory.Measure (α → ℝ)),
      (∀ n, MeasureTheory.IsProbabilityMeasure (ρs n) ∧
        (∃ F : Finset (α → ℝ), ρs n (↑F)ᶜ = 0) ∧
        Incognita.StochasticBandits.LimitGame.IsExchangeablePrior (ρs n) ∧
        Incognita.StochasticBandits.LimitGame.value α ≤
          Incognita.StochasticBandits.LimitGame.invariantBayesValue α (ρs n) + 1 / (n + 1)) ∧
      (∀ f : ZeroAtInftyContinuousMap (α → ℝ) ℝ,
        Filter.Tendsto (fun n ↦ ∫ g, f g ∂ρs n) Filter.atTop (nhds (∫ g, f g ∂ρ))) ∧
      Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ ∧ ρ Set.univ ≤ 1 ∧
      ∀ i k : α, i ≠ k → 0 < ρ {g | g i ≠ g k} := by
  sorry
