/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.Models

/-! # P005, consequence of `cor:exact`: why `κ` must be known

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`), which resolves the
statement correction SC2; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`, consequence of (i) and (iii): the paragraph "Why `κ` must be
known" of Section `sec:upper`] Let `κ > 1`, let `ν ∈ 𝓗_κ^α` have at least one suboptimal arm, and
let an algorithm be consistent over `𝓗_{κ'}^α` for every `κ' > 1`. Then
`liminf_{T → ∞} R_T / log T ≥ κ' ∑_a Δ_a` for every `κ' ≥ κ`, and `R_T / log T → ∞`: an algorithm
that is consistent whatever the bound on the kurtosis has no logarithmic regret.

Differences of form with the paper:
* The arms are a finite type `α` with at least two elements (`K ≥ 2`),
  `[MeasurableSpace α] [MeasurableSingletonClass α]`; the instance is `ν : Kernel α ℝ` (Markov)
  in `productClass fun _ ↦ kurtosisLaws κ` (`𝓗_κ^α`); gaps are LML's `gap ν a`; "at least one
  suboptimal arm" is `∃ a, 0 < gap ν a`.
* A learner is an LML `Algorithm Unit α ℝ`; "consistent over `𝓗_{κ'}^α`" is LMLExplore's
  `IsConsistent alg 𝓗_{κ'}^α`; `R_T` is the expectation of LML's `regret ν IT.action T` under
  `trajMeasure alg (Environment.bandit ν)`.
* The `liminf` is written in eventual form (the roadmap's convention), at the constant itself:
  eventually `κ' (∑_a Δ_a) log T ≤ E R_T`. This is what (i) and (iii) of the corollary give, since
  the inequality of (iii) is strict (`κ' ∑_a Δ_a < C⋆(ν)` for the class `𝓗_{κ'}`), and it implies
  the printed `liminf_{T → ∞} R_T / log T ≥ κ' ∑_a Δ_a`.
* `∑_a Δ_a` is the sum over all the arms, as in the paper (the optimal ones contribute `0`).
* The limit is Mathlib's `Tendsto … atTop atTop` of the real sequence `E R_T / log T`
  (`log 0 = log 1 = 0` gives junk values at `T ≤ 1` only, which do not affect a limit). -/
theorem Incognita.Statements.P005.unknown_kurtosis_regret {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : ∀ κ' : ℝ, 1 < κ' →
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ'))) :
    (∀ κ' : ℝ, κ ≤ κ' → ∀ᶠ T : ℕ in Filter.atTop,
        κ' * (∑ a, Bandits.gap ν a) * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop Filter.atTop := by
  sorry
