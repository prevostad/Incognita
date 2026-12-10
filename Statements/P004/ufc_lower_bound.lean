/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import Incognita.StochasticBandits.UCB

/-! # P004, `cor:optimal`(b): the lower bounds for the learners uniformly fast convergent on `ℳ_r`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(b), lower bounds] Let `r ≥ 2` and `ν ∈ ℳ_r^α`. Every
learner that is uniformly fast convergent on `ℳ_r` satisfies, for every suboptimal arm `i`,
`liminf_{T → ∞} E N_i(T) / log T ≥ 1 / 𝒦_inf(ν_i, m⋆; ℳ_r)`, and
`liminf_{T → ∞} R_T / log T ≥ ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`: the value of
`lim_T R_T / log T` for IMED (`imed_tendsto_regret`) is the smallest possible `liminf` for such a
learner.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `ℳ_r^α` is `productClass (fun _ ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})`;
  `[IsMarkovKernel ν]` follows from `hν`. A learner is an LML `Algorithm Unit α ℝ`, run by
  `trajMeasure alg (Environment.bandit ν)`; uniform fast convergence on `ℳ_r` is
  `IsUniformlyFastConvergent alg ℳ_r^α` (Definition `def:classes`). "In particular every
  consistent one" is not a separate claim: a consistent learner is uniformly fast convergent
  (the remark after Definition `def:classes`).
* `N_i(T)` is `pullCount IT.action i T`; `R_T` is the expectation of LML's `regret ν IT.action T`.
* `𝒦_inf(P, μ; 𝒟)` is `dInf 𝒟 P μ` in `ℝ≥0∞`, used through `ENNReal.toReal`; both divergences
  are in `(0, ∞)` here (`imed_tendsto_pullCount`, `main_constants`). For a lower bound, a junk
  value `toReal ∞ = 0` would only weaken the claim.
* The `liminf` are written in eventual form (the roadmap's convention): for every real `c` below
  the constant, eventually `c log T ≤ E N_i(T)` (respectively `≤ E R_T`).
* The regret bound is written with `𝒦_inf(ν_i, m⋆) = 𝒦_inf(ν_i, m⋆; 𝒮)`, as in the paper's
  sentence on `R_T`; it equals `𝒦_inf(ν_i, m⋆; ℳ_r)` (`imed_tendsto_pullCount`). -/
theorem Incognita.Statements.P004.ufc_lower_bound {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : Incognita.StochasticBandits.IsUniformlyFastConvergent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}))
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}) :
    (∀ i, 0 < Bandits.gap ν i → ∀ c : ℝ,
      c < 1 / (LMLExplore.Bandits.dInf
        (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
        (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
    ∀ c : ℝ, c < ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i),
        Bandits.gap ν i / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  sorry
