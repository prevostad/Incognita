/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:optimal`(b): the limit of `E N_i(T) / log T` for IMED on `ℳ_r`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(b), the limit] Let `r ≥ 2`, `ν ∈ ℳ_r^α` and `i` a
suboptimal arm. Then IMED, with any tie rule, satisfies
`lim_{T → ∞} E N_i(T) / log T = 1 / 𝒦_inf(ν_i, m⋆)`, and
`𝒦_inf(ν_i, m⋆) = 𝒦_inf(ν_i, m⋆; ℳ_r)`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `ℳ_r^α` is `productClass (fun _ ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})`;
  `[IsMarkovKernel ν]` follows from `hν` and is needed to form the run. Means, `m⋆`, gaps,
  IMED with a tie rule (`IsIMED alg`), its run and `N_i(T)` are as in `imed_pullCount_le`.
* `𝒦_inf(P, μ; 𝒟)` is LMLExplore's `dInf 𝒟 P μ` in `ℝ≥0∞`, and `𝒦_inf(P, μ)` is
  `dInf semiBoundedLaws P μ` (Definition `def:kinf`). The limit is written with `ENNReal.toReal`:
  by `best_mean_lt_one` and `main_constants`, `𝒦_inf(ν_i, m⋆)` is in `(0, ∞)`, so
  `1 / toReal` is the paper's `1 / 𝒦_inf(ν_i, m⋆)`. The two divergences are compared in `ℝ≥0∞`.
* The limit is Mathlib's `Tendsto … atTop (𝓝 …)` of the real sequence `E N_i(T) / log T`
  (`T : ℕ`; the values at `T ≤ 1`, where `log T = 0`, do not matter). -/
theorem Incognita.Statements.P004.imed_tendsto_pullCount {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    {i : α} (hi : 0 < Bandits.gap ν i)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    Filter.Tendsto (fun T : ℕ ↦ (∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (1 / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal)) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a)) =
        LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
          (ν i) (⨆ a, ∫ x, id x ∂(ν a)) := by
  sorry
