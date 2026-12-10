/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:optimal`(b): the limit of `R_T / log T` for IMED on `ℳ_r`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(b), the regret] Let `r ≥ 2` and `ν ∈ ℳ_r^α`. Then IMED,
with any tie rule, satisfies `lim_{T → ∞} R_T / log T = ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `ℳ_r^α` is `productClass (fun _ ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})`;
  `[IsMarkovKernel ν]` follows from `hν`. IMED with a tie rule is `IsIMED alg`, run by
  `trajMeasure alg (Environment.bandit ν)` (rounds `0, …, T - 1`).
* `R_T = ∑_a Δ_a E N_a(T)` (Definition `def:run`) is the expectation of LML's
  `regret ν IT.action T = ∑_{t < T} Δ_{A_t}`, the same number; `Δ_i` is LML's `gap ν i`.
* `𝒦_inf(ν_i, m⋆)` is `dInf semiBoundedLaws (ν i) m⋆` in `ℝ≥0∞`, used through `ENNReal.toReal`;
  for every suboptimal arm it is in `(0, ∞)` (`best_mean_lt_one`, `main_constants`), so each term
  is the paper's. The limit is Mathlib's `Tendsto` of the real sequence `E R_T / log T`. -/
theorem Incognita.Statements.P004.imed_tendsto_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i),
          Bandits.gap ν i / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal)) := by
  sorry
