/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameVariance
public import Incognita.StochasticBandits.ScreenCoreDiscretization

/-! # P001, `thm:u-transfer`(ii): the regret of the discretization converges to the risk

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:u-transfer`(ii)] Let `π` be a continuous batched policy (Definition
`def:u-batched`), `Θ ⊆ ℝ^K × [0, ∞)^K` compact and `C₃ ≥ 0`. For a `K`-tuple `ν` of laws with finite
variances, `m_0 ∈ ℝ`, `σ > 0` and `T ≥ 1`, let `h_k = (μ_k - m_0) √T / σ` and
`v_k = Var(ν_k) / σ²`. Then `|R_T(π_T[m_0, σ], ν) / (σ √T) - r(π, h; v)| → 0` as `T → ∞`, uniformly
over the triples `(ν, m_0, σ)` with `(h, v) ∈ Θ` and `𝔼_{ν_k} |X - μ_k|³ ≤ C₃ σ³` for every `k`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]`,
  `[MeasurableSpace α] [MeasurableSingletonClass α]` (the roadmap's Lean convention). The order of
  the arms that the discretization uses (Definition `def:u-disc`) is an enumeration
  `e : α ≃ Fin K`, any one, as in `screenCore_upper`.
* A batched policy is a `DiscretePolicy α`, "continuous" is `IsPathContinuous`, and `r(π, h; v)` is
  `π.riskVar P U Y h v`, in `[0, ∞]`, on any strong model `(Ω, P, U, Y)`, as in
  `transfer_continuous`.
* `ν` is an LML bandit `Kernel α ℝ` with `[IsMarkovKernel ν]`, `μ_k = ∫ x, x ∂(ν k)`; "finite
  variances" is `MemLp id 2 (ν k)`; `sc` is the paper's scale `σ`, and `C₃ : ℝ≥0`.
* The third moment `𝔼_{ν_k} |X - μ_k|³` is a lower Lebesgue integral in `[0, ∞]`, so the bound
  says that it is finite (a Bochner integral would be `0` for an infinite moment).
* `R_T(π_T[m_0, σ], ν)` is `ScreenCore.coreRegret e π T m₀ sc ν` (Definitions `def:u-disc`,
  `def:regret`), in `[0, ∞]`: the average over the randomization `U`, uniform on `[0, 1]`, of LML's
  regrets of the deterministic learners `ScreenCore.coreAlgorithm`. Rounds are `0, …, T - 1` (the
  paper's `1, …, T`).
* The convergence of the supremum to `0` is written: for every `ε > 0`, for `T` large enough,
  `R_T / (σ √T) ≤ r + ε` and `r ≤ R_T / (σ √T) + ε` in `[0, ∞]`, for all the triples at once. Both
  quantities are finite, so this is `|R_T / (σ √T) - r| ≤ ε`.
* Part (i) of the theorem is the frozen statement `transfer_continuous`. -/
theorem Incognita.Statements.P001.transfer_uniform
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (hπ : π.IsPathContinuous)
    {Θ : Set ((α → ℝ) × (α → ℝ))} (hΘ : IsCompact Θ)
    (hΘ₀ : Θ ⊆ Set.univ ×ˢ {v | ∀ k, 0 ≤ v k}) (C₃ : NNReal) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in Filter.atTop,
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (m₀ sc : ℝ)
        (h v : α → ℝ), 0 < sc →
        (∀ k, MeasureTheory.MemLp id 2 (ν k)) →
        (∀ k, h k = ((∫ x, x ∂(ν k)) - m₀) * Real.sqrt T / sc) →
        (∀ k, v k = ProbabilityTheory.variance id (ν k) / sc ^ 2) →
        (h, v) ∈ Θ →
        (∀ k, ∫⁻ x, ENNReal.ofReal (|x - ∫ y, y ∂(ν k)| ^ 3) ∂(ν k) ≤
          C₃ * ENNReal.ofReal (sc ^ 3)) →
        Incognita.StochasticBandits.ScreenCore.coreRegret e π T m₀ sc ν /
            ENNReal.ofReal (sc * Real.sqrt T) ≤
          π.riskVar P U Y h v + ENNReal.ofReal ε ∧
        π.riskVar P U Y h v ≤
          Incognita.StochasticBandits.ScreenCore.coreRegret e π T m₀ sc ν /
            ENNReal.ofReal (sc * Real.sqrt T) + ENNReal.ofReal ε := by
  sorry
