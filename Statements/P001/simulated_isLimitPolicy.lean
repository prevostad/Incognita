/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameSim

/-! # P001, `lem:simW`: simulated policies are limit policies

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:simW`] Let `T ≥ 1`, `π` a `T`-round policy, `(ϱ^k_j)_{0 ≤ j ≤ T}`
nondecreasing a.s. finite `𝒢^k`-stopping times with `ϱ^k_0 = 0`, `z` a Borel reward map, and
`τ`, `X`, `Q` the simulated allocation, observation process and limit policy of Definition
`def:lowsim`. Then `Q ∈ 𝒲` and, for every `h ∈ ℝ^K`, `r(Q, h) = E_0[M_h φ_h(τ(1))]`, where
`M_h = ∏_k exp(h_k Y_k(1) - h_k² / 2)` and `φ_h(τ(1)) = ∑_k (max_i h_i - h_k) τ_k(1)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]` (`K = |α| ≥ 2`). The paper's arm `1` used as fallback after round
  `T` and off `F` is any arm `k₀ : α`.
* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y` (Definition `def:g-pol`);
  the arm filtrations `𝒢^k` are `LimitGame.armFiltration U Y hM.measurable_U hM.measurable_Y k`.
* A `T`-round policy is an LML learner `alg : Learning.Algorithm Unit α ℝ`, run in LML's array
  model `Bandits.ArrayModel` on the simulated reward array `simReward` (0-based rounds and pulls);
  the simulated pair `(X, τ)` and law `Q` are `LimitGame.simRun` and `LimitGame.simLaw`.
* The paper fixes a Borel map `U ↦ (U_0, (U_{k,j}), (U'_{k,j}))` giving i.i.d. uniform variables;
  the lemma only uses that the randomization maps are Borel functions of `U`, and takes any
  measurable `u₀ : ℝ → ℕ → unitInterval` (one round randomization per round for LML's array model)
  and `u' : α → ℕ → ℝ → ℝ` (values outside `[0, 1]` are irrelevant; `z` is Borel on `ℝ × ℝ`).
* `E_0[M_h φ_h(τ(1))]` is written in `ℝ≥0∞` as the lower Lebesgue integral of `ENNReal.ofReal` of
  the nonnegative integrand `M_h * LimitGame.loss α h (X, τ)`, matching `LimitGame.risk`. -/
theorem Incognita.Statements.P001.simulated_isLimitPolicy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (ϱ : α → ℕ → Ω → WithTop NNReal)
    (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      MeasureTheory.IsStoppingTime
        (Incognita.StochasticBandits.LimitGame.armFiltration U Y
          hM.measurable_U hM.measurable_Y k)
        (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z)
    (u₀ : ℝ → ℕ → unitInterval) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (Incognita.StochasticBandits.LimitGame.simLaw P T alg k₀ U Y ϱ z u₀ u') ∧
      ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.simLaw P T alg k₀ U Y ϱ z u₀ u') h =
          ∫⁻ ω, ENNReal.ofReal
            ((∏ k, Real.exp (h k * Y ω k 1 - h k ^ 2 / 2)) *
              Incognita.StochasticBandits.LimitGame.loss α h
                (Incognita.StochasticBandits.LimitGame.simRun T alg k₀ U Y ϱ z u₀ u' ω)) ∂P := by
  sorry
