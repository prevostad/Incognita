/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAP

/-! # P015, `thm:upper`: (i), the finite-time bound of NAP

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:upper`(i); Theorem `thm:main`(ii), uniformity] Consider the Gaussian
case. Let `x ∈ (1, ∞)`, `β > x` and `ω ∈ (0, 1]` with `(1 + ω) x ≤ β`, and a grid with `x_ℓ → x`.
There is a constant `C`, which depends only on the grid, `K`, `β` and `ω`, such that for every
`μ ∈ [0, 1]^α`, every sub-optimal arm `c` and every `ℓ ≥ 1`, the learner `NAP(β, ω)` satisfies
`E_μ[N_c(t_ℓ)] ≤ Δ_c^{-2β} exp(C (log log (16 t_ℓ))²)`. In particular it is `β`-uniform.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* `NAP(β, ω)` is `nap e g (fun _ ↦ β) (fun _ ↦ ω)`, where `e` is the fixed order of the arms; it
  belongs to `𝓜_0` by `infoModel_nap`. `[Nonempty α]` follows from `hK`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_c` is `(⨆ b, μ b) - μ c`.
* `C` is chosen before the order `e`, the instance, the arm and the batch. -/
theorem Incognita.Statements.P015.upper_finite_time {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x)) :
    (∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ), (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ b, μ b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          ((⨆ b, μ b) - μ c) ^ (-2 * β) *
            Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2)) ∧
    ∀ e : Fin (Fintype.card α) ≃ α, IsGapUniform (nap e g (fun _ ↦ β) (fun _ ↦ ω)) g
      (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β := by
  sorry
