/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAP

/-! # P015, `thm:upper`: (iii), the worst-case regret of NAP

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:upper`(iii)] Consider the Gaussian case. Let `x ∈ (1, ∞)`, `β > x` and
`ω ∈ (0, 1]` with `(1 + ω) x ≤ β`, and a grid with `x_ℓ → x`. If moreover
`β ≥ (1 + ω) x² / (x - 1/2)`, there is a constant `C'`, which depends only on the grid, `K`, `β` and
`ω`, such that the learner `NAP(β, ω)` satisfies, for every `ℓ ≥ 1`,
`sup_{μ ∈ [0, 1]^α} Reg_μ(t_ℓ) ≤ C' t_ℓ^{1 - 1/(2x) + ω/8}`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* `NAP(β, ω)` is `nap e g (fun _ ↦ β) (fun _ ↦ ω)`, where `e` is the fixed order of the arms; it
  belongs to `𝓜_0` by `infoModel_nap`. `[Nonempty α]` follows from `hK`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_c` is `(⨆ b, μ b) - μ c`.
* `Reg_μ(t_ℓ) = ∑_c Δ_c E_μ[N_c(t_ℓ)]` is written out, and the bound on the supremum is a bound for
  every instance. `C'` is chosen before the order `e`, the instance and the batch. -/
theorem Incognita.Statements.P015.upper_regret {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (hβ' : (1 + ω) * x ^ 2 / (x - 1 / 2) ≤ β) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ), (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          C * (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + ω / 8) := by
  sorry
