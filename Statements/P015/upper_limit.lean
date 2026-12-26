/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAP

/-! # P015, `thm:upper`: (ii), the exact constant of NAP

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:upper`(ii); Theorem `thm:main`(ii), the limit] Consider the Gaussian
case. Let `x ∈ (1, ∞)`, `β > x` and `ω ∈ (0, 1]` with `(1 + ω) x ≤ β`, and a grid with `x_ℓ → x`.
For the learner `NAP(β, ω)`, every `μ ∈ [0, 1]^α` and every sub-optimal arm `c`,
`lim_ℓ E_μ[N_c(t_ℓ)] / log t_ℓ = (1 + ω) (2 / Δ_c²) x² (x + β) / (1 + β)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* `NAP(β, ω)` is `nap e g (fun _ ↦ β) (fun _ ↦ ω)`, where `e` is the fixed order of the arms; it
  belongs to `𝓜_0` by `infoModel_nap`. `[Nonempty α]` follows from `hK`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_c` is `(⨆ b, μ b) - μ c`. -/
theorem Incognita.Statements.P015.upper_limit {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (e : Fin (Fintype.card α) ≃ α) {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1)
    {c : α} (hc : μ c < ⨆ b, μ b) :
    Tendsto (fun ℓ ↦ (∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
        ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
          (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
      (nhds ((1 + ω) * (2 / ((⨆ b, μ b) - μ c) ^ 2) * x ^ 2 * ((x + β) / (1 + β)))) := by
  sorry
