/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAP

/-! # P015, `thm:boundary`: (ii), the constant `x²` with a superpolynomial remainder

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:boundary`(ii)] Consider the Gaussian case, `x ∈ (1, ∞)` and a grid with
`x_ℓ → x`. Let `Ψ : [1, ∞) → [1, ∞)` satisfy `log Ψ(u) / log u → ∞` as `u → ∞`. There are a batched
learner and a constant `C` such that, for every `μ ∈ [0, 1]^α` and every sub-optimal arm `c`,
`lim_ℓ E_μ[N_c(t_ℓ)] / log t_ℓ = 2 x² / Δ_c²` and
`E_μ[N_c(t_ℓ)] ≤ exp(C (log log (16 t_ℓ))²) Ψ(1 / Δ_c)` for `ℓ ≥ 1`. Moreover
`sup_{μ ∈ [0, 1]^α} Reg_μ(t_ℓ) ≤ t_ℓ^{1 - 1/(2x) + o(1)}`. The learner is a scheduled `NAP`, whose
sequence depends on the grid, `K` and `Ψ`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The scheduled `NAP` with the sequence `(b_ℓ, w_ℓ)` is `nap e g b w`, where `e` is the fixed order
  of the arms; `b` and `w` are chosen before `e`, and their values at `0` are not used. It is
  batched on `g` by `isBatched_nap`; the statement says it again. `[Nonempty α]` follows from `hK`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_c` is `(⨆ b, μ b) - μ c`.
* `Ψ : ℝ → ℝ`, whose values below `1` are not used (`0 < Δ_c ≤ 1`).
* The `o(1)` is a sequence `δ` that tends to `0`, chosen before the instance; the bound is stated
  for every `ℓ ≥ 1`, which loses nothing, since the regret is at most `t_ℓ` and `δ` is free at
  finitely many ranks. The regret is written as in `Incognita.Statements.P015.upper_regret`. -/
theorem Incognita.Statements.P015.boundary_superpolynomial {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {Ψ : ℝ → ℝ} (hΨ1 : ∀ u, 1 ≤ u → 1 ≤ Ψ u)
    (hΨ : Tendsto (fun u ↦ Real.log (Ψ u) / Real.log u) atTop atTop) :
    ∃ b w : ℕ → ℝ, (∀ ℓ, 1 ≤ ℓ → 1 < b ℓ ∧ w ℓ ∈ Set.Ioc 0 1) ∧
      ∃ (C : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (nhds 0) ∧
        ∀ e : Fin (Fintype.card α) ≃ α, IsBatched (nap e g b w) g ∧
          ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
            (∀ c, μ c < ⨆ b, μ b →
              Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
                ∂(trajMeasure (nap e g b w) (Environment.bandit
                  (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
                (nhds (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2)) ∧
              ∀ ℓ : ℕ, 1 ≤ ℓ →
                ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (nap e g b w)
                  (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
                  Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) *
                    Ψ (1 / ((⨆ b, μ b) - μ c))) ∧
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
                ∂(trajMeasure (nap e g b w)
                  (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
                (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + δ ℓ) := by
  sorry
