/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAP

/-! # P015, `thm:boundary`: (i), the constant of uniform learners is attained

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:boundary`(i); Theorem `thm:main`(iii)] Consider the Gaussian case,
`x ∈ (1, ∞)` and a grid with `x_ℓ → x`. For every `β > x` there is a `β`-uniform batched learner
such that, for every `μ ∈ [0, 1]^α` and every sub-optimal arm `c`,
`lim_ℓ E_μ[N_c(t_ℓ)] / log t_ℓ = (2 / Δ_c²) x² (x + β) / (1 + β)`. The learner is a scheduled `NAP`,
whose sequence depends on the grid, `K` and `β`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The scheduled `NAP` with the sequence `(b_ℓ, w_ℓ)` is `nap e g b w`, where `e` is the fixed order
  of the arms; `b` and `w` are chosen before `e`, and their values at `0` are not used. It is
  batched on `g` by `isBatched_nap`; the statement says it again. `[Nonempty α]` follows from `hK`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_c` is `(⨆ b, μ b) - μ c`. -/
theorem Incognita.Statements.P015.boundary_uniform {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : x < β) :
    ∃ b w : ℕ → ℝ, (∀ ℓ, 1 ≤ ℓ → 1 < b ℓ ∧ w ℓ ∈ Set.Ioc 0 1) ∧
      ∀ e : Fin (Fintype.card α) ≃ α, IsBatched (nap e g b w) g ∧
        IsGapUniform (nap e g b w) g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β ∧
        ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ b, μ b →
          Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (nap e g b w)
              (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
            (nhds (2 / ((⨆ b, μ b) - μ c) ^ 2 * x ^ 2 * ((x + β) / (1 + β)))) := by
  sorry
