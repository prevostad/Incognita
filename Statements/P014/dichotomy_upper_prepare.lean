/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Plan
public import Incognita.BatchedBandits.Prepare

/-! # P014, `thm:dichotomy`(ii): the learner is `Prepare`

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:dichotomy`(ii), with the two sentences on its learner that follow the
theorem: "the learner is that of Definition `def:prepare`", and "The learner of (ii) is consistent
at the batch ends as soon as the maximum in its bound is `O(t_ℓ^α)` for every `α > 0`"] Let `g` be
any grid and `(ψ, γ)` a plan on `g` that satisfies Assumption `ass:plan` with `k₀ = 1`. Write
`M_ℓ(ν, a) = max(ψ_ℓ / 𝒦_a, max_{2 ≤ j ≤ ℓ, t_{j-1} hurried} 2 γ_j log t_{j+1})`. The learner
`Prepare` on `g` with the plan `(ψ, γ)` satisfies `limsup_ℓ E_ν[N_a(t_ℓ)] / M_ℓ(ν, a) ≤ 1` for every
`ν ∈ 𝒫` and every sub-optimal arm `a`. If `M_ℓ(ν, a) = O(t_ℓ^p)` for every `p > 0`, every `ν ∈ 𝒫`
and every sub-optimal arm `a`, it is consistent at the batch ends of `g`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `M_ℓ(ν, a)` in the docstring of
`Incognita.Statements.P014.dichotomy_upper`, which says that a learner batched on `g` with this
bound exists.
* `Prepare` is `prepare e g ψ γ`. The numbering `e` of the arms is the fixed order of Definition
  `def:prepare`; the claims hold for each of them. `[Nonempty α]` is implied by `hK`.
* That `Prepare` is batched on `g` is `Incognita.BatchedBandits.isBatched_prepare`.
* The exponent `α` of the paper is `p` here, since `α` is the type of the arms. -/
theorem Incognita.Statements.P014.dichotomy_upper_prepare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1) :
    (∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
      ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop,
        (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν))) /
          max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
              {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) < c) ∧
    ((∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
      ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
        max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
            {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) ≤ C * (g.t ℓ : ℝ) ^ p) →
      IsConsistentAtBatchEnds (prepare e g ψ γ) g (unitBandits α)) := by
  sorry
