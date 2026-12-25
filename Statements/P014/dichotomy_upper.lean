/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Plan

/-! # P014, `thm:dichotomy`(ii): a learner for every plan

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:dichotomy`(ii)] Let `g` be any grid and `(ψ, γ)` a plan on `g` that
satisfies Assumption `ass:plan` with `k₀ = 1`. There is a learner batched on `g` such that, for
every `ν ∈ 𝒫` and every sub-optimal arm `a`,
`limsup_ℓ E_ν[N_a(t_ℓ)] / max(ψ_ℓ / 𝒦_a, max_{2 ≤ j ≤ ℓ, t_{j-1} hurried} 2 γ_j log t_{j+1}) ≤ 1`,
where the maximum of the empty set is `0`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* "`(ψ, γ)` is a plan" is `IsPlan ψ γ`, Assumption `ass:plan` is `g.PlanFits ψ γ 1`, and "`t_{j-1}`
  is hurried" is `g.IsHurried ψ (j - 1)`, that is `ψ_{j-1} < log t_{j+1}`.
* The second maximum is the supremum in `ℝ` of a finite set. It is a maximum if the set is not
  empty, and `sSup ∅ = 0` is the paper's convention.
* The paper adds, after the theorem, that the learner is that of Definition `def:prepare`. This is
  not part of the statement. -/
theorem Incognita.Statements.P014.dichotomy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {ψ γ : ℕ → ℝ}
    (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop,
          (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
            max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
                {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) < c := by
  sorry
