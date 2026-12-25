/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Prepare
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:prep-counts`: every arm has a minimal count

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:prep-counts`] In the setting of Assumption `ass:plan`, there are `C` and
`c₀` such that, for every `ℓ > k₀`, outside an event of probability at most `C exp(-c₀ ψ_{ℓ-1})`,
`N_c(t_j) ≥ ψ_j / κ̄` for every arm `c` and every `j ≥ ℓ`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `Prepare` in the docstring of
`Incognita.Statements.P014.prepare_requests_met`. The setting and the order of the constants are
those of `Incognita.Statements.P014.prepare_leader_rare`.
* The exceptional event is the smallest one: the set of the runs for which `N_c(t_j) < ψ_j / κ̄` for
  some arm `c` and some `j ≥ ℓ`. Its probability is the real number `Measure.real`.
* `κ̄ = log(2 / (1 - m⋆))` is `TwoAhead.kappaBar m⋆` (Definition `def:const`). -/
theorem Incognita.Statements.P014.prepare_min_count {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ < ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | ∃ c, ∃ j, ℓ ≤ j ∧ (pullCount IT.action c (g.t j) ω : ℝ) <
              ψ j / TwoAhead.kappaBar (⨆ b, ∫ y, id y ∂(ν b))} ≤
          C * Real.exp (-(c₀ * ψ (ℓ - 1))) := by
  sorry
