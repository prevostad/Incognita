/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Prepare

/-! # P014, `lem:prep-path`: bound on the count

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:prep-path`] In the setting of Assumption `ass:plan`, let `a` be a
sub-optimal arm. There are random variables `W_ℓ ≥ 0` with `E_ν[W_ℓ] = o(ψ_ℓ)` such that, for every
`ℓ ≥ k₀`,
`N_a(t_ℓ) ≤ max(ψ_ℓ / 𝒦_a, max_{k₀ < j ≤ ℓ, t_{j-1} hurried} 2 γ_j log t_{j+1}) + W_ℓ`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `Prepare` in the docstring of
`Incognita.Statements.P014.prepare_requests_met`. The setting is that of
`Incognita.Statements.P014.prepare_leader_rare`; the variables `W_ℓ` may depend on the learner.
* `W ℓ` is a function on the runs, integrable under `P_ν`, so that its expectation is not a junk
  value. `E_ν[W_ℓ] = o(ψ_ℓ)` is `=o[atTop]`.
* The bound holds almost surely, for all `ℓ ≥ k₀` at once: the learner follows the rules almost
  surely.
* The maximum over the hurried ends is `sSup` in `ℝ` of a finite set of positive numbers, with
  `sSup ∅ = 0`, as in `Incognita.Statements.P014.dichotomy_upper`. -/
theorem Incognita.Statements.P014.prepare_count_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) (e : Fin (Fintype.card α) ≃ α)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hfol : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) :
    ∃ W : ℕ → (ℕ → Round Unit α ℝ) → ℝ,
      (∀ ℓ, Integrable (W ℓ) (trajMeasure alg (Environment.bandit ν))) ∧ (∀ ℓ ω, 0 ≤ W ℓ ω) ∧
      (fun ℓ ↦ ∫ ω, W ℓ ω ∂(trajMeasure alg (Environment.bandit ν))) =o[atTop] ψ ∧
      ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ ℓ, k₀ ≤ ℓ →
        (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤
          max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
              {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) + W ℓ ω := by
  sorry
