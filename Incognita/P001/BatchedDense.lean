/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DenseBatched
public import Incognita.P001.DiscreteDense

/-! # P001, `lem:g-dense`: batched policies with continuous rules are dense

The proof of [INC-P001, Lemma `lem:g-dense`] (the frozen statement
`Incognita.Statements.P001.batched_dense`): Step 3 of the paper's proof,
`exists_seq_batched_of_discrete` (Steps 1 and 2 combined, `DenseBatched.lean`), applied to the
sequence of discrete policies of `lem:g-step` (`discrete_dense`); the closure claim is
`setOf_isLimitPolicy_eq_closure`.

## Main statements

* `Incognita.P001.batched_dense`.
-/

@[expose] public section

namespace Incognita.P001

/-- [INC-P001, Lemma `lem:g-dense`] **Batched policies with continuous rules are dense.** For every
limit policy `Q ∈ 𝒲` there are batched policies with continuous rules `π_n` such that
`Q^{π_n} → Q` weakly, and `𝒲` is the weak closure of their laws.

The sequence is `exists_seq_batched_of_discrete` applied to the sequence of `discrete_dense`
(`lem:g-step`); the closure is `setOf_isLimitPolicy_eq_closure`. -/
theorem batched_dense
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) :
    (∃ π : ℕ → Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
      (∀ n, (π n).IsBatchedContinuous) ∧
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) Filter.atTop
          (nhds (∫ ω, φ ω ∂Q))) ∧
    {Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) |
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q' : MeasureTheory.Measure _)} =
      closure {Q' : MeasureTheory.ProbabilityMeasure
          (Incognita.StochasticBandits.LimitGame.Omega α) |
        ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.IsBatchedContinuous ∧
          (Q' : MeasureTheory.Measure _) = π.law P U Y} := by
  have hseq : ∀ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      ∃ π : ℕ → Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
        (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
          Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) Filter.atTop
            (nhds (∫ ω, φ ω ∂Q)) := fun Q hQ ↦ by
    have := hQ.isProbabilityMeasure
    obtain ⟨π, -, hπ⟩ := exists_seq_discretePolicy P U Y hM hQ
    exact exists_seq_batched_of_discrete hM Q ⟨π, hπ⟩
  exact ⟨hseq Q hQ, setOf_isLimitPolicy_eq_closure hM _ hseq⟩

end Incognita.P001
