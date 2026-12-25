/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Prepare
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:prep-leader`: played arm and reference

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:prep-leader`] In the setting of Assumption `ass:plan`, there is `C` such
that, for every `ℓ ≥ k₀`, `P_ν(d_ℓ is sub-optimal) ≤ C t_{ℓ+1}^(-(1 + Δ_min / 3))` and
`P_ν(d°_ℓ is sub-optimal) ≤ C t_ℓ^(-(1 + Δ_min / 3))`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `Prepare` in the docstring of
`Incognita.Statements.P014.prepare_requests_met`.
The setting, common to the frozen statements on the learners that follow `Prepare`:
* The grid `g`, the plan `(ψ, γ)` and `k₀ ≥ 1` satisfy Assumption `ass:plan`: `hplan`, `hk₀`
  and `hfit`. The instance `ν ∈ 𝒫` has a sub-optimal arm.
* The learner is any `alg` batched on `g` that follows `Prepare` from rank `k₀`, almost surely under
  `ν`, for some numbering `e` of the arms.
* The paper's constants `C` and `c₀` are positive and depend on `ν`, `K`, `g`, `k₀`, `ψ` and `γ`,
  but not on `ℓ`. So they are chosen before the numbering of the arms, the learner and `ℓ`.

Here the probabilities are the real numbers `Measure.real`, and `Δ_min` is `minGap ν`. -/
theorem Incognita.Statements.P014.prepare_leader_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ ≤ ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | 0 < gap ν (P.played e ℓ (IT.hist (g.t ℓ) ω))} ≤
          C * (g.t (ℓ + 1) : ℝ) ^ (-(1 + minGap ν / 3)) ∧
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | 0 < gap ν (P.reference e ℓ (IT.hist (g.t ℓ) ω))} ≤
          C * (g.t ℓ : ℝ) ^ (-(1 + minGap ν / 3)) := by
  sorry
