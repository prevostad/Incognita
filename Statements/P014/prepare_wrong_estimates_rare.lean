/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Prepare

/-! # P014, `lem:prep-bad`: wrong estimates of the divergence

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:prep-bad`] In the setting of Assumption `ass:plan`, let `a` be a
sub-optimal arm and, for `ℓ ≥ k₀`, let `E_ℓ` be the event that
`|q̂_ℓ(a) - 𝒦_a| > ψ_ℓ^(-1/3) 𝒦_a / 4`. There are `C` and `c₀` such that, for every `ℓ ≥ k₀`,
`P_ν(⋃_{j ≥ ℓ} E_j) ≤ C exp(-c₀ (log t_ℓ)^(1/4))`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `Prepare` in the docstring of
`Incognita.Statements.P014.prepare_requests_met`. The setting and the order of the constants are
those of `Incognita.Statements.P014.prepare_leader_rare`.
* The sub-optimal arm `a` is fixed before the constants, as in the paper; there are finitely many
  arms, so the constants can be chosen for all of them at once.
* `m⋆` and `𝒦_a` are `ms` and `Ka`, with their defining equations.
* The divergence `q̂_j(a)` is in `ℝ≥0∞`; when it is `+∞` the distance to `𝒦_a < ∞` is infinite, and
  this case of `E_j` is written apart. The event `E_j` does not ask that `a` is not the reference.
* The probability is the real number `Measure.real`. -/
theorem Incognita.Statements.P014.prepare_wrong_estimates_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ ≤ ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | ∃ j, ℓ ≤ j ∧ (P.kinfHat e j (IT.hist (g.t j) ω) a = ⊤ ∨
              ψ j ^ (-(1 / 3 : ℝ)) * Ka / 4 <
                |(P.kinfHat e j (IT.hist (g.t j) ω) a).toReal - Ka|)} ≤
          C * Real.exp (-(c₀ * Real.log (g.t ℓ) ^ (1 / 4 : ℝ))) := by
  sorry
