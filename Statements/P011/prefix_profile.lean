/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:prefix`: counts and regret are profiles in 𝓜_0

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:prefix`] Let `π ∈ 𝓜_0`, `ν ∈ 𝒫` and `a` an arm. Then the families
`(t ↦ E_(ν, π^g)[N_a(t)])_g` and `(t ↦ R_(ν, π^g)(t))_g` are profiles.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids, learners for imposed grids and `𝓜_0`, instances, rounds), the regret as
`∑_c Δ_c E_ν[N_c(t)]` as in `Incognita.Statements.P011.main_regret_lower`, and:
* A profile (Definition `def:profile`) is `Incognita.BatchedBandits.IsProfile φ` for a family
  `φ : Grid (Fintype.card α) → ℕ → ℝ` indexed by the grids, whose argument is the paper's round
  `t ≥ 1`: non-negative and non-decreasing on the rounds `t ≥ 1`, and, when two grids share their
  ends `t 1, …, t ℓ`, equal on the rounds `1 ≤ t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1))`. The value at
  `t = 0` is not part of a profile. -/
theorem Incognita.Statements.P011.prefix_profile {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) (a : α) :
    Incognita.BatchedBandits.IsProfile
      (fun (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (t : ℕ) ↦
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) ∧
    Incognita.BatchedBandits.IsProfile
      (fun (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (t : ℕ) ↦
        ∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) := by
  sorry
