/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.RelationsP017

/-!
# P017, after `thm:upper`: Gaussian rewards and a known horizon

Proof of the claim of [INC-P017, paragraph "Known horizon" after Theorem `thm:upper`], from
`Relations.exists_forall_ofReal_integral_regret_le_value`: the policy is `Follow-the-game` for a
minimiser of `V_K` rescaled to the horizon.

* `Incognita.P017.known_horizon` [INC-P017, paragraph after Theorem `thm:upper`].
-/

@[expose] public section

namespace Incognita.P017

/-- [INC-P017, Theorem `thm:upper`, the paragraph "Known horizon" after it] Let `K ≥ 2` and `σ > 0`.
For every `T ≥ 1` there is a policy, which may depend on `T` and `σ` but not on the means, such that
`R_T(π, ν) ≤ σ V_K √T + ∑_k Δ_k` for all `μ ∈ ℝ^K`, on the instance `ν = (𝒩(μ_k, σ²))_k`. -/
theorem known_horizon
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ alg : Learning.Algorithm Unit α ℝ, ∀ (μ : α → ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
      [ProbabilityTheory.IsMarkovKernel ν],
      (∀ k, ν k = ProbabilityTheory.gaussianReal (μ k) (σ ^ 2).toNNReal) →
        ENNReal.ofReal (∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ≤
          ENNReal.ofReal σ * Incognita.StochasticBandits.LimitGame.value α *
              ENNReal.ofReal (Real.sqrt T) +
            ENNReal.ofReal (∑ k, Bandits.gap ν k) := by
  -- any linear order on the arms, with the given decidable equality
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  obtain rfl : ‹DecidableEq α› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  obtain ⟨alg, h⟩ :=
    StochasticBandits.Relations.exists_forall_ofReal_integral_regret_le_value (α := α) hσ hT
  refine ⟨alg, fun μ ν _ hν ↦ (h μ ν hν).trans ?_⟩
  gcongr
  linarith

end Incognita.P017
