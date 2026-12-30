/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `lem:risk`, first claims: bad events are cheap -/

@[expose] public section

open Bandits Learning MeasureTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:risk`, all the claims but the last] Let `θ ∈ Θ` and `T ≥ T_0`. Consider
`Plan-Test-Commit` with any schedule and any prior evidence, and let `g_T` be at most the smallest
positive gap `Δ_k(θ)`, if there is one. Then the exploration ends almost surely after at most
`K m_T` rounds, the learner commits to a suboptimal arm with probability at most `1 / T`, and, for
every event `F` that contains, up to a null set, the event that it plays UCB1,
`E_θ[R_T 1_F] ≤ (K m_T + C_θ log T) ℙ_θ(F) + 1`, where `C_θ` is the constant of `lem:ucb`.

Form: the probability space is the stack model `priorStackMeasure` of [INC-P016], where `x.1` is the
prior data, `x.2.2` the stacks of the arms, and `ptcHist` the history of the learner. The law `Q` of
the randomisation, which the learner ignores, is arbitrary, so that `F` may depend on it; an event
that depends on more than `Z_T` (such as the source stacks) is covered by taking this larger
variable for `Z_T`. The bound holds for every `C` with the property of `lem:ucb` (`ucb_regret`). -/
theorem bad_events {Θ α ι 𝒵 𝒱 : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences)
    (S : Schedule α) (e : Fin (Fintype.card α) ≃ α) {T : ℕ} (hT : S.start ≤ T)
    {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)] {G : 𝒵 → Θ → EReal}
    (hG : IsPriorEvidence P G) (Q : Measure 𝒱) [IsProbabilityMeasure Q] (θ : Θ) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) :
    (∀ᵐ x ∂(priorStackMeasure (P θ) Q (M.target θ)), ∃ i,
      (M.ptcState e S g T (G x.1) x.2.2 i).phase ≠ .explore ∧
        ∑ k, (M.ptcState e S g T (G x.1) x.2.2 i).counts k ≤ Fintype.card α * S.maxPulls T) ∧
    priorStackMeasure (P θ) Q (M.target θ)
      {x | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T (G x.1) x.2.2 k} ≤ (T : ℝ≥0∞)⁻¹ ∧
    ∀ C : ℝ, (∀ (e' : Fin (Fintype.card α) ≃ α) (T' n : ℕ), 3 ≤ T' → 1 ≤ n → n ≤ T' →
        ∫ ω, regret (M.target θ) IT.action n ω
          ∂(trajMeasure (BatchedBandits.ucbAlg e') (Environment.bandit (M.target θ))) ≤
            C * Real.log T') →
      ∀ F : Set (𝒵 × 𝒱 × (α → ℕ → ℝ)), MeasurableSet F →
        (∀ᵐ x ∂(priorStackMeasure (P θ) Q (M.target θ)),
          M.PTCFallsBack e S g T (G x.1) x.2.2 → x ∈ F) →
        ∫ x in F, onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2.2)
            ∂(priorStackMeasure (P θ) Q (M.target θ)) ≤
          (Fintype.card α * S.maxPulls T + C * Real.log T) *
            (priorStackMeasure (P θ) Q (M.target θ)).real F + 1 := by
  sorry

end Incognita.Statements.P018
