/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `lem:risk`, last claim: `Plan-Test-Commit` is consistent -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:risk`, last claim] If `g_T = 0` or `g_T → 0`, and if `w_T ≤ log T` for `T`
large, `Plan-Test-Commit` is consistent, for any schedule and any prior evidence.

Form: `g_T = 0` is a case of `g_T → 0`. The prior data have the law `P T ϑ` under `ϑ`, on a space
`𝒵 T`; they form a prior evidence at each horizon `T ≥ T_0`. -/
theorem ptc_consistent {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    (S : Schedule α) (e : Fin (Fintype.card α) ≃ α) (hw : ∀ᶠ T : ℕ in atTop, S.width T ≤ Real.log T)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {G : (T : ℕ) → 𝒵 T → Θ → EReal}
    (hG : ∀ T, S.start ≤ T → IsPriorEvidence (P T) (G T))
    {g : ℕ → ℝ} (hg : ∀ T, g T ∈ Set.Icc (0 : ℝ) 1) (hg0 : Tendsto g atTop (𝓝 0)) :
    M.IsConsistentLearner P (M.planTestCommit e S g G) := by
  sorry

end Incognita.Statements.P018
