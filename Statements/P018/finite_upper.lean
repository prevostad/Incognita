/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.MixtureEvidence
public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `thm:finite`(ii): the realised value is attained for finite classes -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:finite`(ii)] Let `Θ` be finite and `(Z_T)` arbitrary prior data. Then
`𝔾_T(ϑ) = log (|Θ|⁻¹ ∑_{ϑ'} (dP^T_{ϑ'}/dP^T_ϑ)(Z_T))` is a prior evidence. With it, the learner
`Plan-Test-Commit` does not depend on `θ`, is consistent, and satisfies
`E_θ|R_T - v_T(Z_T)| / log T → 0` for every `θ ∈ Θ_1`.

Form: the claim (i) is the frozen statement `lower_finite` of `lem:lower-finite`. The tolerance is
`0`, and the claims hold for every slow schedule `S`, not only for that of `lem:schedule`, and for
every order `e` of the arms. `𝔾_T` is `mixtureEvidence (P T)`. The realised value `v T z` is in
`[0, ∞]`, and may be `∞` on a null set: `|a - b|` is written `(a - b) + (b - a)` with the truncated
subtraction of `[0, ∞]`, and the expectation is a lower integral. `λ_T(ϑ)` is
`priorLogRatio (P T θ) (P T ϑ)` at the prior data; as `Θ` is finite, other versions of the densities
change `v_T(Z_T)` on a `ℙ_θ`-null set only. A finite metric space is compact and discrete, so
`ass:model` only says that the divergences are finite. -/
theorem finite_upper {Θ α ι : Type*} [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] :
    (∀ T, IsPriorEvidence (P T) (mixtureEvidence (P T))) ∧
    M.IsConsistentLearner P (M.planTestCommit e S 0 fun T ↦ mixtureEvidence (P T)) ∧
    ∀ θ ∈ M.uniqueOptimal, ∀ v : (T : ℕ) → 𝒵 T → ℝ≥0∞,
      (∀ T z, v T z = M.realisedValue θ T fun ϑ ↦ priorLogRatio (P T θ) (P T ϑ) z) →
      Tendsto (fun T : ℕ ↦
        (∫⁻ x, ((ENNReal.ofReal (onlineRegret (M.target θ) x.2) - v T x.1) +
            (v T x.1 - ENNReal.ofReal (onlineRegret (M.target θ) x.2)))
          ∂(priorGame (P T θ) (M.target θ)
            (M.planTestCommit e S 0 (fun T ↦ mixtureEvidence (P T)) T) T)) /
          ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
