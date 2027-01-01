/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.Witnesses
public import Incognita.TransferBandits.RobustTransfer

/-! # P021: witnesses

The hypotheses of [INC-P021, Theorem `thm:main`] hold together, on one instance: two arms of laws
`δ_0` and `Ber(1/2)`, one source with the same laws, and the profile `0`, the most demanding. The
source-ignoring KL-UCB of [INC-P016] is robust for every profile and every source strategy
(`klucbLearner_isRobustUnder`), and Robust-Transfer exists for every profile
(`exists_isRobustTransfer`). The frozen statements will take their witnesses from here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.P016 Incognita.TransferBandits

namespace Incognita.P021

/-- The instance `(nuHalf, nuHalfSource)` is in `Θ`, with one source. -/
lemma nuHalf_mem_unitSourceInstances :
    (nuHalf, nuHalfSource) ∈ unitSourceInstances Bool (Fin 1) :=
  ⟨nuHalf_mem, ⟨inferInstance, fun j ↦ nuHalf_mem.2 j.1⟩, by rw [bestMean_nuHalf]; norm_num⟩

/-- Witness of `IsRobustUnder`: the source-ignoring KL-UCB is in `𝒞(β, N')` for every profile and
every source strategy, since it is consistent. -/
lemma klucbLearner_isRobustUnder {σ : Type*} [MeasurableSpace σ] {β : Bool → (σ → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) (ρ : ℕ → SourceSpace (Bool × σ) → Bool × σ → ℕ) :
    IsRobustUnder β ρ (klucbLearner (Bool × σ)) := by
  refine (isRobustUnder_zero_iff.2 ?_).mono fun k z hz ↦ (hβ.mem_Icc k z hz).1
  refine klucbLearner_isConsistentUnder_any (fun p hp ↦ ?_) ρ
  exact ⟨hp.1.1, hp.1.2.1⟩

/-- The sources of `nuHalfSource` have no drift. -/
lemma meanDrift_nuHalfSource (k : Bool) : meanDrift nuHalf nuHalfSource k = 0 :=
  meanDrift_eq_zero_of_le fun _ ↦ by rw [Kernel.comap_apply]

/-- The hypotheses of the three parts of [INC-P021, Theorem `thm:main`] hold together: a profile, a
size rule, a learner of the class, a Robust-Transfer, an instance of `Θ`, a suboptimal arm `a` that
satisfies ass:regular, and a best arm `j` with `β_j(δ_j) = 0`. -/
lemma main_hypotheses : ∃ (β : Bool → (Fin 1 → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool)
    (π' : PriorDataAlgorithm (Source (Bool × Fin 1)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin 1) ℝ) (a j : Bool), 2 ≤ Fintype.card Bool ∧ IsRobustnessProfile β ∧
      IsSourceStrategy ρ ∧ IsRobustUnder β ρ π ∧ IsRobustTransfer β π' ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin 1) ∧ (ν a)[id] < bestMean ν ∧
      IsTightOrNoJump β ν ν' ρ a ∧ (ν j)[id] = bestMean ν ∧ β j (meanDrift ν ν' j) = 0 := by
  have hβ : IsRobustnessProfile fun (_ : Bool) (_ : Fin 1 → ℝ) ↦ (0 : ℝ) :=
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩
  obtain ⟨π', hπ'⟩ := exists_isRobustTransfer hβ
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (nuHalf k)[id])
  exact ⟨_, fun _ ↦ constSize 0, klucbLearner _, π', nuHalf, nuHalfSource, false, j, P002.card_bool,
    hβ, fun _ ↦ isSizeRule_constSize 0, klucbLearner_isRobustUnder hβ _, hπ',
    nuHalf_mem_unitSourceInstances, false_suboptimal,
    fun i ↦ .inl (hasTightRatio_constSize_zero nuHalfSource (false, i)), hj, rfl⟩

end Incognita.P021
