/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

/-! # P007, `lem:gms-classes`(i): the uniform learner is pairwise symmetric and monotonic

Proof of the frozen statement
`Incognita.Statements.P007.uniform_isPairwiseSymmetricOptimal_isMonotonic` [INC-P007, Lemma
`lem:gms-classes`(i)], with exactly its type. Under `π^u`, on every instance, the actions are
i.i.d. uniform (LML's `hasLaw_action_const`, `iIndepFun_action_const`), so the sequence of actions
has the law `⨂_n Unif(α)` (`map_actions_uniform`), which does not depend on the instance and is
invariant under the transposition `(a a')` of the arms (`map_swap_infinitePi`). The pair
`(N_a(T), N_{a'}(T))` is a function of the actions that this transposition turns into
`(N_{a'}(T), N_a(T))`: pairwise symmetry. Each `E[N_a(T)]` is the same on every instance
(`integral_pullCount_uniform`), and the optimal arms of `ν` stay optimal in every `ν' ≼ ν`
(`gap_eq_zero_of_le`): monotonicity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.P007

section Lemmas

variable {α : Type*} [Finite α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- Under the uniform learner, on every instance, the sequence of actions has the law
`⨂_n Unif(α)`. -/
lemma map_actions_uniform (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    (trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ) (Environment.bandit ν)).map
      (fun ω n ↦ IT.action n ω) =
        Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α) := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.const (uniformOn (Set.univ : Set α)) :
    Algorithm Unit α ℝ) (Environment.bandit ν)
  exact ((iIndepFun_iff_hasLaw_Pi_infinitePi (fun n ↦ h.hasLaw_action_const n)
    (measurable_pi_iff.2 h.measurable_action).aemeasurable).1 h.iIndepFun_action_const).map_eq

omit [DecidableEq α] in
/-- The law `⨂_n Unif(α)` is invariant under a permutation of the arms applied to every entry. -/
lemma map_swap_infinitePi (σ : α ≃ α) :
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)).map (fun w n ↦ σ (w n)) =
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α) := by
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_finite _)]
  simp_rw [σ.map_uniformOn_univ]

omit [Finite α] [Nonempty α] in
/-- The count of an arm in a sequence of arms is a measurable function of the sequence. -/
lemma measurable_pullCount_coord (a : α) (T : ℕ) :
    Measurable fun w : ℕ → α ↦ pullCount (fun n w ↦ w n) a T w :=
  measurable_pullCount (fun n ↦ measurable_pi_apply n) a T

/-- Under the uniform learner, the law of `(N_a(T), N_{a'}(T))` is its law under `⨂_n Unif(α)`,
the actions being the coordinates. -/
lemma map_pullCount_pair_uniform (ν : Kernel α ℝ) [IsMarkovKernel ν] (a a' : α) (T : ℕ) :
    (trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ) (Environment.bandit ν)).map
        (fun ω ↦ (pullCount IT.action a T ω, pullCount IT.action a' T ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)).map
        (fun w ↦ (pullCount (fun n w ↦ w n) a T w, pullCount (fun n w ↦ w n) a' T w)) := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ)
    (Environment.bandit ν)
  rw [← map_actions_uniform ν, Measure.map_map
    ((measurable_pullCount_coord a T).prodMk (measurable_pullCount_coord a' T))
    (measurable_pi_iff.2 h.measurable_action)]
  rfl

/-- Under the uniform learner, `E[N_a(T)]` is its expectation under `⨂_n Unif(α)`, on every
instance. -/
lemma integral_pullCount_uniform (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (T : ℕ) :
    ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ) (Environment.bandit ν)) =
      ∫ w, (pullCount (fun n w ↦ w n) a T w : ℝ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)) := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ)
    (Environment.bandit ν)
  rw [← map_actions_uniform ν]
  exact (integral_map (f := fun w : ℕ → α ↦ (pullCount (fun n w ↦ w n) a T w : ℝ))
    (measurable_pi_iff.2 h.measurable_action).aemeasurable
    (measurable_from_nat.comp (measurable_pullCount_coord a T)).aestronglyMeasurable).symm

omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- If `ν' ≼ ν` (the optimal arms of `ν` keep their laws, the other arms do not gain mean), every
optimal arm of `ν` is optimal in `ν'`. -/
lemma gap_eq_zero_of_le {ν ν' : Kernel α ℝ} (hopt : ∀ a, Bandits.gap ν a = 0 → ν' a = ν a)
    (hsub : ∀ a, 0 < Bandits.gap ν a → (ν' a)[id] ≤ (ν a)[id]) {a : α}
    (ha : Bandits.gap ν a = 0) : Bandits.gap ν' a = 0 := by
  have hm : (⨆ i, (ν i)[id]) = (ν a)[id] := sub_eq_zero.1 ha
  have hle : ∀ i, (ν' i)[id] ≤ (ν a)[id] := fun i ↦ by
    rcases (Bandits.gap_nonneg (ν := ν) (a := i)).eq_or_lt with h0 | h0
    · rw [hopt i h0.symm]
      exact (le_ciSup (Set.finite_range fun j ↦ (ν j)[id]).bddAbove i).trans_eq hm
    · exact (hsub i h0).trans
        ((le_ciSup (Set.finite_range fun j ↦ (ν j)[id]).bddAbove i).trans_eq hm)
  have hsup : (⨆ i, (ν' i)[id]) = (ν a)[id] := by
    refine le_antisymm (ciSup_le hle) ?_
    rw [← hopt a ha]
    exact le_ciSup (Set.finite_range fun j ↦ (ν' j)[id]).bddAbove a
  rw [Bandits.gap, hsup, hopt a ha, sub_self]

end Lemmas

/-- [INC-P007, Lemma `lem:gms-classes`(i)] The uniform learner `π^u` is pairwise symmetric for
optimal arms and monotonic on every class. -/
theorem uniform_isPairwiseSymmetricOptimal_isMonotonic {α : Type*}
    [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) :
    Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
        (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E ∧
      Incognita.StochasticBandits.IsMonotonic
        (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E := by
  constructor
  · intro ν _ _ a a' _ _ _ T _
    rw [map_pullCount_pair_uniform ν a a' T, map_pullCount_pair_uniform ν a' a T]
    conv_lhs => rw [← map_swap_infinitePi (Equiv.swap a a')]
    rw [Measure.map_map ((measurable_pullCount_coord a T).prodMk (measurable_pullCount_coord a' T))
      (Measurable.of_eval (f := fun (w : ℕ → α) (n : ℕ) ↦ Equiv.swap a a' (w n))
        fun n ↦ (measurable_of_finite _).comp (measurable_pi_apply n))]
    congr 1
    funext w
    simp [pullCount, Equiv.swap_apply_eq_iff]
  · intro ν _ ν' _ _ _ hopt hsub T _
    simp_rw [integral_pullCount_uniform]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_)
      fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact gap_eq_zero_of_le hopt hsub ha

end Incognita.P007
