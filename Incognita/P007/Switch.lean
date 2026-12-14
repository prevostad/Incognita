/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import Incognita.StochasticBandits.GravesLai

/-! # P007, `lem:gms-classes`(iii): the switching learner is not monotonic

Proof of the frozen statement `Incognita.Statements.P007.not_isMonotonic_switch` of [INC-P007,
Lemma `lem:gms-classes`(iii)], with exactly its type, following the paper's proof:

* `ae_action_switchAlgorithm`: along almost every run of `π^sw = switchAlgorithm b c`, `b` is
  pulled at round `0` and, at every round `t ≥ 1`, `b` if `X_0 ≤ 1/2` and `c` otherwise;
* `hasLaw_feedback_zero_switchAlgorithm`: the reward `X_0` has the law `ν_b`;
* `integral_pullCount_two_switchAlgorithm`: for `a ≠ b`, `E[N_a(2)] = P_{ν_b}(x > 1/2)` if `a = c`
  and `0` otherwise;
* `not_isMonotonic_switch`: at the instances `ν` (law `Ber(1/2)` at `b`, `Ber(1)` elsewhere) and
  `ν'` (`ν` with `Ber(0)` at `b`), `ν' ≼ ν` and the inequality fails at `T = 2`: the sums over the
  optimal arms (all arms but `b`) are `1/2` under `ν` and `0` under `ν'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.P007

section Switch

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- Along almost every run of the switching learner `π^sw` [INC-P007, Lemma `lem:gms-classes`],
`b` is pulled at round `0` and, at every round `n + 1`, `b` if the reward of round `0` is at most
`1/2` and `c` otherwise. -/
lemma ae_action_switchAlgorithm (b c : α) (μ : Kernel α ℝ) [IsMarkovKernel μ] :
    ∀ᵐ ω ∂(trajMeasure (StochasticBandits.switchAlgorithm b c) (Environment.bandit μ)),
      IT.action 0 ω = b ∧
        ∀ n, IT.action (n + 1) ω = if IT.feedback 0 ω ≤ 1 / 2 then b else c := by
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (StochasticBandits.switchAlgorithm b c)
    (Environment.bandit μ)).action_ae_all_eq_deterministic] with ω hω
  refine ⟨by simpa using hω 0, fun n ↦ ?_⟩
  rw [hω (n + 1)]
  simp [history_apply]

/-- Under the switching learner `π^sw`, which pulls `b` at round `0`, the reward `X_0` of round `0`
has the law `μ_b`. -/
lemma hasLaw_feedback_zero_switchAlgorithm (b c : α) (μ : Kernel α ℝ) [IsMarkovKernel μ] :
    HasLaw (IT.feedback 0) (μ b)
      (trajMeasure (StochasticBandits.switchAlgorithm b c) (Environment.bandit μ)) := by
  have h := IT.isAlgEnvSeq_trajMeasure (StochasticBandits.switchAlgorithm b c)
    (Environment.bandit μ)
  have hA : IT.action 0 =ᵐ[trajMeasure (StochasticBandits.switchAlgorithm b c)
      (Environment.bandit μ)] fun _ ↦ b := by
    filter_upwards [ae_action_switchAlgorithm b c μ] with ω hω using hω.1
  have hmap : (trajMeasure (StochasticBandits.switchAlgorithm b c) (Environment.bandit μ)).map
      (IT.action 0) = Measure.dirac b := by
    rw [Measure.map_congr hA, Measure.map_const, measure_univ, one_smul]
  have := (Learning.IsAlgEnvSeq.hasCondDistrib_feedback_bandit h 0).hasLaw_comp
  rwa [hmap, Measure.dirac_bind μ.measurable] at this

/-- Under the switching learner `π^sw` on `μ`, for an arm `a ≠ b`, the expected number of pulls
of `a` in the rounds `0` and `1` is `μ_b((1/2, ∞))` if `a = c` (the arm `c` is pulled at round `1`
exactly when `X_0 > 1/2`), and `0` otherwise. -/
lemma integral_pullCount_two_switchAlgorithm [DecidableEq α] {b c a : α} (hab : a ≠ b)
    (μ : Kernel α ℝ) [IsMarkovKernel μ] :
    ∫ ω, (pullCount IT.action a 2 ω : ℝ)
        ∂(trajMeasure (StochasticBandits.switchAlgorithm b c) (Environment.bandit μ)) =
      if a = c then (μ b).real (Set.Ioi (1 / 2)) else 0 := by
  have hae : (fun ω ↦ (pullCount IT.action a 2 ω : ℝ)) =ᵐ[trajMeasure
      (StochasticBandits.switchAlgorithm b c) (Environment.bandit μ)]
      fun ω ↦ if a = c then (IT.feedback 0 ⁻¹' Set.Ioi (1 / 2)).indicator 1 ω else 0 := by
    filter_upwards [ae_action_switchAlgorithm b c μ] with ω hω
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, pullCount_add_one, pullCount_add_one, pullCount_zero,
      hω.1, hω.2 0]
    have hba : (if b = a then 1 else 0) = 0 := ite_eq_right_iff.2 fun h ↦ absurd h.symm hab
    rw [hba, Pi.zero_apply, add_zero, zero_add]
    by_cases hY : IT.feedback 0 ω ≤ 1 / 2
    · have hY' : ω ∉ IT.feedback 0 ⁻¹' Set.Ioi (1 / 2) := fun h ↦ (not_lt.2 hY) h
      simp only [hY, ↓reduceIte, Ne.symm hab, Set.indicator_of_notMem hY', ite_self,
        Nat.cast_zero]
    · have hY' : ω ∈ IT.feedback 0 ⁻¹' Set.Ioi (1 / 2) := not_le.1 hY
      simp only [hY, ↓reduceIte, Set.indicator_of_mem hY', Pi.one_apply]
      by_cases hac : a = c
      · simp [hac]
      · simp [hac, Ne.symm hac]
  rw [integral_congr_ae hae]
  split_ifs with hac
  · rw [integral_indicator_one ((IT.measurable_feedback 0) measurableSet_Ioi)]
    exact (hasLaw_feedback_zero_switchAlgorithm b c μ).measureReal_eq (p := fun x ↦ 1 / 2 < x)
      measurableSet_Ioi
  · exact integral_zero _ _

end Switch

/-- The Bernoulli instance with mean `p` at the arm `b` and `1` at every other arm has gap `1 - p`
at `b` and `0` elsewhere. -/
lemma gap_bernoulliBandit_ite_one {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (b : α) (p : unitInterval) (x : α) :
    Bandits.gap (LMLExplore.Bandits.bernoulliBandit fun y : α ↦ if y = b then p else 1) x =
      if x = b then 1 - (p : ℝ) else 0 := by
  obtain ⟨d, hd⟩ := exists_ne b
  have hsup : (⨆ i, (LMLExplore.Bandits.bernoulliBandit
      (fun y : α ↦ if y = b then p else 1) i)[id]) = 1 := by
    simp_rw [LMLExplore.Bandits.integral_id_bernoulliBandit]
    apply le_antisymm
    · exact ciSup_le fun i ↦ by split_ifs <;> simp [p.property.2]
    · exact le_trans (by simp [hd]) (le_ciSup (Set.finite_range _).bddAbove d)
  rw [Bandits.gap, hsup, LMLExplore.Bandits.integral_id_bernoulliBandit]
  split_ifs <;> simp

/-- [INC-P007, Lemma `lem:gms-classes`(iii)] For two arms `b ≠ c`, the switching learner `π^sw`
(pull `b` at round `0`, then `b` if `X_0 ≤ 1/2` and `c` otherwise) is not monotonic on the class
`ℬ^α` of Bernoulli instances. Let `ν` have the law `Ber(1/2)` at `b` and `Ber(1)` elsewhere, and
`ν'` be `ν` with `Ber(0)` at `b`: then `ν' ≼ ν`, the optimal arms of both are the arms `a ≠ b`,
and the sum of their expected counts at `T = 2` is `P(X_0 > 1/2) = 1/2` under `ν` and `0` under
`ν'`. -/
theorem not_isMonotonic_switch {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {b c : α} (hbc : b ≠ c) :
    ¬ Incognita.StochasticBandits.IsMonotonic (Incognita.StochasticBandits.switchAlgorithm b c)
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  intro h
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  set ν := LMLExplore.Bandits.bernoulliBandit fun y : α ↦ if y = b then half else 1 with hν
  set ν' := LMLExplore.Bandits.bernoulliBandit fun y : α ↦ if y = b then 0 else 1 with hν'
  have hg := gap_bernoulliBandit_ite_one b half
  have hg' := gap_bernoulliBandit_ite_one b (0 : unitInterval)
  rw [← hν] at hg
  rw [← hν'] at hg'
  -- the expected counts of the arms `a ≠ b` at `T = 2`
  have hcount : ∀ a, a ≠ b → ∫ ω, (pullCount IT.action a 2 ω : ℝ) ∂(trajMeasure
      (StochasticBandits.switchAlgorithm b c) (Environment.bandit ν)) =
        if a = c then 1 / 2 else 0 := by
    intro a hab
    rw [integral_pullCount_two_switchAlgorithm hab, hν, LMLExplore.Bandits.bernoulliBandit_apply]
    simp only [↓reduceIte]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem half measurableSet_Ioi
      (by norm_num : (1 : ℝ) ∈ Set.Ioi (1 / 2)) (by norm_num : (0 : ℝ) ∉ Set.Ioi (1 / 2))]
  have hcount' : ∀ a, a ≠ b → ∫ ω, (pullCount IT.action a 2 ω : ℝ) ∂(trajMeasure
      (StochasticBandits.switchAlgorithm b c) (Environment.bandit ν')) = 0 := by
    intro a hab
    rw [integral_pullCount_two_switchAlgorithm hab, hν', LMLExplore.Bandits.bernoulliBandit_apply]
    simp only [↓reduceIte, bernoulliMeasure_zero]
    split_ifs <;> simp
  have hopt : ∀ a, Bandits.gap ν a = 0 → ν' a = ν a := by
    intro a ha
    have hab : a ≠ b := by
      rintro rfl
      simp only [hg, ↓reduceIte] at ha
      norm_num [half] at ha
    simp [hν, hν', LMLExplore.Bandits.bernoulliBandit_apply, hab]
  have hsub : ∀ a, 0 < Bandits.gap ν a → (ν' a)[id] ≤ (ν a)[id] := by
    intro a _
    rw [hν, hν', LMLExplore.Bandits.integral_id_bernoulliBandit,
      LMLExplore.Bandits.integral_id_bernoulliBandit]
    split_ifs
    · exact half.property.1
    · exact le_rfl
  have key := h ν (fun a ↦ ⟨_, (LMLExplore.Bandits.bernoulliBandit_apply _ a).symm⟩) ν'
    (fun a ↦ ⟨_, (LMLExplore.Bandits.bernoulliBandit_apply _ a).symm⟩) hopt hsub 2 one_le_two
  have hR : ∑ a ∈ Finset.univ.filter (fun a ↦ Bandits.gap ν' a = 0),
      ∫ ω, (pullCount IT.action a 2 ω : ℝ) ∂(trajMeasure
        (StochasticBandits.switchAlgorithm b c) (Environment.bandit ν')) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ hcount' a ?_
    rintro rfl
    simp only [Finset.mem_filter, hg', ↓reduceIte] at ha
    norm_num at ha
  have hc : c ∈ Finset.univ.filter (fun a ↦ Bandits.gap ν a = 0) := by
    simp [hg, Ne.symm hbc]
  have hL := Finset.single_le_sum (f := fun a ↦ ∫ ω, (pullCount IT.action a 2 ω : ℝ)
    ∂(trajMeasure (StochasticBandits.switchAlgorithm b c) (Environment.bandit ν)))
    (fun a _ ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _) hc
  simp only [hcount c (Ne.symm hbc), ↓reduceIte] at hL
  linarith

end Incognita.P007
