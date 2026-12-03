/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferRun

/-! # The reduction for the suboptimal arm

[INC-P002, lem:sub-reduction] (paper `P002-transfer-drift-between-laws`): the expected number of
pulls of an arm `a` at which its index exceeds a level `ℓ` is at most the expected number of sample
sizes `m < T` at which some pair `(q, q') ∈ Γ_a(ℓ)` fits in the budget `δ_T` of the horizon,
`m KL(ν̂_{a,m}, q) + N'_a KL(ν̂'_a, q') ≤ δ_T`, the empirical law `ν̂_{a,m}` being that of the first
`m` rewards of `a` in LML's i.i.d. reward stream `streamMeasure ν`. This is the paper's
`B_T ≤ ∑_s 𝟙(Φ_s ≤ δ_T)`, in expectation; dropping the source term gives `B^0_T`.

For a fixed source data `s`, the index of KL-UCB-`d`-Transfer reads the history only through the
counts of the pulls of each arm and of its rewards equal to each point of `S` (`lawStat`); along a
run, these are the number of pulls `pullCount A a t` and the counts of the observations
`armObs A R a t` of LMLExplore (`lawStat_onlineCount_history`, `lawStat_rewardCount_history`), to
which LMLExplore's counting transfer `sum_measure_action_eq_and_pullCount_armObs_le` applies.

## Main statements

* `explorationRate_mono`: `δ_t` is nondecreasing.
* `sum_measure_action_eq_and_lt_statIndex_le`: [INC-P002, lem:sub-reduction], first inequality,
  in expectation.
* `sum_measure_action_eq_and_lt_statIndex_le_vecKs`: the second inequality: the sizes `m < T` with
  `m K_S(ν̂_{a,m}, ℓ) ≤ δ_T` (`B^0_T`).

The paper counts over the values `s` of `N_a(t)` and uses the attainment of the index (lem:index);
here the level `ℓ` is strictly below the index, so a feasible pair of mean above `ℓ` exists without
it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.TransferBandits

/-- The exploration rate `δ_t` is nondecreasing in `t`. -/
lemma explorationRate_mono : Monotone explorationRate := by
  intro t u htu
  have h3 : (3 : ℝ) ≤ max (t : ℝ) 3 := le_max_right _ _
  have htu' : max (t : ℝ) 3 ≤ max (u : ℝ) 3 := max_le_max (by exact_mod_cast htu) le_rfl
  have hlog : Real.log (max (t : ℝ) 3) ≤ Real.log (max (u : ℝ) 3) :=
    Real.log_le_log (by linarith) htu'
  have hlog0 : 0 < Real.log (max (t : ℝ) 3) := Real.log_pos (by linarith)
  exact add_le_add hlog (Real.log_le_log hlog0 hlog)

variable {α : Type*} [DecidableEq α] {Ω : Type*} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {O : ℕ → Ω → Unit}

/-- Along a run, the number of pulls of `a` read by the index is LML's `pullCount`. -/
lemma onlineCount_histPairs_history (a : α) (t : ℕ) (ω : Ω) :
    onlineCount a (histPairs (history O A R t ω)) = pullCount A a t ω := by
  rw [onlineCount_eq_sum, pullCount, card_filter, sum_range]
  rfl

/-- Along a run, the number of pulls of `a` with reward `y` before round `t` is the number of
observations of `a` before round `t` equal to `y`. -/
lemma sum_ite_histPairs_history (a : α) (t : ℕ) (ω : Ω) (y : ℝ) :
    (∑ i, if (histPairs (history O A R t ω) i).1 = a ∧ (histPairs (history O A R t ω) i).2 = y
      then 1 else 0) =
      ∑ j, if LMLExplore.armObs A R a t ω j = y then 1 else 0 := by
  -- the counts of the value `y` are the sums of the rewards `𝟙(R = y)`
  calc _ = ∑ i ∈ range t, if A i ω = a then (if R i ω = y then (1 : ℕ) else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun i ↦ if A i ω = a then (if R i ω = y then (1 : ℕ) else 0) else 0)]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [histPairs, history, Round.action, Round.feedback]
        by_cases h1 : A i ω = a <;> by_cases h2 : R i ω = y <;> simp [h1, h2]
    _ = ∑ j, LMLExplore.armObs A (fun i ω ↦ if R i ω = y then (1 : ℕ) else 0) a t ω j :=
        (LMLExplore.sum_armObs (A := A) (fun i ω ↦ if R i ω = y then (1 : ℕ) else 0) a t ω).symm
    _ = ∑ j, if LMLExplore.armObs A R a t ω j = y then 1 else 0 := by
        simp only [LMLExplore.armObs_def]

variable {S : Finset ℝ} [MeasurableSpace α]

/-- The counts of the values `z ∈ S` among `m` reals are a measurable function of them. -/
lemma measurable_sum_ite_eq (m : ℕ) :
    Measurable fun (y : Fin m → ℝ) (z : S) ↦ ∑ j, if y j = (z : ℝ) then 1 else 0 :=
  measurable_pi_iff.2 fun z ↦ Finset.measurable_sum (M := ℕ) _ fun j _ ↦
    Measurable.ite ((measurableSet_singleton (z : ℝ)).preimage (measurable_pi_apply j))
      measurable_const measurable_const

variable [Fintype α] [MeasurableSingletonClass α] {𝓕 : Set (S → ℝ)} {L : α → ℝ} {s : Source α}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ}

omit [DecidableEq α] in
/-- **The reduction for the suboptimal arm** [INC-P002, lem:sub-reduction], first inequality, in
expectation. Along a run of any algorithm against the bandit `ν` (for example a section of
KL-UCB-`d`-Transfer at the source data `s`), the expected number of rounds `t ∈ [K, T)` at which
`a` is pulled while its index `U_a(t)` exceeds `ℓ` is at most the expected number of sizes `m < T`
at which some pair `(q, q') ∈ Γ_a(ℓ)` has `m KL(ν̂_{a,m}, q) + N'_a KL(ν̂'_a, q') ≤ δ_T`, where
`ν̂_{a,m}` is the empirical law of the first `m` rewards of `a` in the stream `streamMeasure ν`
and `N'_a`, `ν̂'_a` are read on `s`. -/
lemma sum_measure_action_eq_and_lt_statIndex_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a : α) (ℓ : ℝ) (T : ℕ) :
    ∑ t ∈ Ico (Fintype.card α) T, P {ω | A t ω = a ∧
      (ℓ : EReal) < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a} ≤
    ∑ m ∈ range T, Bandits.streamMeasure ν {x | ∃ pr ∈ altPairs 𝓕 (L a) ℓ,
      (m : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range m, if x j a = (z : ℝ) then 1 else 0) m)
        pr.1 +
      (s.1 a : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 a),
        if s.2 a j = (z : ℝ) then 1 else 0) (s.1 a)) pr.2 ≤
          ENNReal.ofReal (explorationRate T)} := by
  classical
  -- the source term, fixed
  set B : (S → ℝ) → ℝ≥0∞ := fun q' ↦ (s.1 a : ℝ≥0∞) * vecKL (empVec (fun z : S ↦
    ∑ j ∈ range (s.1 a), if s.2 a j = (z : ℝ) then 1 else 0) (s.1 a)) q' with hB
  -- the event on `m` observations: some pair of `Γ_a(ℓ)` fits in the budget of the horizon
  set p : (m : ℕ) → (Fin m → ℝ) → Prop := fun m y ↦ ∃ pr ∈ altPairs 𝓕 (L a) ℓ,
    (m : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j, if y j = (z : ℝ) then 1 else 0) m) pr.1 + B pr.2 ≤
      ENNReal.ofReal (explorationRate T) with hp_def
  have hp m : Measurable (p m) :=
    (measurable_of_countable (fun cnt : S → ℕ ↦ ∃ pr ∈ altPairs 𝓕 (L a) ℓ,
      (m : ℝ≥0∞) * vecKL (empVec cnt m) pr.1 + B pr.2 ≤
        ENNReal.ofReal (explorationRate T))).comp (measurable_sum_ite_eq m)
  calc ∑ t ∈ Ico (Fintype.card α) T, P {ω | A t ω = a ∧
      (ℓ : EReal) < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a}
  _ ≤ ∑ t ∈ Ico (Fintype.card α) T, P {ω | A t ω = a ∧
      p (pullCount A a t ω) (LMLExplore.armObs A R a t ω)} := by
    refine sum_le_sum fun t ht ↦ measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    refine ⟨hω.1, ?_⟩
    -- a feasible pair of the index with a mean above `ℓ`
    have hω2 := hω.2
    simp only [statIndex, lawIndex] at hω2
    obtain ⟨b, ⟨pr, hpr, rfl⟩, hb⟩ := lt_sSup_iff.1 hω2
    obtain ⟨hq, hq', hd, hbud⟩ := hpr
    refine ⟨pr, ⟨hq, hq', EReal.coe_le_coe_iff.1 hb.le, hd⟩, le_trans (le_of_eq ?_)
      (hbud.trans (ENNReal.ofReal_le_ofReal (explorationRate_mono (mem_Ico.1 ht).2.le)))⟩
    simp only [lawStat, sourceCount, onlineCount_histPairs_history, hB]
    congr 4
    funext z
    convert (sum_ite_histPairs_history a t ω z).symm
  _ ≤ ∑ t ∈ range T, P {ω | A t ω = a ∧
      p (pullCount A a t ω) (LMLExplore.armObs A R a t ω)} :=
    sum_le_sum_of_subset fun t ht ↦ mem_range.2 (mem_Ico.1 ht).2
  _ ≤ ∑ m ∈ range T, Bandits.streamMeasure ν {x | p m fun i ↦ x i a} :=
    LMLExplore.sum_measure_action_eq_and_pullCount_armObs_le h a T hp
  _ = _ := by
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [hp_def, hB, Finset.sum_range]

omit [DecidableEq α] in
/-- **The reduction for the suboptimal arm** [INC-P002, lem:sub-reduction], second inequality, in
expectation. Along a run of any algorithm against the bandit `ν`, the expected number of rounds
`t ∈ [K, T)` at which `a` is pulled while its index `U_a(t)` exceeds `ℓ` is at most the expected
number of sizes `m < T` with `m K_S(ν̂_{a,m}, ℓ) ≤ δ_T` (the paper's `B^0_T`): drop the source term
and the constraint on `d`. -/
lemma sum_measure_action_eq_and_lt_statIndex_le_vecKs
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a : α) (ℓ : ℝ) (T : ℕ) :
    ∑ t ∈ Ico (Fintype.card α) T, P {ω | A t ω = a ∧
      (ℓ : EReal) < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a} ≤
    ∑ m ∈ range T, Bandits.streamMeasure ν {x | (m : ℝ≥0∞) * vecKs S
      (empVec (fun z : S ↦ ∑ j ∈ range m, if x j a = (z : ℝ) then 1 else 0) m) ℓ ≤
        ENNReal.ofReal (explorationRate T)} := by
  refine le_trans (sum_measure_action_eq_and_lt_statIndex_le h a ℓ T) ?_
  refine sum_le_sum fun m _ ↦ measure_mono fun x hx ↦ ?_
  obtain ⟨pr, hpr, hx⟩ := hx
  refine le_trans ?_ (le_self_add.trans hx)
  have hmem : pr.1 ∈ {q ∈ probVecs S | ℓ ≤ vecMean q} := ⟨hpr.1, hpr.2.2.1⟩
  gcongr
  exact biInf_le _ hmem

end Incognita.TransferBandits
