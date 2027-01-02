/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MaskedHistory
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # A batched learner on an array without its unread rewards

Let `alg` be a learner whose policies at the rounds `n < M` see the rewards of the rounds `< r`
only. In LML's array model, replace the rewards that `alg` does not read in the first `r` rounds by
a constant `y₀`. The actions of the first `M` rounds on the new array have the same law as in a run
of `alg` against the bandit (`identDistrib_action_truncate`). So these actions can be computed from
the rewards read in the first `r` rounds. It is used for the verdicts of [INC-P019, Definition
`def:unlift`].

The actions of the two arrays are not equal in general: the two histories give the same policy, but
`ArrayModel.algFunction` is a choice of a function for each history.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Bandits

open scoped unitInterval

namespace Incognita.BatchedBandits

variable {𝓐 𝓡 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓡] [Nonempty 𝓐]
  [StandardBorelSpace 𝓐]

/-- The image by `ArrayModel.algFunction` of a history and of an independent uniform variable has
the law given by the policy, conditionally on the history. -/
lemma hasCondDistrib_algFunction (alg : Algorithm Unit 𝓐 𝓡) (n : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Hist Unit 𝓐 𝓡 n}
    {U : Ω → I} (hH : Measurable H) (hU : HasLaw U volume P) (hind : U ⟂ᵢ[P] H) :
    HasCondDistrib (fun ω ↦ ArrayModel.algFunction alg n (H ω) (U ω)) H
      ((alg.policy n).sectL ()) P := by
  have hU' : HasCondDistrib U (fun ω ↦ (H ω, H ω)) (Kernel.const _ volume) P :=
    (hind.symm.comp (measurable_id.prodMk measurable_id) measurable_id).hasCondDistrib_const
      (by fun_prop) hU
  have h := ((hasCondDistrib_self (X := H) (by fun_prop)).compProd hU').comp_left
    (ArrayModel.measurable_algFunction alg n)
  have h_ker : (alg.policy n).sectL () = (Kernel.id ⊗ₖ Kernel.const _ volume).map
      (Function.uncurry (ArrayModel.algFunction alg n)) := by
    ext h s hs
    rw [Kernel.sectL_apply, Kernel.map_apply' _ (ArrayModel.measurable_algFunction alg n) _ hs,
      Kernel.compProd_apply (ArrayModel.measurable_algFunction alg n hs), Kernel.id_apply]
    simp only [Kernel.const_apply]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left
        (ArrayModel.measurable_algFunction alg n hs)), ← ArrayModel.algFunction_map alg n h,
      Measure.map_apply (by fun_prop) hs]
    rfl
  rw [h_ker]
  exact h

variable [DecidableEq 𝓐] [Countable 𝓐]

/-- **The actions of a batched learner on an array without its unread rewards.** If the policies of
`alg` at the rounds `n < M` see the rewards of the rounds `< r` only, then the actions of the first
`M` rounds keep their law when the rewards of the array that are not read in the first `r` rounds
are replaced by `y₀`. -/
lemma identDistrib_action_truncate [StandardBorelSpace 𝓡] [Nonempty 𝓡] (alg : Algorithm Unit 𝓐 𝓡)
    (ν : Kernel 𝓐 𝓡) [IsMarkovKernel ν] {r M : ℕ} (halg : ∀ n < M, SeesRewardsUpTo alg n r)
    (y₀ : 𝓡) {τ : ArrayModel.ProbSpace 𝓐 𝓡 → ArrayModel.ProbSpace 𝓐 𝓡}
    (hτ : τ = fun ω ↦ (ω.1, fun i a ↦
      if i < pullCount (ArrayModel.action alg) a r ω then ω.2 i a else y₀)) :
    IdentDistrib (fun ω (i : Fin M) ↦ ArrayModel.action alg i (τ ω))
      (fun ω (i : Fin M) ↦ IT.action i ω) (ArrayModel.arrayMeasure ν)
      (trajMeasure alg (Environment.bandit ν)) := by
  have hτ1 (ω) : (τ ω).1 = ω.1 := by rw [hτ]
  have hτ2 (ω i a) : (τ ω).2 i a =
      if i < pullCount (ArrayModel.action alg) a r ω then ω.2 i a else y₀ := by rw [hτ]
  have hτm : Measurable τ := by
    rw [hτ]
    refine measurable_fst.prodMk (.of_eval fun i ↦ .of_eval fun a ↦ Measurable.ite
      (measurableSet_lt measurable_const
        (measurable_pullCount (ArrayModel.measurable_action alg) a r)) ?_ measurable_const)
    fun_prop
  -- below `r` the two histories agree
  have hH {n : ℕ} (hn : n ≤ r) (ω) : ArrayModel.hist alg (τ ω) n = ArrayModel.hist alg ω n :=
    (ArrayModel.hist_congr alg n (fun i _ ↦ by rw [hτ1]) fun i a hi ↦ by
      rw [hτ2, ite_eq_left (hi.trans_le (pullCount_mono a hn ω))]).symm
  have hN (ω a) : pullCount (ArrayModel.action alg) a r (τ ω) =
      pullCount (ArrayModel.action alg) a r ω := by
    rw [ArrayModel.pullCount_action_eq, ArrayModel.pullCount_action_eq, hH le_rfl]
  -- the history before `n` does not depend on the seeds from `n` on
  let c (n : ℕ) (v : (Fin n → I) × (ℕ → 𝓐 → 𝓡)) : ArrayModel.ProbSpace 𝓐 𝓡 :=
    (fun i ↦ if h : i < n then v.1 ⟨i, h⟩ else 0, v.2)
  have hcut (n : ℕ) (ω : ArrayModel.ProbSpace 𝓐 𝓡) :
      ArrayModel.hist alg (τ (c n (fun i ↦ ω.1 i, ω.2))) n = ArrayModel.hist alg (τ ω) n := by
    have h0 {m : ℕ} (hm : m ≤ n) :
        ArrayModel.hist alg (c n (fun i ↦ ω.1 i, ω.2)) m = ArrayModel.hist alg ω m :=
      ArrayModel.hist_congr alg m (fun i hi ↦ by simp [c, hi.trans_le hm]) fun _ _ _ ↦ rfl
    rcases le_total n r with h | h
    · rw [hH h, hH h, h0 le_rfl]
    · refine ArrayModel.hist_congr alg n (fun i hi ↦ by simp [hτ1, c, hi]) fun i a _ ↦ ?_
      rw [hτ2, hτ2, ArrayModel.pullCount_action_eq, ArrayModel.pullCount_action_eq, h0 h]
  have hind (n : ℕ) : (fun ω : ArrayModel.ProbSpace 𝓐 𝓡 ↦ ω.1 n) ⟂ᵢ[ArrayModel.arrayMeasure ν]
      fun ω ↦ ArrayModel.hist alg (τ ω) n := by
    have h : IndepFun (fun u : ℕ → I ↦ u n) (fun u (i : Fin n) ↦ u i)
        (Measure.infinitePi fun _ ↦ volume) := by
      refine (iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun_of_measurable_iSup_comap
        (fun _ ↦ measurable_pi_apply _) (S := Set.Iio n) (by simp) ?_
      rw [measurable_iff_comap_le, MeasurableSpace.comap_pi]
      exact iSup_le fun i ↦ le_iSup₂_of_le (i : ℕ) (Set.mem_Iio.2 i.isLt) le_rfl
    have hc : Measurable (c n) :=
      .prodMk (.of_eval fun i ↦ by split_ifs <;> fun_prop) measurable_snd
    exact ((h.fst_prod (ν := streamMeasure ν) (by fun_prop) (by fun_prop)).comp measurable_id
      ((ArrayModel.measurable_hist alg n).comp (hτm.comp hc))).congr .rfl (ae_of_all _ (hcut n))
  have hhist (n : ℕ) : history (noObs _) (fun n ω ↦ ArrayModel.action alg n (τ ω))
      (fun n ω ↦ ArrayModel.reward alg n (τ ω)) n = fun ω ↦ ArrayModel.hist alg (τ ω) n :=
    funext fun ω ↦ (ArrayModel.hist_eq_history alg (τ ω) n).symm
  let envM : Environment Unit 𝓐 𝓡 :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r then (Environment.bandit ν).feedback n else
        Kernel.const _ (Measure.dirac y₀)
      isMarkovKernel_feedback := fun n ↦ by split_ifs <;> infer_instance }
  have hlt : ∀ n < r, envM.feedback n = (Environment.bandit ν).feedback n :=
    fun n hn ↦ by simp [envM, hn]
  have hge : ∀ n, r ≤ n → envM.feedback n = Kernel.const _ (Measure.dirac y₀) :=
    fun n hn ↦ by simp [envM, not_lt.2 hn]
  have hA (n) : Measurable fun ω ↦ ArrayModel.action alg n (τ ω) :=
    (ArrayModel.measurable_action alg n).comp hτm
  have hY (n) : Measurable fun ω ↦ ArrayModel.reward alg n (τ ω) :=
    (ArrayModel.measurable_reward alg n).comp hτm
  have h1 : IsAlgEnvSeqUntil (noObs _) (fun n ω ↦ ArrayModel.action alg n (τ ω))
      (fun n ω ↦ ArrayModel.reward alg n (τ ω)) alg envM (ArrayModel.arrayMeasure ν) M := by
    refine ⟨fun _ ↦ measurable_const, hA, hY, fun n _ ↦ hasCondDistrib_unit
      (measurable_history (fun _ ↦ measurable_const) hA hY n).aemeasurable _ _, fun n _ ↦ ?_,
      fun n _ ↦ ?_⟩
    · refine hasCondDistrib_prodMk_right_unique_iff.2 ?_
      rw [hhist]
      simp only [ArrayModel.action_eq, hτ1]
      exact hasCondDistrib_algFunction alg n ((ArrayModel.measurable_hist alg n).comp hτm)
        (ArrayModel.hasLaw_fst_apply_arrayMeasure ν n) (hind n)
    · simp only [hhist]
      rcases lt_or_ge n r with hn | hn
      · have h2 := ArrayModel.hasCondDistrib_reward alg ν n
        simp only [← ArrayModel.hist_eq_history] at h2
        have e1 (ω) : ArrayModel.action alg n (τ ω) = ArrayModel.action alg n ω := by
          simp only [ArrayModel.action_eq, hH hn.le, hτ1]
        have e2 (ω) : ArrayModel.reward alg n (τ ω) = ArrayModel.reward alg n ω := by
          simp only [ArrayModel.reward, hH (show n + 1 ≤ r from hn)]
        simp only [hlt n hn, e1, e2, hH hn.le]
        exact h2
      · have e (ω) : ArrayModel.reward alg n (τ ω) = y₀ := by
          rw [ArrayModel.reward_eq', hτ2, ite_eq_right (not_lt.2 ?_)]
          rw [← ArrayModel.pullCount_action_eq, ← hN]
          exact pullCount_mono _ hn _
        simp only [hge n hn, e]
        exact hasCondDistrib_const_dirac ((((ArrayModel.measurable_hist alg n).comp hτm).prodMk
          measurable_const).prodMk (hA n)) y₀
  have h2 := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).isAlgEnvSeqUntil_ite_lt y₀
    halg hlt hge
  have hm : Measurable fun (h : Hist Unit 𝓐 𝓡 M) i ↦ (h i).action :=
    .of_eval fun i ↦ Round.measurable_action.comp (measurable_pi_apply i)
  exact (IdentDistrib.mk (measurable_history h1.measurable_obs h1.measurable_action
    h1.measurable_feedback M).aemeasurable (measurable_history h2.measurable_obs
      h2.measurable_action h2.measurable_feedback M).aemeasurable
        (h1.map_history.trans h2.map_history.symm)).comp hm

end Incognita.BatchedBandits
