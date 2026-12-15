/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.MainLower

/-! # P011, `lem:prefix`: counts and regret are profiles in `𝓜_0`

[INC-P011, Lemma `lem:prefix`]: for a learner `π ∈ 𝓜_0`, the expected counts and the regret are
profiles. The proof is that of the paper: in `𝓜_0` the policies of the rounds up to the end of
batch `ℓ + 1` depend on the grid only through its first `ℓ` ends (Step 2,
`Incognita.P011.policy_eq_of_t_eq`), and the law of the history of the first `t` rounds depends
only on the policies of these rounds (Step 3, LML's `IsAlgEnvSeq.isAlgEnvSeqUntil_of_policy_eq`
and `IsAlgEnvSeqUntil.map_history`), of which the counts are functions (Step 4).

## Main statements

* `Incognita.P011.integral_pullCount_eq_of_policy_eq`: two algorithms with the same policies at
  the rounds `n < t` have the same expected counts at `t`.
* `Incognita.P011.prefix_profile`: the frozen statement `Incognita.Statements.P011.prefix_profile`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

section Policies

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P011, proof of Lemma `lem:prefix`, Steps 3–4] If two algorithms have the same policies at
the rounds `n < t`, the expected counts `E[N_a(t)]` are the same under both, in every
environment: the history of the first `t` rounds has the same law, and `N_a(t)` is a function of
it. -/
lemma integral_pullCount_eq_of_policy_eq {alg alg' : Algorithm Unit α ℝ}
    (e : Environment Unit α ℝ) {t : ℕ} (h : ∀ n < t, alg.policy n = alg'.policy n) (a : α) :
    ∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure alg e) =
      ∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure alg' e) := by
  have h1 := ((IT.isAlgEnvSeq_trajMeasure alg e).isAlgEnvSeqUntil_of_policy_eq h).map_history
  have h2 := (IT.isAlgEnvSeq_trajMeasure alg' e).map_history t
  have hmeas : Measurable (history IT.obs IT.action IT.feedback t :
      (ℕ → Round Unit α ℝ) → Hist Unit α ℝ t) :=
    measurable_history IT.measurable_obs IT.measurable_action IT.measurable_feedback t
  have hf : Measurable (fun h : Hist Unit α ℝ t ↦ (pullCount' t h a : ℝ)) :=
    measurable_from_nat.comp (measurable_pullCount' t a)
  simp_rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
  rw [← integral_map hmeas.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hmeas.aemeasurable hf.aestronglyMeasurable, h1, h2]

omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- [INC-P011, proof of Lemma `lem:prefix`, Step 2] Let `π ∈ 𝓜_0` and two grids `g, g'` with the
same ends `t 1, …, t ℓ`. Then `π^g` and `π^(g')` have the same policies at the (0-based) rounds
`n < t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1))`: such a round is in the same batch `ℓ' + 1 ≤ ℓ + 1` of
both grids, and the two grids share their first `ℓ'` ends. -/
lemma policy_eq_of_t_eq {K : ℕ} {π : Grid K → Algorithm Unit α ℝ} (hπ : InfoModel (0 : ℕ∞) π)
    {g g' : Grid K} {ℓ : ℕ} (hgg' : ∀ j, 1 ≤ j → j ≤ ℓ → g.t j = g'.t j) {t : ℕ}
    (ht : t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1))) :
    ∀ n < t, (π g).policy n = (π g').policy n := by
  have hgg'0 : ∀ j ≤ ℓ, g.t j = g'.t j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact hgg' j hj0 hj
  intro n hn
  have hb := g.one_le_batchOf n
  set ℓ' := g.batchOf n - 1 with hℓ'
  have hbeq : g.batchOf n = ℓ' + 1 := by omega
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hbeq
  have hle : ℓ' ≤ ℓ := by
    by_contra hlt
    have := g.strictMono.monotone (show ℓ + 1 ≤ ℓ' by omega)
    have := le_min_iff.1 ht
    omega
  have hbeq' : g'.batchOf n = ℓ' + 1 := by
    refine g'.batchOf_eq_iff.2 ⟨by rw [← hgg'0 ℓ' hle]; exact h1, ?_⟩
    rcases hle.lt_or_eq with hlt | rfl
    · rw [← hgg'0 (ℓ' + 1) hlt]
      exact h2
    · exact hn.trans_le (min_le_right _ _ |>.trans' ht)
  refine hπ.policy_eq g g' ℓ' n hbeq hbeq' fun j hj hjℓ ↦ hgg' j hj ?_
  have : j ≤ ℓ' := by exact_mod_cast (by simpa using hjℓ : (j : ℕ∞) ≤ ℓ')
  omega

end Policies

/-- [INC-P011, Lemma `lem:prefix`] Let `π ∈ 𝓜_0`, `ν ∈ 𝒫` and `a` an arm. Then the families
`(t ↦ E_(ν, π^g)[N_a(t)])_g` and `(t ↦ R_(ν, π^g)(t))_g` are profiles. The hypotheses `K ≥ 2` and
`ν ∈ 𝒫` are not used. -/
theorem prefix_profile {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.BatchedBandits.unitBandits α) (a : α) :
    Incognita.BatchedBandits.IsProfile
      (fun (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (t : ℕ) ↦
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) ∧
    Incognita.BatchedBandits.IsProfile
      (fun (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (t : ℕ) ↦
        ∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) := by
  refine ⟨⟨fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _,
    fun g ↦ (monotone_integral_pullCount IT.measurable_action _ a).monotoneOn _,
    fun g g' ℓ hgg' t _ ht ↦ integral_pullCount_eq_of_policy_eq _
      (policy_eq_of_t_eq hπ hgg' ht) a⟩,
    ⟨fun _ _ _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    fun g ↦ (monotone_regret IT.measurable_action _ ν).monotoneOn _,
    fun g g' ℓ hgg' t _ ht ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [integral_pullCount_eq_of_policy_eq _ (policy_eq_of_t_eq hπ hgg' ht) c]⟩⟩

end Incognita.P011
