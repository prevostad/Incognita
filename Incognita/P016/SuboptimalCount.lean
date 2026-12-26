/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.OptimalArm
public import Incognita.P013.SuboptimalArm
public import Incognita.P013.TypesDeviation
public import Incognita.P016.OptimalIndex
public import Incognita.TransferBandits.CappedTransferEvents
public import Incognita.TransferBandits.UnitStacks

/-! # P016: the rounds where the index of the suboptimal arm is high

`high_index_count` [INC-P016, Lemma `lem:sub`(a)]: almost surely, the rounds `K ≤ t < T` at which
the suboptimal arm `a` is pulled with an index at least `μ⋆ - σ_t` are at most `Σ_T`. The proof is
that of the paper: the index is attained by a pair of laws (`programme_le_of_le_lawIndex`), which
is admissible in `Φ^{M_t}_s` for the number `s ≤ t` of pulls of `a`, since `(σ_t)` is nonincreasing,
and at most one round has a given number of previous pulls.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Bandits.ArrayModel Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- [INC-P016, proof of Lemma `lem:sub`(a)] If the index computed from `n` target and `n'` source
values is at least `μ`, then the programme with the weights `n` and `n'` is at most the rate, also
at a lower level, for a larger drift bound and at a larger rate: the index is attained. -/
lemma programme_le_of_le_lawIndex {S : Finset ℝ} {𝓖 : Set (S → ℝ)} (h𝓖 : IsTestClass 𝓖)
    {r r' : S → ℝ} (hr : ∀ y, 0 ≤ r y) (hr' : ∀ y, 0 ≤ r' y) {n n' : ℕ} {l l' μ μ' δ δ' : ℝ}
    (h : (μ : EReal) ≤ lawIndex 𝓖 l n r n' r' δ) (hl : l ≤ l') (hμ : μ' ≤ μ) (hδ : δ ≤ δ') :
    programme 𝓖 l' r r' μ' n n' ≤ ENNReal.ofReal δ' := by
  set C : Set ((S → ℝ) × (S → ℝ)) := {p | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
    ipm 𝓖 p.1 p.2 ≤ l ∧ (n : ℝ≥0∞) * vecKL r p.1 + (n' : ℝ≥0∞) * vecKL r' p.2 ≤ ENNReal.ofReal δ}
  have hC : IsCompact C := by
    set F : Set ((S → ℝ) × (S → ℝ)) := {p | p ∈ probVecs S ×ˢ probVecs S ∧ ipm 𝓖 p.1 p.2 ≤ l}
    have h1 : IsCompact F := (isCompact_probVecs.prod isCompact_probVecs).inter_right
      (isClosed_le (continuous_ipm h𝓖) continuous_const)
    have hr1 : ContinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ (n : ℝ≥0∞) * vecKL r p.1) F :=
      (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n)).comp_continuousOn
        ((P002.continuousOn_vecKL_of_nonneg hr).comp continuous_fst.continuousOn
          fun p hp ↦ hp.1.1)
    have hr2 : ContinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ (n' : ℝ≥0∞) * vecKL r' p.2) F :=
      (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n')).comp_continuousOn
        ((P002.continuousOn_vecKL_of_nonneg hr').comp continuous_snd.continuousOn
          fun p hp ↦ hp.1.2)
    convert (hr1.add hr2).lowerSemicontinuousOn.isCompact_inter_preimage_Iic h1
      (ENNReal.ofReal δ) using 1
    ext p
    simp only [C, F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
      Set.mem_Iic]
    tauto
  have hne : C.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have h1 : lawIndex 𝓖 l n r n' r' δ = sSup ((fun p : (S → ℝ) × (S → ℝ) ↦
      ((vecMean p.1 : ℝ) : EReal)) '' C) := rfl
    rw [h1, h0, Set.image_empty, sSup_empty, le_bot_iff] at h
    exact EReal.coe_ne_bot μ h
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn hne
    (continuous_vecMean.comp continuous_fst).continuousOn
  have hμp : μ ≤ vecMean p.1 := by
    refine EReal.coe_le_coe_iff.1 (h.trans (sSup_le ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hmax hq)
  refine (iInf₂_le p ⟨hp.1, hp.2.1, hμ.trans hμp, hp.2.2.1.trans hl⟩).trans ?_
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact hp.2.2.2.trans (ENNReal.ofReal_le_ofReal hδ)

section Run

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Along a run of a section of Capped-Transfer, every arm has been pulled after the first `K`
rounds, almost surely: the arm of a round `n < K` is `(Fintype.equivFin α).symm n`. -/
lemma ae_forall_one_le_pullCount [DecidableEq α] {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {L : α → ℝ} {S : CappedSchedule} {w : RoundingSeed α} {s : Source α} {alg : Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (seededCapped h𝓕 L S w).policy n (s, x)) :
    ∀ᵐ ω ∂(arrayMeasure ν), ∀ (k : α) (t : ℕ), Fintype.card α ≤ t →
      1 ≤ pullCount (action alg) k t ω := by
  have h (n : Fin (Fintype.card α)) : ∀ᵐ ω ∂(arrayMeasure ν),
      action alg n ω = (Fintype.equivFin α).symm n := by
    refine ((isAlgEnvSeq_arrayMeasure alg ν).hasCondDistrib_action n).ae_mem
      (measurableSet_singleton _) fun x ↦ ?_
    have hx : alg.policy n x = (seededCapped h𝓕 L S w).policy n (s, histPairs x.1) :=
      halg n (histPairs x.1)
    rw [hx, seededCapped_policy, keptPolicyMeasure, dite_eq_left n.isLt]
    exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  filter_upwards [ae_all_iff.2 h] with ω hω k t ht
  have hk : action alg (Fintype.equivFin α k) ω = k := by simp [hω]
  exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_range.2 ((Fintype.equivFin α k).isLt.trans_le ht), hk⟩⟩

end Run

/-- [INC-P016, Lemma `lem:sub`(a)] The rounds `K ≤ t < T` at which the suboptimal arm `a` is pulled
with an index at least `μ⋆ - σ_t` are at most `Σ_T`, the number of the `s ≤ T` for which some pair
of laws has a cost at most `δ⁺_T`. `K ≥ 2`, `L > 0`, `μ_a < μ⋆`, the drift condition, the
measurability of the sizes and the values of the source stacks in `[0, 1]` are not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem high_index_count {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (_hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (_ha : (ν a)[id] < bestMean ν) (T : ℕ) {N : SourceSpace α → α → ℕ} (_hN : Measurable N)
    {ω' : SourceSpace α} (_hω' : ω' ∈ unitSourceSpace α) (w : RoundingSeed α)
    {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
      (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) :
    ∀ᵐ ω ∂(arrayMeasure ν),
      {t : ℕ | Fintype.card α ≤ t ∧ t < T ∧ action alg t ω = a ∧
        ((bestMean ν - S.width t : ℝ) : EReal) ≤
          cappedIndex 𝓕 L S w t (sourceData N ω', histPairs (hist alg ω t)) a}.ncard ≤
      enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ ω.2 j a) (N ω' a) (w.1 a)
        (ω'.2 a) := by
  classical
  have : IsMarkovKernel ν := hνν'.1.1
  filter_upwards [ae_forall_one_le_pullCount (ν := ν) h𝓕 halg] with ω hω
  rw [enlargedSubCount, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun t ↦ pullCount (action alg) a t ω) ?_ ?_
    (Finset.finite_toSet _)
  · rintro t ⟨htK, htT, -, hU⟩
    have hn := hω a t htK
    have hnt : pullCount (action alg) a t ω ≤ t := pullCount_le _ _ _
    have ht1 : 1 ≤ t := hn.trans hnt
    refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨hn, hnt.trans htT.le⟩, S.grid t,
      S.isFastGridSchedule.monotoneOn hn ht1 hnt, ?_⟩)
    have hσ : S.width t ≤ S.width (pullCount (action alg) a t ω) :=
      S.width_antitoneOn hn ht1 hnt
    rw [cappedIndex, hist_eq_history, P013.gridIndex_history] at hU
    simp only [armObs_action_reward] at hU
    rw [enlargedPairCost, P013.lawVec_empirical, P013.lawVec_empirical]
    refine programme_le_of_le_lawIndex (l := L a + S.width t) (μ := bestMean ν - S.width t)
      (δ := cappedRate S.bonus S.grid t) (P013.isTestClass_image_unitGrid _ h𝓕)
      (fun y ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun y ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hU.trans_eq ?_) (by gcongr) (by gcongr)
      (monotoneOn_cappedRate S ht1 (ht1.trans htT.le) htT.le)
    -- the values read by the index are those of the stacks
    congr 2
    · funext y
      exact Fin.sum_univ_eq_sum_range (fun j ↦
        if roundPoint (S.grid t) (ω.2 j a) (w.2 a j) = (y : ℝ) then 1 else 0) _
    · funext y
      exact sum_congr rfl fun j hj ↦ by simp [sourceData, mem_range.1 hj]
  · -- two rounds where `a` is pulled have different numbers of previous pulls of `a`
    rintro t ⟨-, -, ha, -⟩ t' ⟨-, -, ha', -⟩ heq
    exact LMLExplore.injective_pullCount_action (action alg) ω
      (Prod.ext (by dsimp only; rw [ha, ha']; exact heq) (ha.trans ha'.symm))

end Incognita.P016
