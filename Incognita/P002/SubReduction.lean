/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Index
public import Incognita.TransferBandits.LawTransferReduction
public import Incognita.TransferBandits.LawTransferRun
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P002: the reduction for the suboptimal arm

Proof of [INC-P002, lem:sub-reduction] (`sub_reduction`), pathwise in LML's array model (the
paper's stacks): almost surely, `B_T ≤ ∑_{s=1}^T 𝟙(Φ_s ≤ δ_T) ≤ B^0_T`; and of the existence of
the minimum `Φ_s` (`sub_reduction_attained`), by compactness of `Γ_a(μ⋆ - ε)`.

The paper's argument. At a round `t ∈ [K, T)` where `a` is pulled with `U_a(t) ≥ μ⋆ - ε`, the
supremum defining the index is attained (lem:index, `Incognita.P002.index_attained`), by a pair
`(q, q') ∈ Γ_a(μ⋆ - ε)` with `N_a(t) KL(ν̂_a(t), q) + N'_a KL(ν̂'_a, q') ≤ δ_t ≤ δ_T`; in the stack
model `ν̂_a(t)` is the empirical law of the first `N_a(t)` values of the stack of `a`
(`sum_ite_histPairs_hist_arrayModel`), so `Φ_{N_a(t)} ≤ δ_T`. The map `t ↦ N_a(t)` is injective on
the rounds where `a` is pulled, with values in `[1, T]` since `a` is pulled once in the first `K`
rounds (almost surely, the run lemma `Incognita.TransferBandits.action_ae_eq_of_lt`). The second
inequality drops the source term and the constraint on `d`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

section

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]

omit [Fintype α] in
/-- In the array model, the number of pulls of `a` with reward `y` in the history of `t` rounds is
the number of the first `N_a(t)` values of the stack of `a` equal to `y`. -/
lemma sum_ite_histPairs_hist_arrayModel [Nonempty α] [StandardBorelSpace α]
    (alg : Algorithm Unit α ℝ) (ω : Bandits.ArrayModel.ProbSpace α ℝ) (a : α) (y : ℝ) (t : ℕ) :
    (∑ i, if (histPairs (Bandits.ArrayModel.hist alg ω t) i).1 = a ∧
        (histPairs (Bandits.ArrayModel.hist alg ω t) i).2 = y then 1 else 0 : ℕ) =
      ∑ j ∈ range (pullCount (Bandits.ArrayModel.action alg) a t ω),
        if ω.2 j a = y then 1 else 0 := by
  rw [Bandits.ArrayModel.hist_eq_history]
  refine (Fin.sum_univ_eq_sum_range (fun i ↦ if Bandits.ArrayModel.action alg i ω = a ∧
    Bandits.ArrayModel.reward alg i ω = y then 1 else 0) t).trans ?_
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, pullCount_add_one]
    by_cases ha : Bandits.ArrayModel.action alg t ω = a
    · simp only [ha, true_and, ↓reduceIte, sum_range_succ, Bandits.ArrayModel.reward_eq]
    · simp [ha]

variable [MeasurableSingletonClass α] {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ}

omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- **One round of the reduction** [INC-P002, proof of lem:sub-reduction]. At a round `t ≥ K`
where the index `U_a(t)` is at least `ℓ`, some pair `(q, q') ∈ Γ_a(ℓ)` fits in the budget `δ_T`
of every horizon `T ≥ t`: `inf_{Γ_a(ℓ)} [N_a(t) KL(ν̂_a(t), q) + N'_a KL(ν̂'_a, q')] ≤ δ_T`. The
supremum of the index is attained (lem:index). -/
lemma iInf_altPairs_le_of_le_statIndex (hK : 2 ≤ Fintype.card α)
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) (h𝓕 : IsTestClass 𝓕)
    (hL : ∀ k, 0 < L k) {t T : ℕ} (htK : Fintype.card α ≤ t) (htT : t ≤ T)
    (x : Source α × (Fin t → α × ℝ)) (a : α) {ℓ : ℝ}
    (hℓ : (ℓ : EReal) ≤ statIndex 𝓕 L t (lawStat S t x) a) :
    ⨅ p ∈ altPairs 𝓕 (L a) ℓ,
      ((lawStat S t x).2.2.1 a : ℝ≥0∞) *
          vecKL (empVec ((lawStat S t x).2.2.2 a) ((lawStat S t x).2.2.1 a)) p.1 +
        ((lawStat S t x).1 a : ℝ≥0∞) *
          vecKL (empVec ((lawStat S t x).2.1 a) ((lawStat S t x).1 a)) p.2 ≤
      ENNReal.ofReal (explorationRate T) := by
  have hia := index_attained hK hS hS2 h𝓕 hL htK x a
  dsimp only at hia
  obtain ⟨-, hmax⟩ := hia
  simp only [statIndex, lawIndex] at hℓ
  -- the constraint set is nonempty: otherwise the index is `-∞`
  obtain ⟨p, ⟨hq, hq', hd, hbud⟩, hp⟩ := hmax (by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.image_empty, sSup_empty] at hℓ
    exact EReal.coe_ne_bot ℓ (le_bot_iff.1 hℓ))
  -- its maximiser has mean at least `ℓ`
  have hmean : ℓ ≤ vecMean p.1 := by
    refine EReal.coe_le_coe_iff.1 (hℓ.trans (sSup_le ?_))
    rintro b ⟨p', hp'I, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hp p' hp'I)
  exact (iInf₂_le p ⟨hq, hq', hmean, hd⟩).trans
    (hbud.trans (ENNReal.ofReal_le_ofReal (explorationRate_mono htT)))

end

/-- **The reduction for the suboptimal arm** [INC-P002, lem:sub-reduction]. For every admissible
`ε`, every source data of the game at horizon `T` and the section of the learner at it, almost
surely in the stack model, `B_T ≤ ∑_{s=1}^T 𝟙(Φ_s ≤ δ_T) ≤ B^0_T`. The hypotheses on `ν'`, `i`,
the margin `hid` and on `ε` are not used: the inequalities hold for every level `μ⋆ - ε`. -/
theorem sub_reduction
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (_hν' : ν' ∈ supportBandits S α)
    {i : α} (_hi : (ν i)[id] = bestMean ν)
    (_hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (_hε : 0 < ε) (_hε1 : ε ≤ 1) (_hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (s : Source α) (hs : s.1 = N' T) (alg : Algorithm Unit α ℝ)
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x)) :
    let Φ : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → ℝ≥0∞ := fun m ω ↦
      ⨅ p ∈ altPairs 𝓕 (L a) (bestMean ν - ε),
        (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
          if ω.2 j a = (y : ℝ) then 1 else 0) m) p.1 +
        (N' T a : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range (N' T a),
          if s.2 a j = (y : ℝ) then 1 else 0) (N' T a)) p.2
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = a ∧ ((bestMean ν - ε : ℝ) : EReal) ≤
            statIndex 𝓕 L t (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))) a).card ≤
        ((Finset.Icc 1 T).filter fun m ↦ Φ m ω ≤ ENNReal.ofReal (explorationRate T)).card ∧
      ((Finset.Icc 1 T).filter fun m ↦ Φ m ω ≤ ENNReal.ofReal (explorationRate T)).card ≤
        ((Finset.Icc 1 T).filter fun m : ℕ ↦ (m : ℝ≥0∞) * vecKs S (empVec (fun y : S ↦
          ∑ j ∈ Finset.range m, if ω.2 j a = (y : ℝ) then 1 else 0) m) (bestMean ν - ε) ≤
            ENNReal.ofReal (explorationRate T)).card := by
  intro Φ
  have := hν.1
  have hseq := Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure alg ν
  -- almost surely, `a` is pulled in the first `K` rounds, so `N_a(t) ≥ 1` for `t ≥ K`
  have h0 : ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ t, Fintype.card α ≤ t →
      1 ≤ pullCount (Bandits.ArrayModel.action alg) a t ω := by
    filter_upwards [action_ae_eq_of_lt (S := S) (𝓕 := 𝓕) (L := L) halg hseq
      (Fintype.equivFin α a).isLt] with ω hω t ht
    have ha : Bandits.ArrayModel.action alg (Fintype.equivFin α a) ω = a := by simp [hω]
    exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_range.2 ((Fintype.equivFin α a).isLt.trans_le ht), ha⟩⟩
  filter_upwards [h0] with ω hω
  refine ⟨?_, card_le_card fun m hm ↦ ?_⟩
  · -- the first inequality: `t ↦ N_a(t)` is injective on the rounds of `B_T`
    refine card_le_card_of_injOn (fun t ↦ pullCount (Bandits.ArrayModel.action alg) a t ω)
      (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
    · rw [coe_filter, Set.mem_ofPred_eq, mem_Ico] at ht
      rw [coe_filter, Set.mem_ofPred_eq, mem_Icc]
      refine ⟨⟨hω t ht.1.1, (pullCount_le _ _ _).trans ht.1.2.le⟩, ?_⟩
      have hB := iInf_altPairs_le_of_le_statIndex hK hS hS2 h𝓕 hL ht.1.1 ht.1.2.le
        (s, histPairs (Bandits.ArrayModel.hist alg ω t)) a ht.2.2
      have hz1 : (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))).2.2.1 a =
          pullCount (Bandits.ArrayModel.action alg) a t ω := by
        simp only [lawStat, Bandits.ArrayModel.hist_eq_history, onlineCount_histPairs_history]
      have hz2 : (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))).2.2.2 a =
          fun y : S ↦ ∑ j ∈ Finset.range (pullCount (Bandits.ArrayModel.action alg) a t ω),
            if ω.2 j a = (y : ℝ) then 1 else 0 := by
        funext y
        simp only [lawStat]
        convert sum_ite_histPairs_hist_arrayModel alg ω a y t
      have hz3 : (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))).1 a = N' T a := by
        simp only [lawStat, sourceCount, hs]
      have hz4 : (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))).2.1 a =
          fun y : S ↦ ∑ j ∈ Finset.range (N' T a), if s.2 a j = (y : ℝ) then 1 else 0 := by
        funext y
        simp only [lawStat, hs]
      rw [hz1, hz2, hz3, hz4] at hB
      exact hB
    · -- two rounds where `a` is pulled have different numbers of previous pulls of `a`
      rw [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hlt : ∀ {u v : ℕ}, u < v → Bandits.ArrayModel.action alg u ω = a →
          pullCount (Bandits.ArrayModel.action alg) a u ω <
            pullCount (Bandits.ArrayModel.action alg) a v ω := fun {u v} huv hu ↦ by
        have h1 := pullCount_mono (A := Bandits.ArrayModel.action alg) a (Nat.succ_le_of_lt huv) ω
        simp only [pullCount_add_one, hu, ↓reduceIte] at h1
        omega
      simp only at heq
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd heq (hlt h ht.2.1).ne
      · exact h
      · exact absurd heq (hlt h ht'.2.1).ne'
  · -- the second inequality: drop the source term and the constraint on `d`
    rw [mem_filter] at hm ⊢
    refine ⟨hm.1, le_trans (le_iInf₂ fun p hp ↦ ?_) hm.2⟩
    refine le_trans ?_ le_self_add
    gcongr
    exact biInf_le _ ⟨hp.1, hp.2.2.1⟩

/-- **The minimum `Φ_s` exists** [INC-P002, lem:sub-reduction, Step 1 of its proof]. For every
source data, every value of the stacks and every `m`, some pair of `Γ_a(μ⋆ - ε)` attains the infimum
that defines `Φ_m`: `Γ_a(μ⋆ - ε)` is compact, contains `(ν_i, ν_i)`, and the objective is continuous
on it. Of the hypotheses, only `hν`, `hi`, `h𝓕`, `L_a ≥ 0` and `ε ≥ 0` are used; `[Nonempty α]` and
`[MeasurableSingletonClass α]` are not (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem sub_reduction_attained
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (_hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (_hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (_hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (s : Source α) (_hs : s.1 = N' T) :
    let Ψ : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun m ω p ↦
      (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
        if ω.2 j a = (y : ℝ) then 1 else 0) m) p.1 +
      (N' T a : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range (N' T a),
        if s.2 a j = (y : ℝ) then 1 else 0) (N' T a)) p.2
    ∀ (ω : Bandits.ArrayModel.ProbSpace α ℝ) (m : ℕ), 1 ≤ m →
      ∃ p ∈ altPairs 𝓕 (L a) (bestMean ν - ε),
        Ψ m ω p = ⨅ p' ∈ altPairs 𝓕 (L a) (bestMean ν - ε), Ψ m ω p' := by
  intro Ψ ω m _
  have := hν.1
  have hr := lawVec_mem_probVecs (hν.2 i)
  have hne : (altPairs 𝓕 (L a) (bestMean ν - ε)).Nonempty :=
    ⟨(lawVec S (ν i), lawVec S (ν i)), hr, hr,
      by rw [← integral_id_eq_vecMean (hν.2 i), hi]; linarith, by rw [ipm_self]; exact (hL a).le⟩
  have hcont : ∀ (cnt : S → ℕ) (n : ℕ),
      ContinuousOn (fun q ↦ (n : ℝ≥0∞) * vecKL (empVec cnt n) q) (probVecs S) := fun cnt n ↦
    (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n)).comp_continuousOn
      (continuousOn_vecKL_of_nonneg fun y ↦ by unfold empVec; positivity)
  obtain ⟨p, hp, hmin⟩ := (isCompact_altPairs h𝓕 (L a) (bestMean ν - ε)).exists_isMinOn hne
    (f := Ψ m ω) (((hcont _ m).comp continuous_fst.continuousOn
        fun _ (hq : _ ∈ altPairs 𝓕 (L a) (bestMean ν - ε)) ↦ hq.1).add
      ((hcont _ (N' T a)).comp continuous_snd.continuousOn
        fun _ (hq : _ ∈ altPairs 𝓕 (L a) (bestMean ν - ε)) ↦ hq.2.1))
  exact ⟨p, hp, le_antisymm (le_iInf₂ fun _ hq ↦ hmin hq) (iInf₂_le p hp)⟩

end Incognita.P002
