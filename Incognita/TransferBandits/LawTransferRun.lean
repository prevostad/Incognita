/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftChecks

/-! # Runs of KL-UCB-`d`-Transfer and the decomposition of the pulls of an arm

For a fixed source data `s`, the learner `klucbLawTransfer 𝓕 L` plays an LML bandit algorithm `alg`
(its section at `s`, `exists_algorithm_section`), and the law of the online phase is that of a run
of `alg` (`onlineKernel_apply_eq_map_trajMeasure`). This file proves what every run of such a
section does, and the decomposition of the number of pulls of an arm [INC-P002, lem:decomposition].

Rounds are 0-based: the Lean round `n ≥ K` is the paper's round `t + 1 = n + 1`, whose arm is chosen
with the history of `t = n` rounds, so the paper's `A_{t+1}` and `U_k(t)` are `A n` and the index
`statIndex 𝓕 L n (lawStat S n (s, histPairs (history O A R n ω))) k` of the Lean round `n`.

## Main statements

* `action_ae_eq_of_lt`: at the rounds `n < K`, the arm `(Fintype.equivFin α).symm n` is pulled.
* `index_le_index_action`: at the rounds `n ≥ K`, the arm pulled has a maximal index.
* `pullCount_le_one_add_card_add_card`: [INC-P002, lem:decomposition], almost surely along a run,
  `N_a(T) ≤ 1 + #{t ∈ [K, T) : U_i(t) ≤ c} + #{t ∈ [K, T) : A_t = a, c < U_a(t)}` for all arms
  `a`, `i`, every threshold `c` and every horizon `T`.
* `lintegral_pullCount_le_one_add_sum_add_sum`: its expectation.

The paper splits at `U_i(t) < c` and `U_a(t) ≥ c` (with `c = μ⋆ - ε`); the split at `U_i(t) ≤ c`
and `U_a(t) > c` used here is the same deterministic argument, and its strict inequality gives a
feasible pair of mean above `c` without the attainment of the index (lem:index).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.TransferBandits

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ} {s : Source α} {alg : Algorithm Unit α ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}

/-- The policy of a section of KL-UCB-`d`-Transfer at an LML history `h` is the policy of the
learner at the source data `s` and the pairs of `h`. -/
lemma policy_apply_of_section
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x))
    (n : ℕ) (x : Hist Unit α ℝ n × Unit) :
    alg.policy n x = (klucbLawTransfer 𝓕 L).policy n (s, histPairs x.1) :=
  halg n (histPairs x.1)

/-- **Run lemma, initial rounds.** Along a run of a section of KL-UCB-`d`-Transfer, the arm of a
round `n < K` is `(Fintype.equivFin α).symm n`, almost surely. -/
lemma action_ae_eq_of_lt
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {n : ℕ} (hn : n < Fintype.card α) :
    ∀ᵐ ω ∂P, A n ω = (Fintype.equivFin α).symm ⟨n, hn⟩ := by
  refine (h.hasCondDistrib_action n).ae_mem (measurableSet_singleton _) fun x ↦ ?_
  rw [policy_apply_of_section halg, klucbLawTransfer_policy_of_lt 𝓕 L hn]
  exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl

/-- **Run lemma, index rounds.** Along a run of a section of KL-UCB-`d`-Transfer, at a round
`n ≥ K` the arm pulled has a maximal index `U_k(n)`, almost surely: the uniform law on the
maximisers charges no other arm. -/
lemma index_le_index_action
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {n : ℕ} (hn : Fintype.card α ≤ n) :
    ∀ᵐ ω ∂P, ∀ k, statIndex 𝓕 L n (lawStat S n (s, histPairs (history O A R n ω))) k ≤
      statIndex 𝓕 L n (lawStat S n (s, histPairs (history O A R n ω))) (A n ω) := by
  -- the pairs (statistics, arm) where the arm maximises the index; a countable space
  let C : Set (((α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) × α) :=
    {q | ∀ j, statIndex 𝓕 L n q.1 j ≤ statIndex 𝓕 L n q.1 q.2}
  -- the statistics read by the policy, as a function of the history and the observation
  let f : (Hist Unit α ℝ n × Unit) × α → ((α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) × α :=
    fun p ↦ (lawStat S n (s, histPairs p.1.1), p.2)
  have hf : Measurable f :=
    (((measurable_lawStat S n).comp (measurable_const.prodMk
      ((measurable_histPairs n).comp measurable_fst))).comp measurable_fst).prodMk measurable_snd
  have hT : MeasurableSet (f ⁻¹' C) := (Set.to_countable C).measurableSet.preimage hf
  -- under the joint law of (history, observation) and action, the action is a maximiser
  have hcd := h.hasCondDistrib_action n
  have h_ae : ∀ᵐ p ∂((P.map fun ω ↦ (history O A R n ω, O n ω)) ⊗ₘ alg.policy n),
      p ∈ f ⁻¹' C := by
    refine Measure.ae_compProd_of_ae_ae hT (.of_forall fun x ↦ ?_)
    rw [policy_apply_of_section halg, klucbLawTransfer_policy_of_le 𝓕 L hn, ae_iff]
    refine (uniformOn_inter_self (Set.toFinite _)).symm.trans ?_
    convert uniformOn_empty (s := {k | ∀ j, statIndex 𝓕 L n (lawStat S n (s, histPairs x.1)) j ≤
      statIndex 𝓕 L n (lawStat S n (s, histPairs x.1)) k})
    exact Set.eq_empty_of_forall_notMem fun k hk ↦ hk.2 hk.1
  rw [← hcd.map_eq] at h_ae
  filter_upwards [ae_of_ae_map hcd.aemeasurable h_ae] with ω hω
  exact hω

variable [DecidableEq α]

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **The decomposition, pathwise** [INC-P002, lem:decomposition]. If a sequence of arms pulls the
arm `(Fintype.equivFin α).symm n` at every round `n < K`, and an arm of maximal index `I n` at every
round `n ≥ K`, then for all arms `a`, `i`, every threshold `c` and every horizon `T`,
`N_a(T) ≤ 1 + #{t ∈ [K, T) : I_t(i) ≤ c} + #{t ∈ [K, T) : A_t = a, c < I_t(a)}`. -/
lemma pullCount_le_one_add_card_add_card_of_forall {A : ℕ → α} {I : ℕ → α → EReal}
    (h0 : ∀ n (hn : n < Fintype.card α), A n = (Fintype.equivFin α).symm ⟨n, hn⟩)
    (h1 : ∀ n, Fintype.card α ≤ n → ∀ k, I n k ≤ I n (A n)) (a i : α) (c : EReal) (T : ℕ) :
    #{t ∈ range T | A t = a} ≤ 1 + #{t ∈ Ico (Fintype.card α) T | I t i ≤ c} +
      #{t ∈ Ico (Fintype.card α) T | A t = a ∧ c < I t a} := by
  set K := Fintype.card α
  -- the rounds before `T` are the initial rounds and the index rounds
  have hsplit : {t ∈ range T | A t = a} ⊆
      {t ∈ range K | A t = a} ∪ {t ∈ Ico K T | A t = a} := by
    intro t ht
    simp only [mem_filter, mem_range, mem_Ico, mem_union] at ht ⊢
    by_cases htK : t < K
    · exact Or.inl ⟨htK, ht.2⟩
    · exact Or.inr ⟨⟨not_lt.mp htK, ht.1⟩, ht.2⟩
  -- each arm is pulled once in the initial rounds
  have hinit : #{t ∈ range K | A t = a} ≤ 1 := by
    refine card_le_one.mpr fun t ht u hu ↦ ?_
    simp only [mem_filter, mem_range] at ht hu
    have h := (h0 t ht.1).symm.trans (ht.2.trans ((h0 u hu.1).symm.trans hu.2).symm)
    simpa using (Fintype.equivFin α).symm.injective h
  -- a pull of `a` at an index round has `I_t(i) ≤ c` or `c < I_t(i) ≤ I_t(a)`
  have hindex : {t ∈ Ico K T | A t = a} ⊆
      {t ∈ Ico K T | I t i ≤ c} ∪ {t ∈ Ico K T | A t = a ∧ c < I t a} := by
    intro t ht
    simp only [mem_filter, mem_Ico, mem_union] at ht ⊢
    rcases le_or_gt (I t i) c with hc | hc
    · exact Or.inl ⟨ht.1, hc⟩
    · refine Or.inr ⟨ht.1, ht.2, hc.trans_le ?_⟩
      simpa [ht.2] using h1 t ht.1.1 i
  calc #{t ∈ range T | A t = a}
  _ ≤ #{t ∈ range K | A t = a} + #{t ∈ Ico K T | A t = a} :=
    (card_le_card hsplit).trans (card_union_le _ _)
  _ ≤ 1 + (#{t ∈ Ico K T | I t i ≤ c} + #{t ∈ Ico K T | A t = a ∧ c < I t a}) :=
    add_le_add hinit ((card_le_card hindex).trans (card_union_le _ _))
  _ = _ := (add_assoc _ _ _).symm

/-- **The decomposition** [INC-P002, lem:decomposition]. Along a run of a section of
KL-UCB-`d`-Transfer at the source data `s`, almost surely, for all arms `a`, `i`, every threshold
`c` and every horizon `T`, `N_a(T) ≤ 1 + #{t ∈ [K, T) : U_i(t) ≤ c} +
#{t ∈ [K, T) : A_t = a, c < U_a(t)}`. -/
lemma pullCount_le_one_add_card_add_card
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) :
    ∀ᵐ ω ∂P, ∀ (a i : α) (c : EReal) (T : ℕ), pullCount A a T ω ≤ 1 +
      #{t ∈ Ico (Fintype.card α) T |
        statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤ c} +
      #{t ∈ Ico (Fintype.card α) T | A t ω = a ∧
        c < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a} := by
  have h0 : ∀ᵐ ω ∂P, ∀ n (hn : n < Fintype.card α), A n ω = (Fintype.equivFin α).symm ⟨n, hn⟩ :=
    ae_all_iff.mpr fun n ↦ by
      by_cases hn : n < Fintype.card α
      · filter_upwards [action_ae_eq_of_lt halg h hn] with ω hω _
        exact hω
      · exact .of_forall fun _ hn' ↦ absurd hn' hn
  have h1 : ∀ᵐ ω ∂P, ∀ n, Fintype.card α ≤ n → ∀ k,
      statIndex 𝓕 L n (lawStat S n (s, histPairs (history O A R n ω))) k ≤
        statIndex 𝓕 L n (lawStat S n (s, histPairs (history O A R n ω))) (A n ω) :=
    ae_all_iff.mpr fun n ↦ by
      by_cases hn : Fintype.card α ≤ n
      · filter_upwards [index_le_index_action halg h hn] with ω hω _
        exact hω
      · exact .of_forall fun _ hn' ↦ absurd hn' hn
  filter_upwards [h0, h1] with ω hω0 hω1 a i c T
  exact pullCount_le_one_add_card_add_card_of_forall (A := fun n ↦ A n ω) hω0 hω1 a i c T

omit [Fintype α] [Nonempty α] [DecidableEq α] in
/-- The index of an arm at the round `t`, read along a run, is a measurable function of the run. -/
lemma measurable_statIndex_history [Finite α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (t : ℕ) (k : α) :
    Measurable fun ω ↦ statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) k :=
  (measurable_of_countable fun z ↦ statIndex 𝓕 L t z k).comp ((measurable_lawStat S t).comp
    (measurable_const.prodMk ((measurable_histPairs t).comp (h.measurable_history t))))

/-- **The decomposition in expectation** [INC-P002, lem:decomposition]. Along a run of a section of
KL-UCB-`d`-Transfer at the source data `s`, for all arms `a`, `i`, every threshold `c` and every
horizon `T`, `E[N_a(T)] ≤ 1 + ∑_{t ∈ [K, T)} P(U_i(t) ≤ c) + ∑_{t ∈ [K, T)} P(A_t = a, c < U_a(t))`.
-/
lemma lintegral_pullCount_le_one_add_sum_add_sum [IsProbabilityMeasure P]
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a i : α) (c : EReal) (T : ℕ) :
    ∫⁻ ω, (pullCount A a T ω : ℝ≥0∞) ∂P ≤ 1 +
      ∑ t ∈ Ico (Fintype.card α) T,
        P {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤ c} +
      ∑ t ∈ Ico (Fintype.card α) T, P {ω | A t ω = a ∧
        c < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a} := by
  -- the events of the two sums
  set E : ℕ → Set Ω := fun t ↦
    {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤ c} with hE
  set F : ℕ → Set Ω := fun t ↦ {ω | A t ω = a ∧
    c < statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) a} with hF
  have hEm t : MeasurableSet (E t) :=
    measurableSet_le (measurable_statIndex_history h t i) measurable_const
  have hFm t : MeasurableSet (F t) :=
    (h.measurable_action t (measurableSet_singleton a)).inter
      (measurableSet_lt measurable_const (measurable_statIndex_history h t a))
  -- the counts of the decomposition are sums of indicators
  have hcard (B : ℕ → Set Ω) (ω : Ω) [∀ t, Decidable (ω ∈ B t)] :
      ((#{t ∈ Ico (Fintype.card α) T | ω ∈ B t} : ℕ) : ℝ≥0∞) =
        ∑ t ∈ Ico (Fintype.card α) T, (B t).indicator 1 ω := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hω : ω ∈ B t <;> simp [hω]
  classical
  calc ∫⁻ ω, (pullCount A a T ω : ℝ≥0∞) ∂P
  _ ≤ ∫⁻ ω, (1 + ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator 1 ω +
      ∑ t ∈ Ico (Fintype.card α) T, (F t).indicator 1 ω) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [pullCount_le_one_add_card_add_card halg h] with ω hω
    rw [← hcard E ω, ← hcard F ω]
    exact_mod_cast hω a i c T
  _ = 1 + ∑ t ∈ Ico (Fintype.card α) T, P (E t) + ∑ t ∈ Ico (Fintype.card α) T, P (F t) := by
    rw [lintegral_add_right _ (Finset.measurable_sum _ fun t _ ↦
        measurable_one.indicator (hFm t)),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
      lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hEm t),
      lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hFm t)]
    simp only [lintegral_indicator_one (hEm _), lintegral_indicator_one (hFm _)]

end Incognita.TransferBandits
