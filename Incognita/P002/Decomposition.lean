/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferRun
public import Incognita.TransferBandits.OnlineKL
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002: the decomposition of the pulls of a suboptimal arm

Proof of [INC-P002, lem:decomposition] (`decomposition`) on the law of the game: almost surely,
`N_a(T) ≤ 1 + A_T + B_T` with `A_T = #{t ∈ [K, T) : U_{i⋆}(t) < μ⋆ - ε}` and
`B_T = #{t ∈ [K, T) : A_{t+1} = a, U_a(t) ≥ μ⋆ - ε}`.

The argument is the paper's, pathwise (`card_le_one_add_card_add_card`): the arms of the first
`K` rounds are distinct, and a pull of `a` at a round `t ≥ K` has `U_{i⋆}(t) < μ⋆ - ε`, or
`μ⋆ - ε ≤ U_{i⋆}(t) ≤ U_a(t)` since `a` maximises the index. The run lemmas
`Incognita.TransferBandits.action_ae_eq_of_lt` and `index_le_index_action`, applied to a section of
the learner at each source data (`exists_algorithm_section`,
`onlineKernel_apply_eq_map_trajMeasure`), show that these two properties of the online history
hold almost surely under the law of the game. The library's
`pullCount_le_one_add_card_add_card_of_forall` splits at `≤ c` and `> c`; the frozen statement
splits as the paper does, at `< c` and `≥ c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- **The decomposition, pathwise** [INC-P002, lem:decomposition], with the paper's split. If a
history of `T` rounds pulls the arm `(Fintype.equivFin α).symm t` at every round `t < K`, and an arm
of maximal index `I t` at every round `t ≥ K`, then for all arms `a`, `i` and every threshold `c`,
`N_a(T) ≤ 1 + #{t ≥ K : I_t(i) < c} + #{t ≥ K : A_t = a, c ≤ I_t(a)}`. -/
lemma card_le_one_add_card_add_card {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}
    {A : Fin T → α} {I : Fin T → α → EReal}
    (h0 : ∀ t : Fin T, ∀ ht : (t : ℕ) < Fintype.card α, A t = (Fintype.equivFin α).symm ⟨t, ht⟩)
    (h1 : ∀ t : Fin T, Fintype.card α ≤ t → ∀ k, I t k ≤ I t (A t)) (a i : α) (c : EReal) :
    (Finset.univ.filter fun t ↦ A t = a).card ≤ 1 +
      (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ I t i < c).card +
      (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ A t = a ∧ c ≤ I t a).card := by
  set K := Fintype.card α
  -- the rounds are the initial rounds and the index rounds
  have hsplit : (Finset.univ.filter fun t ↦ A t = a) ⊆
      (Finset.univ.filter fun t : Fin T ↦ (t : ℕ) < K ∧ A t = a) ∪
        Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ A t = a := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
    rcases lt_or_ge (t : ℕ) K with htK | htK
    · exact Or.inl ⟨htK, ht⟩
    · exact Or.inr ⟨htK, ht⟩
  -- each arm is pulled at most once in the initial rounds
  have hinit : (Finset.univ.filter fun t : Fin T ↦ (t : ℕ) < K ∧ A t = a).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun t ht u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hu
    have h := (h0 t ht.1).symm.trans (ht.2.trans ((h0 u hu.1).symm.trans hu.2).symm)
    exact Fin.ext (by simpa using (Fintype.equivFin α).symm.injective h)
  -- a pull of `a` at an index round has `I_t(i) < c`, or `c ≤ I_t(i) ≤ I_t(a)`
  have hindex : (Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ A t = a) ⊆
      (Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ I t i < c) ∪
        Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ A t = a ∧ c ≤ I t a := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
    rcases lt_or_ge (I t i) c with hc | hc
    · exact Or.inl ⟨ht.1, hc⟩
    · refine Or.inr ⟨ht.1, ht.2, hc.trans ?_⟩
      simpa [ht.2] using h1 t ht.1 i
  calc (Finset.univ.filter fun t ↦ A t = a).card
  _ ≤ (Finset.univ.filter fun t : Fin T ↦ (t : ℕ) < K ∧ A t = a).card +
      (Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ A t = a).card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  _ ≤ 1 + ((Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ I t i < c).card +
      (Finset.univ.filter fun t : Fin T ↦ K ≤ (t : ℕ) ∧ A t = a ∧ c ≤ I t a).card) :=
    add_le_add hinit ((Finset.card_le_card hindex).trans (Finset.card_union_le _ _))
  _ = _ := (add_assoc _ _ _).symm

section

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ}

/-- The set of the pairs (source data, online history of `T` rounds) along which the learner
pulls the arm `(Fintype.equivFin α).symm t` at every round `t < K` and an arm of maximal index at
every round `t ≥ K` is measurable. -/
lemma measurableSet_setOf_run (T : ℕ) :
    MeasurableSet {x : Source α × (Fin T → α × ℝ) | ∀ t : Fin T,
      (∀ ht : (t : ℕ) < Fintype.card α, (x.2 t).1 = (Fintype.equivFin α).symm ⟨t, ht⟩) ∧
      (Fintype.card α ≤ t → ∀ k,
        statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) k ≤
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) (x.2 t).1)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun t ↦ ?_
  -- the statistics read at round `t` and the arm of round `t`, in a countable space
  let C : Set (((α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) × α) :=
    {q | (∀ ht : (t : ℕ) < Fintype.card α, q.2 = (Fintype.equivFin α).symm ⟨t, ht⟩) ∧
      (Fintype.card α ≤ t → ∀ k, statIndex 𝓕 L t q.1 k ≤ statIndex 𝓕 L t q.1 q.2)}
  let f : Source α × (Fin T → α × ℝ) → ((α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) × α :=
    fun x ↦ (lawStat S t (x.1, Fin.take t t.isLt.le x.2), (x.2 t).1)
  have hf : Measurable f :=
    ((measurable_lawStat S t).comp (measurable_fst.prodMk
      ((Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE t.isLt.le j)).comp
        measurable_snd))).prodMk
      (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
  exact (Set.to_countable C).measurableSet.preimage hf

/-- **The run of the learner, on the law of the game.** Under the law of the game, almost surely,
KL-UCB-`d`-Transfer pulls the arm `(Fintype.equivFin α).symm t` at every round `t < K` and an arm of
maximal index at every round `t ≥ K`: source by source, the online law is that of a run of a
section of the learner (`onlineKernel_apply_eq_map_trajMeasure`), along which the run lemmas
`action_ae_eq_of_lt` and `index_le_index_action` hold. -/
lemma ae_run_gameMeasure [Nonempty α] (ν' ν : Kernel α ℝ) [IsMarkovKernel ν]
    (N : SourceSpace α → α → ℕ) (T : ℕ) :
    ∀ᵐ x ∂(gameMeasure ν' N ν (klucbLawTransfer 𝓕 L) T), ∀ t : Fin T,
      (∀ ht : (t : ℕ) < Fintype.card α, (x.2 t).1 = (Fintype.equivFin α).symm ⟨t, ht⟩) ∧
      (Fintype.card α ≤ t → ∀ k,
        statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) k ≤
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) (x.2 t).1) := by
  refine Measure.ae_compProd_of_ae_ae (measurableSet_setOf_run T) (.of_forall fun s ↦ ?_)
  obtain ⟨alg, halg⟩ := exists_algorithm_section (klucbLawTransfer 𝓕 L) s
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hQ : Measurable fun ω : ℕ → Round Unit α ℝ ↦ histPairs (IT.hist T ω) :=
    (measurable_histPairs T).comp (IT.measurable_hist T)
  rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T]
  refine (ae_map_iff hQ.aemeasurable (measurable_prodMk_left
    (measurableSet_setOf_run (S := S) (𝓕 := 𝓕) (L := L) T))).2 ?_
  have h0 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ t : Fin T,
      ∀ ht : (t : ℕ) < Fintype.card α, IT.action t ω = (Fintype.equivFin α).symm ⟨t, ht⟩ :=
    ae_all_iff.mpr fun t ↦ by
      by_cases ht : (t : ℕ) < Fintype.card α
      · filter_upwards [action_ae_eq_of_lt halg hseq ht] with ω hω _
        exact hω
      · exact .of_forall fun _ ht' ↦ absurd ht' ht
  have h1 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ t : Fin T,
      Fintype.card α ≤ t → ∀ k,
        statIndex 𝓕 L t (lawStat S t (s, histPairs (IT.hist t ω))) k ≤
          statIndex 𝓕 L t (lawStat S t (s, histPairs (IT.hist t ω))) (IT.action t ω) :=
    ae_all_iff.mpr fun t ↦ by
      by_cases ht : Fintype.card α ≤ t
      · filter_upwards [index_le_index_action (S := S) (𝓕 := 𝓕) (L := L) halg hseq ht]
          with ω hω _
        exact hω
      · exact .of_forall fun _ ht' ↦ absurd ht' ht
  filter_upwards [h0, h1] with ω hω0 hω1 t
  exact ⟨hω0 t, hω1 t⟩

end

/-- **The decomposition** [INC-P002, lem:decomposition]. For every admissible `ε` and every
`T ≥ K`, almost surely under the law of the game, `N_a(T) ≤ 1 + A_T + B_T`, with
`A_T = #{t ∈ [K, T) : U_{i⋆}(t) < μ⋆ - ε}` and `B_T = #{t ∈ [K, T) : A_{t+1} = a, U_a(t) ≥ μ⋆ - ε}`.
The argument is pathwise and uses none of the hypotheses on `K`, `S`, `𝓕`, `L`, `ν'`, `i`, `a`,
`ε`, `T` (they make the bound useful later, not true): only that `ν` is a Markov kernel. -/
theorem decomposition
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (_h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (_hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (_hν' : ν' ∈ supportBandits S α)
    {i : α} (_hi : (ν i)[id] = bestMean ν)
    (_hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (_hε : 0 < ε) (_hε1 : ε ≤ 1) (_hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (_hT : Fintype.card α ≤ T) :
    ∀ᵐ x ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T),
      onlineCount a x.2 ≤ 1 +
        (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i <
            ((bestMean ν - ε : ℝ) : EReal)).card +
        (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
          ((bestMean ν - ε : ℝ) : EReal) ≤
            statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) a).card := by
  have := hν.1
  filter_upwards [ae_run_gameMeasure (S := S) (𝓕 := 𝓕) (L := L) ν' ν (constSize (N' T)) T]
    with x hx
  have hcount : onlineCount a x.2 = (Finset.univ.filter fun t ↦ (x.2 t).1 = a).card := by
    unfold onlineCount
    congr
  rw [hcount]
  exact card_le_one_add_card_add_card (A := fun t ↦ (x.2 t).1)
    (I := fun t ↦ statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)))
    (fun t ↦ (hx t).1) (fun t ↦ (hx t).2) a i _

end Incognita.P002
