/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Incognita.P005.WellDefined
public import LMLExplore.Bandits.ArrayModel.AlgEnvSeq

/-! # P005, Lemma `lem:decomp`: the decomposition of the suboptimal pulls

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_decomp` ([INC-P005, Lemma
`lem:decomp`]), following the paper, in LML's array model:

* `ae_isKLUCBKurt_action`: along almost every run, the arm of every round is one that
  `IsKLUCBKurt` prescribes (an arm not yet pulled while there is one, an arm of maximal index
  afterwards); so every arm is pulled once in the first `K` rounds;
* `empiricalLaw_hist_eq`: the empirical law of the rewards of `a` in the history of `t` rounds is
  `P̂_{a,N_a(t)}`, the empirical law of the first `N_a(t)` entries of the row `a` of the array;
* `mul_dInf_le_of_le_klucbKurtIndex`: at a round `t ≤ T` where `U_a(t) ≥ m⋆`,
  `N_a(t) 𝒦(P̂_{a,N_a(t)}, m⋆ - δ) ≤ g(T, N_a(t))` (`𝒦` is non-decreasing in the level,
  `Incognita.BatchedBandits.dInf_mono`, and `g` in the round, `klucbKurtThreshold_mono`);
* the count: the rounds `t ∈ [K, T)` with `A_t = a` and `U_{a⋆}(t) ≥ m⋆` are mapped injectively to
  `N_a(t) ∈ [1, T]` (`LMLExplore.injective_pullCount_action`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Bandits.ArrayModel

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

section ArrayBridge

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α]

/-- Along almost every array-model run of a learner with `IsKLUCBKurt κ alg`, at every round `n`:
if some arm has not been pulled, the arm pulled has not been pulled; if every arm has been pulled,
the arm pulled has maximal index. -/
lemma ae_isKLUCBKurt_action [Finite α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {alg : Algorithm Unit α ℝ} (halg : IsKLUCBKurt κ alg) (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂(arrayMeasure ν), ∀ n,
      ((∃ b, pullCount' n (hist alg ω n) b = 0) →
        pullCount' n (hist alg ω n) (action alg n ω) = 0) ∧
      ((∀ b, pullCount' n (hist alg ω n) b ≠ 0) →
        ∀ b, klucbKurtIndex κ n (hist alg ω n) b ≤
          klucbKurtIndex κ n (hist alg ω n) (action alg n ω)) := by
  have hseq := LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit alg ν
  rw [ae_all_iff]
  intro n
  have h := hseq.hasCondDistrib_action n
  let S : Hist Unit α ℝ n × Unit → Set α := fun x ↦
    {a | ((∃ b, pullCount' n x.1 b = 0) → pullCount' n x.1 a = 0) ∧
      ((∀ b, pullCount' n x.1 b ≠ 0) → ∀ b, klucbKurtIndex κ n x.1 b ≤ klucbKurtIndex κ n x.1 a)}
  let G : Set ((Hist Unit α ℝ n × Unit) × α) := ⋃ a, {x | a ∈ S x} ×ˢ {a}
  have hN : ∀ b, Measurable fun x : Hist Unit α ℝ n × Unit ↦ pullCount' n x.1 b :=
    fun b ↦ (measurable_pullCount' n b).comp measurable_fst
  have hU : ∀ b, Measurable fun x : Hist Unit α ℝ n × Unit ↦ klucbKurtIndex κ n x.1 b :=
    fun b ↦ (measurable_klucbKurtIndex hκ n b).comp measurable_fst
  have hN0 : ∀ b, Measurable fun x : Hist Unit α ℝ n × Unit ↦ pullCount' n x.1 b = 0 :=
    fun b ↦ measurableSet_setOfPred.1 ((hN b) (measurableSet_singleton 0))
  have hG : MeasurableSet G := by
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.prod ?_ (measurableSet_singleton a)
    refine measurableSet_setOfPred.2 (Measurable.and ((Measurable.exists hN0).imp (hN0 a))
      ((Measurable.forall fun b ↦ (hN0 b).not).imp (Measurable.forall fun b ↦ ?_)))
    exact measurableSet_setOfPred.1 (measurableSet_le (hU b) (hU a))
  have h_ae : ∀ᵐ q ∂((arrayMeasure ν).map
      (fun ω ↦ (history (noObs _) (action alg) (reward alg) n ω, ())) ⊗ₘ alg.policy n),
      q ∈ G := by
    refine Measure.ae_compProd_of_ae_ae hG (.of_forall fun x ↦ ?_)
    have h1 : ∀ᵐ y ∂(alg.policy n x), y ∈ S x := by
      rw [ae_iff_measure_eq (MeasurableSet.of_discrete).nullMeasurableSet, measure_univ]
      by_cases hx : ∃ b, pullCount' n x.1 b = 0
      · refine le_antisymm prob_le_one ((halg.1 n x hx).symm.le.trans (measure_mono ?_))
        intro a ha
        exact ⟨fun _ ↦ ha, fun h ↦ absurd hx (by simpa using h)⟩
      · simp only [not_exists] at hx
        refine le_antisymm prob_le_one ((halg.2 n x hx).symm.le.trans (measure_mono ?_))
        intro a ha
        exact ⟨fun h ↦ absurd h (by simpa using hx), fun _ ↦ ha⟩
    filter_upwards [h1] with y hy
    exact Set.mem_iUnion.mpr ⟨y, ⟨hy, rfl⟩⟩
  rw [← h.map_eq] at h_ae
  filter_upwards [ae_of_ae_map h.aemeasurable h_ae] with ω hω
  obtain ⟨a, ha, heq⟩ : ∃ a, a ∈ S (history (noObs _) (action alg) (reward alg) n ω, ()) ∧
      a = action alg n ω := by
    obtain ⟨a, ha1, ha2⟩ := Set.mem_iUnion.mp hω
    exact ⟨a, ha1, (Set.mem_singleton_iff.mp ha2).symm⟩
  rw [← hist_eq_history] at ha
  exact heq ▸ ha

/-- Along an array-model run, the Dirac masses at the rewards of `a` in the history of `n` rounds
sum to those at the first `N_a(n)` entries of the row `a` of the array. -/
lemma sum_dirac_hist_eq (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) (a : α) (n : ℕ) :
    ∑ i ∈ (univ : Finset (Fin n)) with (hist alg ω n i).action = a,
        Measure.dirac (hist alg ω n i).feedback =
      ∑ l ∈ range (pullCount (action alg) a n ω), Measure.dirac (ω.2 l a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_filter, Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin n, if (hist alg ω (n + 1) i.castSucc).action = a then
        Measure.dirac (hist alg ω (n + 1) i.castSucc).feedback else 0) =
        ∑ i ∈ (univ : Finset (Fin n)) with (hist alg ω n i).action = a,
          Measure.dirac (hist alg ω n i).feedback := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hist_succ, Fin.snoc_castSucc]
    rw [hprev, ih, hist_apply_last]
    by_cases ha : action alg n ω = a
    · simp only [Round.action, Round.feedback, ha, ↓reduceIte, pullCount_add_one, sum_range_succ,
        reward_eq]
    · simp only [Round.action, ha, ↓reduceIte, add_zero, pullCount_eq_pullCount_of_action_ne ha]

/-- Along an array-model run, the empirical law of the rewards of an arm `a` already pulled in the
history of `n` rounds is `P̂_{a, N_a(n)} = N_a(n)⁻¹ ∑_{l < N_a(n)} δ_{ω.2 l a}`. -/
lemma empiricalLaw_hist_eq (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) {a : α} {n : ℕ}
    (hN : pullCount (action alg) a n ω ≠ 0) :
    LMLExplore.empiricalLaw univ (fun s ↦ (hist alg ω n s).action)
        (fun s ↦ (hist alg ω n s).feedback) a =
      (pullCount (action alg) a n ω : ℝ≥0∞)⁻¹ •
        ∑ l ∈ range (pullCount (action alg) a n ω), Measure.dirac (ω.2 l a) := by
  have hc : #{i ∈ (univ : Finset (Fin n)) | (hist alg ω n i).action = a} =
      pullCount (action alg) a n ω := by
    rw [pullCount_action_eq]; rfl
  rw [LMLExplore.empiricalLaw_eq_smul_sum (hc ▸ hN), hc, sum_dirac_hist_eq]

/-- The threshold `g(t, n)` is non-decreasing in the round `t`. -/
lemma klucbKurtThreshold_mono {t T : ℕ} (h : t ≤ T) (n : ℕ) :
    klucbKurtThreshold t n ≤ klucbKurtThreshold T n := by
  have h3 : (3 : ℝ) ≤ ((max t 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right t 3
  have htT : ((max t 3 : ℕ) : ℝ) ≤ ((max T 3 : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_right 3 h
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl : Real.log ((max t 3 : ℕ) : ℝ) ≤ Real.log ((max T 3 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) htT
  have hl0 : 0 < Real.log ((max t 3 : ℕ) : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) h3)
  have hll := Real.log_le_log hl0 hl
  unfold klucbKurtThreshold
  linarith

/-- [INC-P005, proof of Lemma `lem:decomp`, the last sum] At a round `t ≤ T` where the arm `a` has
been pulled `N = N_a(t) ≥ 1` times and its index is at least `μ`, `N 𝒦(P̂_{a,N}, μ') ≤ g(T, N)` for
every `μ' < μ`: some level `μ'' > μ'` of the set defining the index has
`N 𝒦(P̂_{a,N}, μ'') ≤ g(t, N)`, and `𝒦` is non-decreasing in the level, `g` in the round. -/
lemma mul_dInf_le_of_le_klucbKurtIndex {κ : ℝ} {alg : Algorithm Unit α ℝ} {ω : ProbSpace α ℝ}
    {a : α} {t T : ℕ} (htT : t ≤ T) (hN : pullCount (action alg) a t ω ≠ 0) {μ μ' : ℝ}
    (hμ' : μ' < μ) (hU : (μ : EReal) ≤ klucbKurtIndex κ t (hist alg ω t) a) :
    (pullCount (action alg) a t ω : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((pullCount (action alg) a t ω : ℝ≥0∞)⁻¹ •
          ∑ l ∈ range (pullCount (action alg) a t ω), Measure.dirac (ω.2 l a)) μ' ≤
      ENNReal.ofReal (klucbKurtThreshold T (pullCount (action alg) a t ω)) := by
  have hN' : pullCount' t (hist alg ω t) a ≠ 0 := by rwa [← pullCount_action_eq]
  simp only [klucbKurtIndex, hN', ↓reduceIte] at hU
  rw [← pullCount_action_eq, empiricalLaw_hist_eq alg ω hN] at hU
  obtain ⟨_, ⟨μ'', hμ'', rfl⟩, hlt⟩ :=
    lt_sSup_iff.1 ((EReal.coe_lt_coe_iff.2 hμ').trans_le hU)
  calc _ ≤ (pullCount (action alg) a t ω : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((pullCount (action alg) a t ω : ℝ≥0∞)⁻¹ •
          ∑ l ∈ range (pullCount (action alg) a t ω), Measure.dirac (ω.2 l a)) μ'' := by
        gcongr
        exact Incognita.BatchedBandits.dInf_mono _ _ (EReal.coe_lt_coe_iff.1 hlt).le
    _ ≤ _ := hμ''
    _ ≤ _ := ENNReal.ofReal_le_ofReal (klucbKurtThreshold_mono htT _)

end ArrayBridge

/-- [INC-P005, Lemma `lem:decomp`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm and `a⋆` an arm
with `m_{a⋆} = m⋆`. For every `δ > 0`, every `T ≥ 3` and every run of `KL-UCB-Kurt`,
`N_a(T) ≤ 1 + A + B` with `A = ∑_{t=K}^{T-1} 1{U_{a⋆}(t) < m⋆}` and
`B = ∑_{s=1}^{T} 1{s 𝒦(P̂_{a,s}, m⋆ - δ) ≤ g(T, s)}`. As in the paper; the run is almost every
`ω` of the array model (`ae_isKLUCBKurt_action`). The hypotheses `ν ∈ 𝓗_κ^α`, `Δ_a > 0`,
`Δ_{a⋆} = 0` and `T ≥ 3` are not used: the claim holds for every arms `a`, `a⋆` and every `T`. -/
@[nolint unusedArguments]
theorem klucbKurt_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (_ha : 0 < Bandits.gap ν a) {aStar : α} (_haStar : Bandits.gap ν aStar = 0)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (_hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      Learning.pullCount (Bandits.ArrayModel.action alg) a T ω ≤
        1 + ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Incognita.StochasticBandits.klucbKurtIndex κ t (Bandits.ArrayModel.hist alg ω t)
                aStar < (((⨆ b, ∫ x, id x ∂(ν b)) : ℝ) : EReal)).card +
          ((Finset.Icc 1 T).filter fun s : ℕ ↦
              (s : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
                ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
                ((⨆ b, ∫ x, id x ∂(ν b)) - δ) ≤
              ENNReal.ofReal (Incognita.StochasticBandits.klucbKurtThreshold T s)).card := by
  have : StandardBorelSpace α := inferInstance
  filter_upwards [ae_isKLUCBKurt_action hκ halg ν] with ω hω
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set K := Fintype.card α
  -- every arm is pulled once in the first `K` rounds
  have hK : ∀ b, pullCount (action alg) b K ω = 1 :=
    LMLExplore.pullCount_card_eq_one_of_forall_pullCount_action_eq_zero fun t ht ↦ by
      obtain ⟨b, hb⟩ := LMLExplore.exists_pullCount_eq_zero_of_lt_card (A := action alg) (ω := ω) ht
      rw [pullCount_action_eq] at hb ⊢
      exact (hω t).1 ⟨b, hb⟩
  rcases le_or_gt T K with hTK | hTK
  · exact ((pullCount_mono (A := action alg) a hTK ω).trans_eq (hK a)).trans (by omega)
  have hpull : pullCount (action alg) a T ω =
      pullCount (action alg) a K ω + ((Ico K T).filter fun t ↦ action alg t ω = a).card := by
    have hsplit : range T = range K ∪ Ico K T := by
      ext t; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range K) (Ico K T) := by
      rw [Finset.disjoint_left]; intro t ht; simp only [mem_range, mem_Ico] at ht ⊢; omega
    simp only [pullCount, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  set A := (Ico K T).filter fun t ↦ klucbKurtIndex κ t (hist alg ω t) aStar < (m : EReal)
  set D := (Ico K T).filter fun t ↦
    action alg t ω = a ∧ ¬ klucbKurtIndex κ t (hist alg ω t) aStar < (m : EReal)
  set B := (Icc 1 T).filter fun s : ℕ ↦ (s : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
    ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) (m - δ) ≤
      ENNReal.ofReal (klucbKurtThreshold T s)
  have hsplit : ((Ico K T).filter fun t ↦ action alg t ω = a).card ≤ A.card + D.card := by
    refine (card_le_card fun t ht ↦ ?_).trans (card_union_le A D)
    obtain ⟨htI, hta⟩ := mem_filter.1 ht
    by_cases hU : klucbKurtIndex κ t (hist alg ω t) aStar < (m : EReal)
    · exact mem_union_left _ (mem_filter.2 ⟨htI, hU⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨htI, hta, hU⟩)
  have hDB : D.card ≤ B.card := by
    refine card_le_card_of_injOn (fun t ↦ pullCount (action alg) a t ω) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    · obtain ⟨htI, hta, hU⟩ := mem_filter.1 (Finset.mem_coe.1 ht)
      obtain ⟨htK, htT⟩ := mem_Ico.1 htI
      have hN1 : 1 ≤ pullCount (action alg) a t ω :=
        (hK a).symm.le.trans (pullCount_mono (A := action alg) a htK ω)
      have hall : ∀ b, pullCount' t (hist alg ω t) b ≠ 0 := fun b ↦ by
        rw [← pullCount_action_eq]
        exact (Nat.lt_of_lt_of_le zero_lt_one
          ((hK b).symm.le.trans (pullCount_mono (A := action alg) b htK ω))).ne'
      have hUa : (m : EReal) ≤ klucbKurtIndex κ t (hist alg ω t) a :=
        (not_lt.1 hU).trans (hta ▸ (hω t).2 hall aStar)
      refine Finset.mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨hN1, ?_⟩, ?_⟩)
      · exact (pullCount_le (A := action alg) a t ω).trans htT.le
      · exact mul_dInf_le_of_le_klucbKurtIndex htT.le (by omega) (by linarith) hUa
    · have h1 := (mem_filter.1 (Finset.mem_coe.1 ht₁)).2.1
      have h2 := (mem_filter.1 (Finset.mem_coe.1 ht₂)).2.1
      exact LMLExplore.injective_pullCount_action (action alg) ω <|
        Prod.ext (by dsimp only; rw [h1, h2]; exact h) (h1.trans h2.symm)
  rw [hpull, hK a]
  omega

end Incognita.P005
