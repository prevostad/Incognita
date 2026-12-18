/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.FiniteSupport
public import Incognita.StochasticBandits.KLUCBKurt
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-! # P005, `lem:index`(i), second claim: the index is Borel and `KL-UCB-Kurt` is well defined

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_wellDefined`, as Step 4 of the
paper's proof of `lem:index`:

* `measurable_dInf_empiricalLaw_hist`: `𝒦(P̂_a, μ)` is a measurable function of the history. The
  empirical law of `a` only depends on the indicators of the pulls of `a` (finitely many values) and
  on the rewards; for fixed indicators it is the empirical law of the rewards at the pulls of `a`,
  and `kinf_empirical_usc` applies.
* `measurable_klucbKurtIndex`: the set `S = {μ : N_a 𝒦(P̂_a, μ) ≤ g}` is unbounded below
  (`𝒦` is non-decreasing in `μ`, `prop:dual`(i)), so its supremum is the supremum over `μ ∈ ℚ` of
  `μ` if `μ ∈ S` and `-∞` otherwise, a countable supremum of measurable functions.
* `klucbKurt_wellDefined`: the deterministic learner that pulls the first arm not yet pulled
  (LML's measurable `argmax` of the indicator of the unpulled arms), and otherwise an arm of maximal
  index (LML's measurable `argmax` of the indices).
-/

@[expose] public section

open MeasureTheory Learning Finset

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The empirical law of the key `a` is the empirical law of the key `true` for the indicators of
`a`. -/
lemma empiricalLaw_eq_decide {ι α β : Type*} [MeasurableSpace β] [DecidableEq α] (u : Finset ι)
    (x : ι → α) (y : ι → β) (a : α) :
    LMLExplore.empiricalLaw u x y a =
      LMLExplore.empiricalLaw u (fun i ↦ decide (x i = a)) y true := by
  have hfilter : ({i ∈ u | x i = a} : Finset ι) = {i ∈ u | decide (x i = a) = true} :=
    Finset.filter_congr fun i _ ↦ by simp
  by_cases h : #{i ∈ u | x i = a} = 0
  · rw [LMLExplore.empiricalLaw_of_card_eq_zero h,
      LMLExplore.empiricalLaw_of_card_eq_zero (hfilter ▸ h)]
  · rw [LMLExplore.empiricalLaw_eq_smul_sum h, LMLExplore.empiricalLaw_eq_smul_sum (hfilter ▸ h),
      hfilter]

/-- For fixed indicators `v` of the visits, `𝒦(P̂, μ)` of the empirical law of the visited values is
a measurable function of the values: `kinf_empirical_usc` on the visited coordinates. -/
lemma measurable_dInf_empiricalLaw_bool {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (v : Fin n → Bool) (μ : ℝ) :
    Measurable fun y : Fin n → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      (LMLExplore.empiricalLaw Finset.univ v y true) μ := by
  by_cases h : #{i ∈ (Finset.univ : Finset (Fin n)) | v i = true} = 0
  · simp_rw [LMLExplore.empiricalLaw_of_card_eq_zero h]
    exact measurable_const
  · set A := ({i ∈ (Finset.univ : Finset (Fin n)) | v i = true} : Finset (Fin n)) with hA
    set e := A.equivFin.symm
    have heq : (fun y : Fin n → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
        (LMLExplore.empiricalLaw Finset.univ v y true) μ) =
        (fun z : Fin A.card → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
          ((A.card : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (z j)) μ) ∘ (fun y j ↦ y (e j)) := by
      funext y
      simp only [Function.comp_apply]
      rw [LMLExplore.empiricalLaw_eq_smul_sum h, ← hA,
        (Finset.sum_coe_sort A fun i ↦ Measure.dirac (y i)).symm.trans
          (e.sum_comp fun i : A ↦ Measure.dirac (y i)).symm]
    rw [heq]
    exact (kinf_empirical_usc hκ (Nat.one_le_iff_ne_zero.2 h) μ).2.comp (by fun_prop)

/-- [INC-P005, proof of Lemma `lem:index`, Step 4] `𝒦(P̂_a, μ)`, for the empirical law `P̂_a` of the
rewards of the arm `a` in a history, is a measurable function of the history. -/
lemma measurable_dInf_empiricalLaw_hist {α : Type*} [DecidableEq α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ) (n : ℕ) (a : α) (μ : ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a)
        μ := by
  have hG : Measurable fun p : (Fin n → ℝ) × (Fin n → Bool) ↦
      LMLExplore.Bandits.dInf (kurtosisLaws κ)
        (LMLExplore.empiricalLaw Finset.univ p.2 p.1 true) μ :=
    measurable_from_prod_countable_left fun v ↦ measurable_dInf_empiricalLaw_bool hκ v μ
  simp_rw [empiricalLaw_eq_decide Finset.univ _ _ a]
  refine hG.comp (f := fun h : Hist Unit α ℝ n ↦
    ((fun s ↦ (h s).feedback), (fun s ↦ decide ((h s).action = a)))) ?_
  refine Measurable.prod (Measurable.of_eval fun s ↦ ?_) (Measurable.of_eval fun s ↦ ?_)
  · exact measurable_snd.snd.comp (measurable_pi_apply s)
  · exact (measurable_of_countable fun c : α ↦ decide (c = a)).comp
      (measurable_snd.fst.comp (measurable_pi_apply s))

/-- [INC-P005, proof of Lemma `lem:index`, Step 4] The index `U_a` is a measurable function of the
history: on the histories where `a` has been pulled, `U_a = sup_{q ∈ ℚ} ψ_q` with `ψ_q = q` if
`N_a 𝒦(P̂_a, q) ≤ g` and `-∞` otherwise, since the set of such `μ ∈ ℝ` is unbounded below. -/
lemma measurable_klucbKurtIndex {α : Type*} [DecidableEq α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ) (n : ℕ) (a : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ klucbKurtIndex κ n h a := by
  classical
  set N := fun h : Hist Unit α ℝ n ↦ pullCount' n h a with hN_def
  have hN : Measurable N := measurable_pullCount' n a
  set f := fun (h : Hist Unit α ℝ n) (μ : ℝ) ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
    (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ
    with hf_def
  have hf : ∀ μ, Measurable fun h ↦ f h μ := measurable_dInf_empiricalLaw_hist hκ n a
  set S := fun h ↦ {μ : ℝ | (N h : ℝ≥0∞) * f h μ ≤ ENNReal.ofReal (klucbKurtThreshold n (N h))}
    with hS_def
  have hS : ∀ h, N h ≠ 0 → ∀ μ' μ, μ' ≤ μ → μ ∈ S h → μ' ∈ S h := by
    intro h hN0 μ' μ hle hμ
    have : IsProbabilityMeasure (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action)
        (fun s ↦ (h s).feedback) a) :=
      LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero hN0
    exact le_trans (mul_le_mul_right ((kinf_mono_rightContinuous hκ _).1 hle) _) hμ
  have hsup : ∀ h, N h ≠ 0 → sSup ((fun μ : ℝ ↦ (μ : EReal)) '' S h) =
      ⨆ q : ℚ, if (q : ℝ) ∈ S h then ((q : ℝ) : EReal) else ⊥ := by
    intro h h0
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨μ, hμ, rfl⟩
      by_contra hlt
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
      have hqS : (q : ℝ) ∈ S h := hS h h0 _ _ (EReal.coe_lt_coe_iff.1 hq2).le hμ
      have hle := le_iSup (fun q : ℚ ↦ if (q : ℝ) ∈ S h then ((q : ℝ) : EReal) else ⊥) q
      simp only [hqS, ite_true] at hle
      exact absurd hle (not_le.2 hq1)
    · refine iSup_le fun q ↦ ?_
      split_ifs with hq
      · exact le_sSup ⟨q, hq, rfl⟩
      · exact bot_le
  have heq : (fun h ↦ klucbKurtIndex κ n h a) = fun h ↦ if N h = 0 then ⊤ else
      ⨆ q : ℚ, if (q : ℝ) ∈ S h then ((q : ℝ) : EReal) else ⊥ := by
    funext h
    unfold klucbKurtIndex
    split_ifs with h0
    · rfl
    · exact hsup h h0
  rw [heq]
  refine Measurable.ite (hN (measurableSet_singleton 0)) measurable_const
    (Measurable.iSup fun q ↦ Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le
    (((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ≥0∞))).comp hN).mul (hf q))
    ((measurable_from_nat (f := fun k : ℕ ↦ ENNReal.ofReal (klucbKurtThreshold n k))).comp hN)

/-- [INC-P005, Lemma `lem:index`(i), the index and the algorithm] Let `κ > 1`. The index `U_a(t)` is
a Borel function of the rewards observed up to round `t` (`measurable_klucbKurtIndex`), so
`KL-UCB-Kurt` is a well-defined algorithm: the deterministic learner that pulls an arm not yet
pulled while there is one, and otherwise an arm of maximal index (LML's measurable `argmax`). -/
theorem klucbKurt_wellDefined {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ) :
    (∀ (n : ℕ) (a : α), Measurable (fun h : Learning.Hist Unit α ℝ n ↦
        Incognita.StochasticBandits.klucbKurtIndex κ n h a)) ∧
      ∃ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsKLUCBKurt κ alg := by
  classical
  have := Fintype.ofFinite α
  have hidx : ∀ (n : ℕ) (a : α), Measurable (fun h : Hist Unit α ℝ n ↦ klucbKurtIndex κ n h a) :=
    fun n a ↦ measurable_klucbKurtIndex hκ n a
  refine ⟨hidx, ?_⟩
  set choice : (n : ℕ) → Hist Unit α ℝ n → α := fun n h ↦
    if ∃ b, pullCount' n h b = 0 then
      argmax (fun b ↦ if pullCount' n h b = 0 then (1 : EReal) else 0)
    else argmax (fun b ↦ klucbKurtIndex κ n h b) with hchoice
  have hmeas : ∀ n, Measurable (choice n) := fun n ↦ by
    refine Measurable.ite ?_ (measurable_argmax.comp (Measurable.of_eval fun b ↦
      Measurable.ite ((measurable_pullCount' n b) (measurableSet_singleton 0)) measurable_const
        measurable_const)) (measurable_argmax.comp (Measurable.of_eval fun b ↦ hidx n b))
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b ↦ (measurable_pullCount' n b) (measurableSet_singleton 0)
  refine ⟨{ policy := fun n ↦
              ProbabilityTheory.Kernel.deterministic (fun x : Hist Unit α ℝ n × Unit ↦ choice n x.1)
                ((hmeas n).comp measurable_fst) }, ?_, ?_⟩
  · intro n x hx
    simp only [ProbabilityTheory.Kernel.deterministic_apply]
    refine Measure.dirac_apply_of_mem ?_
    simp only [hchoice, hx, ite_true, Set.mem_ofPred_eq]
    obtain ⟨b, hb⟩ := hx
    have hmax := isMaxOn_univ_iff.1
      (isMaxOn_argmax (fun b ↦ if pullCount' n x.1 b = 0 then (1 : EReal) else 0)) b
    by_contra hne
    simp only [hb, hne, ite_true, ite_false] at hmax
    exact absurd hmax (not_le.2 zero_lt_one)
  · intro n x hx
    simp only [ProbabilityTheory.Kernel.deterministic_apply]
    refine Measure.dirac_apply_of_mem ?_
    have hnot : ¬ ∃ b, pullCount' n x.1 b = 0 := fun ⟨b, hb⟩ ↦ hx b hb
    simp only [hchoice, hnot, ite_false, Set.mem_ofPred_eq]
    exact fun b ↦ isMaxOn_univ_iff.1 (isMaxOn_argmax _) b

end Incognita.P005
