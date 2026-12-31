/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.HasCondDistrib
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import LeanMachineLearning.SequentialLearning.StationaryEnv

/-! # Learners with a hidden state

A learner with a hidden state `s ∈ S` pulls the arm `act s`, sees a feedback `y`, and draws its next
state from `U (s, y)`. For finitely many arms, one LML `Algorithm` has the same law of actions: it
draws its action from the law of `act s`, where `s` has the conditional law of the hidden state
given the history (a filter). The filter does not depend on the bandit.

## Main statements

* `exists_filter_step`: one step of the filter.
* `exists_algorithm_hiddenState`: the algorithm; the total cost of its actions is bounded
  by any function that satisfies the dynamic programming inequality on `S`, in every bandit.

Draft (not reviewed, namespace `Incognita.Exploration.P017`), without `sorry`: a part of the proof
of [INC-P017, Theorem `thm:attain`]. It waits for the proof pull requests of `attain_upper`, which
move it to `Incognita/ForLML/SequentialLearning/HiddenState.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Incognita.Exploration.P017

open Learning

variable {α 𝓨 S H : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace 𝓨] [MeasurableSpace S] [MeasurableSpace H]

/-- **One step of the filter**: from the law `κ h` of the hidden state, the law of the next hidden
state given the action `a` and the feedback `y`. -/
lemma exists_filter_step [Countable α] (κ : Kernel H S) [IsMarkovKernel κ] {act : S → α}
    (hact : Measurable act) (U : Kernel (S × 𝓨) S) [IsMarkovKernel U] :
    ∃ κ' : Kernel (H × α × 𝓨) S, IsMarkovKernel κ' ∧ ∀ h a y (f : S → ℝ≥0∞), Measurable f →
      κ h (act ⁻¹' {a}) * ∫⁻ s, f s ∂κ' (h, a, y) =
        ∫⁻ s in act ⁻¹' {a}, ∫⁻ s', f s' ∂U (s, y) ∂κ h := by
  classical
  have hs : ∀ a, MeasurableSet (act ⁻¹' {a}) := fun a ↦ hact (measurableSet_singleton a)
  have hU : ∀ y, Measurable fun s ↦ U (s, y) := fun y ↦ U.measurable.comp measurable_prodMk_right
  let m : H × α × 𝓨 → Measure S := fun p ↦
    if κ p.1 (act ⁻¹' {p.2.1}) = 0 then (κ p.1).bind fun s ↦ U (s, p.2.2)
    else (κ p.1 (act ⁻¹' {p.2.1}))⁻¹ •
      ((κ p.1).restrict (act ⁻¹' {p.2.1})).bind fun s ↦ U (s, p.2.2)
  have hm : Measurable m := by
    have h1 : Measurable fun q : α × (H × 𝓨) ↦ m (q.2.1, q.1, q.2.2) := by
      refine measurable_from_prod_countable_right fun a ↦ ?_
      have hc : Measurable fun q : H × 𝓨 ↦ κ q.1 (act ⁻¹' {a}) :=
        (κ.measurable_coe (hs a)).comp measurable_fst
      refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
      have hf : Measurable fun q : (H × 𝓨) × S ↦ U (q.2, q.1.2) t :=
        (U.measurable_coe ht).comp (by fun_prop)
      have h2 : ∀ q : H × 𝓨, m (q.1, a, q.2) t = if κ q.1 (act ⁻¹' {a}) = 0 then
          ∫⁻ s, U (s, q.2) t ∂κ q.1 else
          (κ q.1 (act ⁻¹' {a}))⁻¹ * ∫⁻ s in act ⁻¹' {a}, U (s, q.2) t ∂κ q.1 := fun q ↦ by
        simp only [m]
        split_ifs
        · rw [Measure.bind_apply ht (hU _).aemeasurable]
        · rw [smul_apply, Measure.bind_apply ht (hU _).aemeasurable, smul_eq_mul]
      simp only [h2]
      refine Measurable.ite (hc (measurableSet_singleton 0)) ?_ (hc.inv.mul ?_)
      · exact hf.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
      · have h3 := hf.lintegral_kernel_prod_right'
          (κ := (κ.restrict (hs a)).comap Prod.fst measurable_fst)
        simpa only [Kernel.comap_apply, Kernel.restrict_apply] using h3
    exact h1.comp (f := fun p : H × α × 𝓨 ↦ (p.2.1, (p.1, p.2.2))) (by fun_prop)
  have hbind : ∀ (μ : Measure S) y (f : S → ℝ≥0∞), Measurable f →
      ∫⁻ s, f s ∂(μ.bind fun s ↦ U (s, y)) = ∫⁻ s, ∫⁻ s', f s' ∂U (s, y) ∂μ := fun μ y f hf ↦
    Measure.lintegral_bind (hU y).aemeasurable hf.aemeasurable
  refine ⟨⟨m, hm⟩, ⟨fun p ↦ ⟨?_⟩⟩, fun h a y f hf ↦ ?_⟩
  · change m p Set.univ = 1
    simp only [m]
    split_ifs with h0
    · rw [Measure.bind_apply .univ (hU _).aemeasurable]
      simp
    · rw [smul_apply, Measure.bind_apply .univ (hU _).aemeasurable, smul_eq_mul]
      simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
  · change κ h (act ⁻¹' {a}) * ∫⁻ s, f s ∂m (h, a, y) = _
    simp only [m]
    split_ifs with h0
    · rw [h0, zero_mul, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
    · rw [lintegral_smul_measure, hbind _ _ _ hf, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- **A learner with a hidden state is an algorithm**: for finitely many arms, there is one LML
algorithm whose total cost over `T` rounds is, in every bandit `ν` and for every cost `c` of the
arms, at most the mean of `J T` for the first hidden state, when `J` satisfies the dynamic
programming inequality of the learner that pulls `act s` and draws its next state from `U`. -/
theorem exists_algorithm_hiddenState [Finite α] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {act : S → α} (hact : Measurable act) (U : Kernel (S × 𝓨) S) [IsMarkovKernel U] :
    ∃ alg : Algorithm Unit α 𝓨, ∀ (ν : Kernel α 𝓨) [IsMarkovKernel ν] (c : α → ℝ≥0∞)
      (J : ℕ → S → ℝ≥0∞), (∀ t, Measurable (J t)) →
      (∀ t s, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) ≤ J (t + 1) s) →
      ∀ T, ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        ∫⁻ s, J T s ∂μ₀ := by
  have := Fintype.ofFinite α
  -- the filter
  let P : ∀ n, Kernel (Hist Unit α 𝓨 n) S → Kernel (Hist Unit α 𝓨 (n + 1)) S → Prop :=
    fun n κ κ' ↦ ∀ (h : Hist Unit α 𝓨 (n + 1)) (f : S → ℝ≥0∞), Measurable f →
      κ (fun i ↦ h i.castSucc) (act ⁻¹' {(h (Fin.last n)).action}) * ∫⁻ s, f s ∂κ' h =
        ∫⁻ s in act ⁻¹' {(h (Fin.last n)).action}, ∫⁻ s', f s' ∂U (s, (h (Fin.last n)).feedback)
          ∂κ (fun i ↦ h i.castSucc)
  have hstep : ∀ n (κ : {κ : Kernel (Hist Unit α 𝓨 n) S // IsMarkovKernel κ}),
      ∃ κ' : {κ : Kernel (Hist Unit α 𝓨 (n + 1)) S // IsMarkovKernel κ}, P n κ.val κ'.val :=
    fun n κ ↦ by
      have := κ.property
      obtain ⟨κ', hκ', h⟩ := exists_filter_step κ.val hact U
      exact ⟨⟨κ'.comap (fun h ↦ (fun i ↦ h i.castSucc, (h (Fin.last n)).action,
        (h (Fin.last n)).feedback)) (by fun_prop), inferInstance⟩, fun h' f hf ↦ h _ _ _ f hf⟩
  choose next hnext using hstep
  let F : ∀ n, {κ : Kernel (Hist Unit α 𝓨 n) S // IsMarkovKernel κ} := fun n ↦
    Nat.rec ⟨Kernel.const _ μ₀, inferInstance⟩ (fun n κ ↦ next n κ) n
  have hF : ∀ n, IsMarkovKernel (F n).val := fun n ↦ (F n).property
  have hP : ∀ n, P n (F n).val (F (n + 1)).val := fun n ↦ hnext n (F n)
  have hmk : ∀ n, IsMarkovKernel ((F n).val.map act) := fun n ↦ Kernel.IsMarkovKernel.map _ hact
  let alg : Algorithm Unit α 𝓨 :=
    { policy := fun n ↦ ((F n).val.map act).comap Prod.fst measurable_fst }
  refine ⟨alg, fun ν _ c J hJ hrec T ↦ ?_⟩
  set Pr := trajMeasure alg (Environment.bandit ν)
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hcm : Measurable c := measurable_of_finite c
  -- one round
  have hround : ∀ n t,
      ∫⁻ ω, c (IT.action n ω) + ∫⁻ s, J t s ∂(F (n + 1)).val (IT.hist (n + 1) ω) ∂Pr ≤
      ∫⁻ ω, ∫⁻ s, J (t + 1) s ∂(F n).val (IT.hist n ω) ∂Pr := fun n t ↦ by
    let snoc : (Hist Unit α 𝓨 n × α) × 𝓨 → Hist Unit α 𝓨 (n + 1) := fun q ↦
      Fin.snoc q.1.1 ((), q.1.2, q.2)
    have hsnoc : Measurable snoc := by
      refine Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [snoc, Fin.snoc_last]; fun_prop
      · simp only [snoc, Fin.snoc_castSucc]; fun_prop
    let G : Hist Unit α 𝓨 n × α → 𝓨 → ℝ≥0∞ := fun q y ↦ ∫⁻ s, J t s ∂(F (n + 1)).val (snoc (q, y))
    have hG : Measurable (Function.uncurry G) := ((hJ t).lintegral_kernel).comp hsnoc
    have h1 := (hseq.hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral
      (g := fun q ↦ c q.1.2 + G (q.1.1.1, q.1.2) q.2)
      ((hcm.comp measurable_fst.snd).add (hG.comp (by fun_prop :
        Measurable fun q : ((Hist Unit α 𝓨 n × Unit) × α) × 𝓨 ↦ ((q.1.1.1, q.1.2), q.2))))
    have hGν : Measurable fun q : Hist Unit α 𝓨 n × α ↦ ∫⁻ y, G q y ∂ν q.2 :=
      hG.lintegral_kernel_prod_right' (κ := ν.comap Prod.snd measurable_snd)
    have h2 := (hseq.hasCondDistrib_action n).lintegral_comp_prodMk_eq_lintegral_lintegral
      (g := fun q ↦ c q.2 + ∫⁻ y, G (q.1.1, q.2) y ∂ν q.2)
      ((hcm.comp measurable_snd).add (hGν.comp (by fun_prop :
        Measurable fun q : (Hist Unit α 𝓨 n × Unit) × α ↦ (q.1.1, q.2))))
    calc _ = ∫⁻ ω, c (IT.action n ω) + G (IT.hist n ω, IT.action n ω) (IT.feedback n ω) ∂Pr := by
          refine lintegral_congr fun ω ↦ ?_
          have : IT.hist (n + 1) ω = snoc ((IT.hist n ω, IT.action n ω), IT.feedback n ω) := by
            funext i
            refine Fin.lastCases ?_ (fun i ↦ ?_) i
            · simp only [snoc, Fin.snoc_last]; rfl
            · simp only [snoc, Fin.snoc_castSucc]; rfl
          rw [this]
      _ = ∫⁻ ω, ∫⁻ y, c (IT.action n ω) + G (IT.hist n ω, IT.action n ω) y
            ∂ν (IT.action n ω) ∂Pr := h1
      _ = ∫⁻ ω, c (IT.action n ω) + ∫⁻ y, G (IT.hist n ω, IT.action n ω) y
            ∂ν (IT.action n ω) ∂Pr := by
          refine lintegral_congr fun ω ↦ ?_
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, ∫⁻ a, c a + ∫⁻ y, G (IT.hist n ω, a) y ∂ν a
            ∂((F n).val.map act (IT.hist n ω)) ∂Pr := h2
      _ ≤ _ := lintegral_mono fun ω ↦ ?_
    set h := IT.hist n ω
    rw [Kernel.map_apply _ hact, lintegral_fintype]
    calc _ = ∑ a, ∫⁻ s in act ⁻¹' {a}, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s)
          ∂(F n).val h := by
          refine sum_congr rfl fun a _ ↦ ?_
          have hs : MeasurableSet (act ⁻¹' {a}) := hact (measurableSet_singleton a)
          have hUm : Measurable fun q : S × 𝓨 ↦ ∫⁻ s', J t s' ∂U q := (hJ t).lintegral_kernel
          rw [Measure.map_apply hact (measurableSet_singleton a), add_mul, mul_comm (c a),
            mul_comm (∫⁻ _, _ ∂_), ← lintegral_const_mul _
              (show Measurable (G (h, a)) from hG.comp measurable_prodMk_left)]
          have h3 : ∀ y, (F n).val h (act ⁻¹' {a}) * G (h, a) y =
              ∫⁻ s in act ⁻¹' {a}, ∫⁻ s', J t s' ∂U (s, y) ∂(F n).val h := fun y ↦ by
            have := hP n (snoc ((h, a), y)) (J t) (hJ t)
            simp only [snoc, Fin.snoc_castSucc, Fin.snoc_last] at this
            exact this
          simp only [h3]
          rw [lintegral_lintegral_swap (f := fun y s ↦ ∫⁻ s', J t s' ∂U (s, y))
            (hUm.comp measurable_swap).aemeasurable]
          have h4 : ∀ s ∈ act ⁻¹' {a}, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) =
              c a + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν a := fun s hs ↦ by
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hs
            rw [hs]
          rw [setLIntegral_congr_fun hs h4, lintegral_add_left measurable_const,
            setLIntegral_const, mul_comm (c a)]
      _ = ∫⁻ s, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) ∂(F n).val h := by
          rw [← lintegral_biUnion_finset
            (fun a _ b _ hab ↦ Disjoint.preimage act (by simpa using hab))
              fun a _ ↦ hact (measurableSet_singleton a)]
          have : ⋃ a ∈ (univ : Finset α), act ⁻¹' {a} = Set.univ := by ext; simp
          rw [this, setLIntegral_univ]
      _ ≤ _ := lintegral_mono fun s ↦ hrec t s
  -- the first `n` rounds
  have hall : ∀ n t, ∫⁻ ω, ∑ i ∈ range n, c (IT.action i ω) +
      ∫⁻ s, J t s ∂(F n).val (IT.hist n ω) ∂Pr ≤ ∫⁻ s, J (n + t) s ∂μ₀ := fun n ↦ by
    induction n with
    | zero =>
      intro t
      simp only [range_zero, sum_empty, zero_add]
      refine le_of_eq ?_
      change ∫⁻ _, ∫⁻ s, J t s ∂μ₀ ∂Pr = _
      simp
    | succ n ih =>
      intro t
      have hm : Measurable fun ω : ℕ → Round Unit α 𝓨 ↦ ∑ i ∈ range n, c (IT.action i ω) :=
        Finset.measurable_sum _ fun i _ ↦ hcm.comp (IT.measurable_action i)
      simp only [sum_range_succ, add_assoc]
      rw [lintegral_add_left hm]
      refine (add_le_add le_rfl (hround n t)).trans ?_
      rw [← lintegral_add_left hm, show n + (1 + t) = n + (t + 1) by ring]
      exact ih (t + 1)
  exact (lintegral_mono fun ω ↦ le_self_add).trans ((hall T 0).trans_eq (by simp))

end Incognita.Exploration.P017
