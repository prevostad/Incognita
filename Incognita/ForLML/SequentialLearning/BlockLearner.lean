/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.Probability.ProductMeasure
public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Learners with a hidden state, and learners that play in blocks

* `lintegral_round`, `lintegral_pullCount_feedback`: one round against a bandit, for `∫⁻`.
* `exists_algorithm_hiddenState`: a learner that pulls the arm `act s` of a hidden state `s` and
  draws its next state from `U (s, y)`, where `y` is the feedback, is one LML `Algorithm`: it draws
  its action from the conditional law of `act s` given the history (a filter, `exists_filter_step`),
  which does not depend on the bandit.
* `exists_algorithm_blocks`: so is a learner that plays in blocks, with a randomised state. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Learning

variable {α 𝓨 S M : Type*} [MeasurableSpace α] [MeasurableSpace 𝓨] [MeasurableSpace S]
  [MeasurableSpace M]

/-- **One round against a bandit**: the action is drawn from the policy, then the feedback from the
law of the arm. -/
lemma lintegral_round (alg : Algorithm Unit α 𝓨) (ν : Kernel α 𝓨) [IsMarkovKernel ν] (n : ℕ)
    {Φ : (Hist Unit α 𝓨 n × α) × 𝓨 → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ ((IT.hist n ω, IT.action n ω), IT.feedback n ω)
        ∂(trajMeasure alg (Environment.bandit ν)) =
      ∫⁻ ω, ∫⁻ a, ∫⁻ y, Φ ((IT.hist n ω, a), y) ∂ν a ∂alg.policy n (IT.hist n ω, ())
        ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have h1 : Measurable fun q : Hist Unit α 𝓨 n × α ↦ ∫⁻ y, Φ (q, y) ∂ν q.2 :=
    hΦ.lintegral_kernel_prod_right' (κ := ν.comap Prod.snd measurable_snd)
  exact ((hseq.hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ Φ ((q.1.1.1, q.1.2), q.2)) (by fun_prop)).trans
      ((hseq.hasCondDistrib_action n).lintegral_comp_prodMk_eq_lintegral_lintegral
        (g := fun q ↦ ∫⁻ y, Φ ((q.1.1, q.2), y) ∂ν q.2)
          (h1.comp (measurable_fst.fst.prodMk measurable_snd)))

variable [MeasurableSingletonClass α]

/-- **The feedback is fresh**: given the arm of the round `n` and the number `R n` of its past
pulls, the law of the feedback is the law of the arm. -/
lemma lintegral_pullCount_feedback [Countable α] [DecidableEq α] (alg : Algorithm Unit α 𝓨)
    (ν : Kernel α 𝓨) [IsMarkovKernel ν] {R : ℕ → (ℕ → Round Unit α 𝓨) → ℕ}
    (hR : R = fun n ω ↦ pullCount' n (IT.hist n ω) (IT.action n ω)) (n : ℕ)
    {F : (ℕ × α) × 𝓨 → ℝ≥0∞} (hF : ∀ p, Measurable fun y ↦ F (p, y)) :
    Measurable (fun ω ↦ F ((R n ω, IT.action n ω), IT.feedback n ω)) ∧
    ∫⁻ ω, F ((R n ω, IT.action n ω), IT.feedback n ω) ∂(trajMeasure alg (Environment.bandit ν)) =
      ∫⁻ ω, ∫⁻ y, F ((R n ω, IT.action n ω), y) ∂ν (IT.action n ω)
        ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hG : Measurable fun q : ((Hist Unit α 𝓨 n × Unit) × α) × 𝓨 ↦
      F ((pullCount' n q.1.1.1 q.1.2, q.1.2), q.2) := (measurable_from_prod_countable_right hF).comp
    ((((measurable_uncurry_pullCount' n).comp (measurable_fst.fst.fst.prodMk
      measurable_fst.snd)).prodMk measurable_fst.snd).prodMk measurable_snd)
  have hm : Measurable fun ω : ℕ → Round Unit α 𝓨 ↦
    (((IT.hist n ω, ()), IT.action n ω), IT.feedback n ω) := by fun_prop
  subst hR
  exact ⟨hG.comp hm, ((IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit
    ν)).hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral hG⟩

/-- **One step of the filter**: from the law `κ h` of the hidden state, the law of the next hidden
state given the feedback `y` and the action `a`. -/
lemma exists_filter_step [Countable α] {H : Type*} [MeasurableSpace H] [StandardBorelSpace S]
    [Nonempty S] (κ : Kernel H S) [IsMarkovKernel κ] {act : S → α} (hact : Measurable act)
    (U : Kernel (S × 𝓨) S) [IsMarkovKernel U] :
    ∃ κ' : Kernel ((H × 𝓨) × α) S, IsMarkovKernel κ' ∧ ∀ h y a (f : S → ℝ≥0∞), Measurable f →
      κ h (act ⁻¹' {a}) * ∫⁻ s, f s ∂κ' ((h, y), a) =
        ∫⁻ s in act ⁻¹' {a}, ∫⁻ s', f s' ∂U (s, y) ∂κ h := by
  classical
  let η : Kernel (H × 𝓨) (α × S) := ((κ.prodMkRight 𝓨) ⊗ₖ
    (U.comap (fun p : (H × 𝓨) × S ↦ (p.2, p.1.2)) (by fun_prop))).map fun q ↦ (act q.1, q.2)
  have hηM : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ (by fun_prop)
  refine ⟨η.condKernel, inferInstance, fun h y a f hf ↦ ?_⟩
  have ha := measurableSet_singleton a
  -- the integral of `1_{a} g` under the law of the action and of the next state
  have hη : ∀ g : S → ℝ≥0∞, Measurable g → η.fst (h, y) {a} * ∫⁻ s, g s ∂η.condKernel ((h, y), a) =
      ∫⁻ s in act ⁻¹' {a}, ∫⁻ s', g s' ∂U (s, y) ∂κ h := fun g hg ↦ by
    have hm : Measurable fun p : α × S ↦ ({a} : Set α).indicator (fun _ ↦ g p.2) p.1 :=
      (hg.comp measurable_snd).indicator (measurable_fst ha)
    have h1 : ∫⁻ p, ({a} : Set α).indicator (fun _ ↦ g p.2) p.1 ∂η (h, y) =
        ∫⁻ s in act ⁻¹' {a}, ∫⁻ s', g s' ∂U (s, y) ∂κ h := by
      have hm' : Measurable fun q : S × S ↦ (act q.1, q.2) := by fun_prop
      rw [Kernel.map_apply _ hm', lintegral_map hm hm', ← lintegral_indicator (hact ha)]
      refine (Kernel.lintegral_compProd _ _ _ (hm.comp hm')).trans (lintegral_congr fun s ↦ ?_)
      by_cases hs : act s = a <;> simp [hs]
    have h2 : ∫⁻ p, ({a} : Set α).indicator (fun _ ↦ g p.2) p.1 ∂η (h, y) =
        ∫⁻ b in {a}, ∫⁻ s, g s ∂η.condKernel ((h, y), b) ∂η.fst (h, y) := by
      conv_lhs => rw [← η.disintegrate η.condKernel]
      rw [Kernel.lintegral_compProd _ _ _ hm, ← lintegral_indicator ha]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b = a <;> simp [hb]
    rw [← h1, h2, lintegral_singleton, mul_comm]
  rw [← hη f hf]
  congr 1
  simpa using (hη (fun _ ↦ 1) measurable_const).symm

/-- **A learner with a hidden state is an algorithm**: for finitely many arms, there is one LML
algorithm whose total cost over `T` rounds is, in every bandit `ν` and for every cost `c` of the
arms, at most the mean of `J T` for the first hidden state, when `J` satisfies the dynamic
programming inequality of the learner that pulls `act s` and draws its next state from `U`. -/
lemma exists_algorithm_hiddenState [Finite α] [StandardBorelSpace S] (μ₀ : Measure S)
    [IsProbabilityMeasure μ₀] {act : S → α} (hact : Measurable act) (U : Kernel (S × 𝓨) S)
    [IsMarkovKernel U] :
    ∃ alg : Algorithm Unit α 𝓨, ∀ (ν : Kernel α 𝓨) [IsMarkovKernel ν] (c : α → ℝ≥0∞)
      (J : ℕ → S → ℝ≥0∞), (∀ t, Measurable (J t)) →
      (∀ t s, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) ≤ J (t + 1) s) →
      ∀ T, ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        ∫⁻ s, J T s ∂μ₀ := by
  have := Fintype.ofFinite α
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ₀
  -- the filter
  choose next hnextM hnext using fun n (κ : {κ : Kernel (Hist Unit α 𝓨 n) S // IsMarkovKernel κ}) ↦
    have := κ.property
    exists_filter_step κ.val hact U
  let F : ∀ n, {κ : Kernel (Hist Unit α 𝓨 n) S // IsMarkovKernel κ} := fun n ↦
    Nat.rec ⟨Kernel.const _ μ₀, inferInstance⟩ (fun n κ ↦ ⟨(next n κ).comap (fun h ↦
      ((fun i ↦ h i.castSucc, (h (Fin.last n)).feedback), (h (Fin.last n)).action)) (by fun_prop),
        have := hnextM n κ; inferInstance⟩) n
  have hF : ∀ n, IsMarkovKernel (F n).val := fun n ↦ (F n).property
  have hmk : ∀ n, IsMarkovKernel ((F n).val.map act) := fun n ↦ Kernel.IsMarkovKernel.map _ hact
  let alg : Algorithm Unit α 𝓨 :=
    { policy := fun n ↦ ((F n).val.map act).comap Prod.fst measurable_fst }
  refine ⟨alg, fun ν _ c J hJ hrec T ↦ ?_⟩
  set Pr := trajMeasure alg (Environment.bandit ν)
  have hcm : Measurable c := measurable_of_finite c
  -- one round
  have hround : ∀ n t,
      ∫⁻ ω, c (IT.action n ω) + ∫⁻ s, J t s ∂(F (n + 1)).val (IT.hist (n + 1) ω) ∂Pr ≤
      ∫⁻ ω, ∫⁻ s, J (t + 1) s ∂(F n).val (IT.hist n ω) ∂Pr := fun n t ↦ by
    have hG : Measurable fun q ↦ ∫⁻ s, J t s ∂next n (F n) q := (hJ t).lintegral_kernel
    refine (lintegral_round alg ν n (Φ := fun q ↦ c q.1.2 +
      ∫⁻ s, J t s ∂next n (F n) ((q.1.1, q.2), q.1.2)) ((hcm.comp measurable_fst.snd).add
        (hG.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
          measurable_fst.snd)))).trans_le (lintegral_mono fun ω ↦ ?_)
    set h := IT.hist n ω
    have hs : ∀ a, MeasurableSet (act ⁻¹' {a}) := fun a ↦ hact (measurableSet_singleton a)
    have hUm : Measurable fun q : S × 𝓨 ↦ ∫⁻ s', J t s' ∂U q := (hJ t).lintegral_kernel
    change ∫⁻ a, ∫⁻ y, c a + ∫⁻ s, J t s ∂next n (F n) ((h, y), a) ∂ν a ∂((F n).val.map act h) ≤ _
    rw [Kernel.map_apply _ hact, lintegral_fintype]
    calc _ = ∑ a, ∫⁻ s in act ⁻¹' {a}, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s)
          ∂(F n).val h := by
          refine sum_congr rfl fun a _ ↦ ?_
          rw [setLIntegral_congr_fun (hs a) (g := fun s ↦ c a + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν a)
              fun s hs ↦ by rw [show act s = a from hs], lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_const,
            setLIntegral_const, Measure.map_apply hact (measurableSet_singleton a), add_mul,
            lintegral_lintegral_swap (f := fun s y ↦ ∫⁻ s', J t s' ∂U (s, y)) hUm.aemeasurable,
            mul_comm (∫⁻ _, _ ∂_)]
          refine congrArg _ ((lintegral_const_mul _ (hG.comp (by fun_prop : Measurable fun y ↦
            ((h, y), a)))).symm.trans (lintegral_congr fun y ↦ hnext n (F n) h y a (J t) (hJ t)))
      _ = ∫⁻ s, c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) ∂(F n).val h := by
          rw [← lintegral_biUnion_finset (fun a _ b _ hab ↦ Disjoint.preimage act (by simpa using
            hab)) fun a _ ↦ hs a, show ⋃ a ∈ (univ : Finset α), act ⁻¹' {a} = Set.univ by ext; simp,
              setLIntegral_univ]
      _ ≤ _ := lintegral_mono fun s ↦ hrec t s
  -- the first `n` rounds
  have hall : ∀ n t, ∫⁻ ω, ∑ i ∈ range n, c (IT.action i ω) +
      ∫⁻ s, J t s ∂(F n).val (IT.hist n ω) ∂Pr ≤ ∫⁻ s, J (n + t) s ∂μ₀ := fun n ↦ by
    induction n with
    | zero =>
      intro t
      change ∫⁻ _, 0 + ∫⁻ s, J t s ∂μ₀ ∂Pr ≤ _
      simp
    | succ n ih =>
      intro t
      have hm : Measurable fun ω : ℕ → Round Unit α 𝓨 ↦ ∑ i ∈ range n, c (IT.action i ω) := by
        fun_prop
      simp only [sum_range_succ, add_assoc]
      rw [lintegral_add_left hm]
      refine (add_le_add le_rfl (hround n t)).trans ?_
      rw [← lintegral_add_left hm, show n + (1 + t) = n + (t + 1) by ring]
      exact ih (t + 1)
  exact (lintegral_mono fun ω ↦ le_self_add).trans ((hall T 0).trans_eq (by simp))

/-- **A learner that plays in blocks is an algorithm**: in the state `m`, it pulls the arms
`arm (m, j)` for `j < L m`, and then draws its next state from `N (m, x)`, which depends on the
feedbacks `x j` for `j < L m`. The cost of its next `t` rounds, from the beginning of a block in the
state `m`, is `V t m`. -/
lemma exists_algorithm_blocks [Finite α] [StandardBorelSpace M] [StandardBorelSpace 𝓨]
    [Nonempty 𝓨] (μ₀ : Measure M) [IsProbabilityMeasure μ₀] {arm : M × ℕ → α}
    (harm : Measurable arm) {L : M → ℕ} (hL : Measurable L) (hL1 : ∀ m, 1 ≤ L m)
    (N : Kernel (M × (ℕ → 𝓨)) M) [IsMarkovKernel N]
    (hN : ∀ m x x', (∀ j < L m, x j = x' j) → N (m, x) = N (m, x')) :
    ∃ alg : Algorithm Unit α 𝓨, ∀ (ν : Kernel α 𝓨) [IsMarkovKernel ν] (c : α → ℝ≥0∞),
      ∃ V : ℕ → M → ℝ≥0∞, (∀ t, Measurable (V t)) ∧ Monotone V ∧ (∀ m, V 0 m = 0) ∧
        (∀ C : ℝ≥0∞, (∀ a, c a ≤ C) → ∀ t m, V t m ≤ t * C) ∧
        (∀ t m, V t m = ∑ j ∈ range (min t (L m)), c (arm (m, j)) +
          ∫⁻ x, ∫⁻ m', V (t - L m) m' ∂N (m, x) ∂Measure.infinitePi fun j ↦ ν (arm (m, j))) ∧
        ∀ T, ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤
          ∫⁻ m, V T m ∂μ₀ := by
  classical
  let act : M × ℕ × (ℕ → 𝓨) → α := fun s ↦ arm (s.1, s.2.1)
  have hact : Measurable act := harm.comp (by fun_prop)
  let st : M → M × ℕ × (ℕ → 𝓨) := fun m ↦ (m, 0, fun _ ↦ Classical.arbitrary 𝓨)
  have hst : Measurable st := by fun_prop
  -- the transitions
  let up : (M × ℕ × (ℕ → 𝓨)) × 𝓨 → ℕ → 𝓨 := fun q ↦ Function.update q.1.2.2 q.1.2.1 q.2
  have hup : Measurable up := measurable_pi_iff.2 fun i ↦ by
    simp only [up, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hS : MeasurableSet {q : (M × ℕ × (ℕ → 𝓨)) × 𝓨 | q.1.2.1 + 1 < L q.1.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  let U : Kernel ((M × ℕ × (ℕ → 𝓨)) × 𝓨) (M × ℕ × (ℕ → 𝓨)) := Kernel.piecewise hS
    (Kernel.deterministic (fun q ↦ (q.1.1, q.1.2.1 + 1, up q)) (by fun_prop))
    ((N.comap (fun q ↦ (q.1.1, up q)) (by fun_prop)).map st)
  have hUM : IsMarkovKernel U := by
    have := Kernel.IsMarkovKernel.map (N.comap (fun q : (M × ℕ × (ℕ → 𝓨)) × 𝓨 ↦ (q.1.1, up q))
      (by fun_prop)) hst
    infer_instance
  have hU : ∀ m j x y (f : M × ℕ × (ℕ → 𝓨) → ℝ≥0∞), Measurable f → ∫⁻ s, f s ∂U ((m, j, x), y) =
      if j + 1 < L m then f (m, j + 1, Function.update x j y) else
        ∫⁻ m', f (st m') ∂N (m, Function.update x j y) := fun m j x y f hf ↦ by
    refine (Kernel.lintegral_piecewise (hs := hS) _ f).trans (if_congr Iff.rfl ?_ ?_)
    · rw [Kernel.deterministic_apply, lintegral_dirac' _ hf]
    · rw [Kernel.map_apply _ hst, Kernel.comap_apply, lintegral_map hf hst]
  obtain ⟨alg, halg⟩ := exists_algorithm_hiddenState (μ₀.map st) hact U
  refine ⟨alg, fun ν _ c ↦ ?_⟩
  -- the cost of the next `t` rounds
  let J : ℕ → M × ℕ × (ℕ → 𝓨) → ℝ≥0∞ := fun t ↦ Nat.rec (fun _ ↦ 0)
    (fun _ J s ↦ c (act s) + ∫⁻ y, ∫⁻ s', J s' ∂U (s, y) ∂ν (act s)) t
  have hJs : ∀ t s, J (t + 1) s = c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) :=
    fun _ _ ↦ rfl
  have hJ : ∀ t : ℕ, Measurable (J t) := fun t ↦ by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      exact ((measurable_of_finite c).comp hact).add
        (ih.lintegral_kernel.lintegral_kernel_prod_right' (κ := ν.comap act hact))
  have hmono : Monotone J := monotone_nat_of_le_succ fun t ↦ by
    induction t with
    | zero => exact fun s ↦ zero_le
    | succ t ih =>
      exact fun s ↦ add_le_add_right (lintegral_mono fun y ↦ lintegral_mono fun s' ↦ ih s') _
  have hJC : ∀ C : ℝ≥0∞, (∀ a, c a ≤ C) → ∀ t s, J t s ≤ t * C := fun C hC t ↦ by
    induction t with
    | zero => exact fun s ↦ zero_le
    | succ t ih => exact fun s ↦ (add_le_add (hC _) ((lintegral_mono fun y ↦ lintegral_mono fun s' ↦
        ih s').trans (by simp : _ ≤ t * C))).trans_eq (by push_cast; ring)
  refine ⟨fun t m ↦ J t (st m), fun t ↦ (hJ t).comp hst, fun _ _ h m ↦ hmono h _, fun _ ↦ rfl,
    fun C hC t m ↦ hJC C hC t _, fun t m ↦ ?_, fun T ↦
      (halg ν c J hJ (fun t s ↦ (hJs t s).ge) T).trans_eq (lintegral_map (hJ T) hst)⟩
  set lam := Measure.infinitePi fun j ↦ ν (arm (m, j)) with hlam
  -- the block from its round `j` on, given its first `j` feedbacks `x`
  have key : ∀ t j x, j < L m → J t (m, j, x) = ∑ i ∈ range (min t (L m - j)), c (arm (m, j + i)) +
      ∫⁻ z, ∫⁻ m', J (t - (L m - j)) (st m') ∂N (m, fun i ↦ if i < j then x i else z i) ∂lam :=
    fun t ↦ by
      induction t with
      | zero => intro j x _; simp [J]
      | succ t ih =>
        intro j x hj
        have hf : Measurable fun z : ℕ → 𝓨 ↦ ∫⁻ m', J (t + 1 - (L m - j)) (st m')
            ∂N (m, fun i ↦ if i < j then x i else z i) := ((hJ _).comp hst).lintegral_kernel.comp
          (measurable_const.prodMk (measurable_pi_iff.2 fun i ↦ by split_ifs <;> fun_prop))
        have h := Measure.lintegral_infinitePi_update (fun j ↦ ν (arm (m, j))) j (ν (arm (m, j))) hf
        have hx : ∀ y (z : ℕ → 𝓨), (fun i ↦ if i < j then x i else Function.update z j y i) =
            fun i ↦ if i < j + 1 then Function.update x j y i else z i := fun y z ↦ by
          ext i
          simp only [Function.update_apply]
          split_ifs <;> first | rfl | omega
        simp only [Function.update_eq_self, ← hlam, hx] at h
        rw [hJs, h]
        simp only [hU _ _ _ _ _ (hJ t), act]
        by_cases hj' : j + 1 < L m
        · simp only [hj', ite_true, ih _ _ hj']
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            ← add_assoc, show min (t + 1) (L m - j) = min t (L m - (j + 1)) + 1 by omega,
            show t + 1 - (L m - j) = t - (L m - (j + 1)) by omega, sum_range_succ', add_zero,
            add_comm (c _)]
          simp only [add_assoc, add_comm 1]
        · simp only [hj', ite_false, show L m - j = 1 by omega]
          simp only [hN m _ _ fun i hi ↦ ite_eq_left (show i < j + 1 by omega)]
          simp
  simpa using key t 0 _ (hL1 m)

end Learning
