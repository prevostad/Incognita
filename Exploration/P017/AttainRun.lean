/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.AttainLearner
public import Incognita.P017.OneRun

/-! # P017, `thm:attain`: the cost of the runs with tests, along one run without tests

The learner of `Exploration.P017.AttainLearner` starts the same run again when a test fails. Its
cost is compared with the cost along **one** run without tests, the run of Lemma `lem:run`
[INC-P017, proof of Theorem `thm:attain`].

* `lintegral_reduced_succ`: one more block of a run without tests.
* `lintegral_start_le`: the cost `v` of the learner is at most the cost of the blocks and of the
  test samples of one run, weighted by the probability `w` that the past tests are passed, plus
  `v` times the probability that a test fails.

Draft (not reviewed, namespace `Incognita.Exploration.P017`), without `sorry`: a part of the proof
of [INC-P017, Theorem `thm:attain`]. It waits for the proof pull requests of `attain_upper`, which
move it to `Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning

open scoped ENNReal

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

/-- **One more block of a run without tests**: its data are fresh, and the next arm is drawn from
the conditional law of the requests. -/
lemma lintegral_reduced_succ {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Q : Measure (OmegaHalfLine α)}
    [IsProbabilityMeasure Q] {σbar δ : ℝ} {b : ℕ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {red : ∀ n, Hist Unit α ((ℕ → ℝ) × ℝ) n → Fin n → α × ℝ}
    (hred : red = fun _ H i ↦ ((H i).action, runVirtual σbar δ b H i / √(σbar ^ 2 + δ))) (n : ℕ)
    {F : (Fin (n + 1) → α × ℝ) × α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (red (n + 1) (IT.hist (n + 1) ω), IT.action (n + 1) ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) =
    ∫⁻ ω, ∫⁻ x, ∫⁻ a', F (Fin.snoc (red n (IT.hist n ω)) (IT.action n ω, virtualReward σbar δ
        (blockSize δ b (pullCount' (𝓞 := Unit) n (fun j ↦ ((), red n (IT.hist n ω) j))
          (IT.action n ω))) x.1 x.2 / √(σbar ^ 2 + δ)), a')
        ∂requestKernel Q (blockLevel δ b) (n + 1) (Fin.snoc (red n (IT.hist n ω)) (IT.action n ω,
          virtualReward σbar δ (blockSize δ b (pullCount' (𝓞 := Unit) n
            (fun j ↦ ((), red n (IT.hist n ω) j)) (IT.action n ω))) x.1 x.2 / √(σbar ^ 2 + δ)))
        ∂blockLaw (ν (IT.action n ω))
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) := by
  have hredm : ∀ n, Measurable (red n) := fun n ↦ hred ▸ measurable_reduced σbar δ b n
  have hseq := IT.isAlgEnvSeq_trajMeasure (blockFollowTheGame Q σbar δ b)
    (Environment.bandit (blockKernel ν))
  have hJ : Measurable fun h ↦ ∫⁻ a', F (h, a') ∂requestKernel Q (blockLevel δ b) (n + 1) h :=
    hF.lintegral_kernel_prod_right'
  have h1 := (hseq.hasCondDistrib_action (n + 1)).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ F (red (n + 1) q.1.1, q.2)) (by fun_prop)
  have h2 := (hseq.hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ (fun h ↦ ∫⁻ a', F (h, a') ∂requestKernel Q (blockLevel δ b) (n + 1) h)
      (Fin.snoc (red n q.1.1.1) (q.1.2, virtualReward σbar δ (blockSize δ b (pullCount' (𝓞 := Unit)
        n (fun j ↦ ((), red n q.1.1.1 j)) q.1.2)) q.2.1 q.2.2 / √(σbar ^ 2 + δ)))) (by
    refine measurable_of_rank (F := fun i a (q : (Fin n → α × ℝ) × ((ℕ → ℝ) × ℝ)) ↦
      (fun h ↦ ∫⁻ a', F (h, a') ∂requestKernel Q (blockLevel δ b) (n + 1) h) (Fin.snoc q.1
        (a, virtualReward σbar δ (blockSize δ b i) q.2.1 q.2.2 / √(σbar ^ 2 + δ))))
      (fun i a ↦ ?_) ((hredm n).comp measurable_fst.fst.fst) measurable_fst.snd measurable_snd
    exact hJ.comp (measurable_snoc.comp (measurable_fst.prodMk (measurable_const.prodMk
      (((measurable_virtualReward σbar δ _).comp measurable_snd).div_const _)))))
  refine h1.trans (Eq.trans (lintegral_congr fun ω ↦ ?_) h2)
  have hr : red (n + 1) (IT.hist (n + 1) ω) = Fin.snoc (red n (IT.hist n ω)) (IT.action n ω,
      virtualReward σbar δ (blockSize δ b (pullCount' (𝓞 := Unit) n
        (fun j ↦ ((), red n (IT.hist n ω) j)) (IT.action n ω))) (IT.feedback n ω).1
          (IT.feedback n ω).2 / √(σbar ^ 2 + δ)) := by
    subst hred
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  refine Eq.trans ?_ (congrArg (fun h ↦ ∫⁻ a', F (h, a')
    ∂requestKernel Q (blockLevel δ b) (n + 1) h) hr)
  subst hred
  rfl

/-- The numbers of blocks of the arms in a run of `n` blocks have the sum `n`. -/
lemma sum_pullCount'_eq {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (h : Fin n → α × ℝ) :
    ∑ k, pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) k = n := by
  simp only [pullCount']
  rw [← card_eq_sum_card_fiberwise fun _ _ ↦ mem_coe.2 (mem_univ _), card_univ, Fintype.card_fin]

/-- **Unrolling of the runs** [INC-P017, proof of Theorem `thm:attain`]. `X n` and `A n` are the
first `n` blocks and the arm of the next one, in a run without tests. The cost `v` of the learner of
`exists_algorithm_tested` over `T` rounds is at most the cost of this run, where the block `n` has
the weight `∏ q_i`, the probability that the tests before it are passed, plus `v` times the
probability that a test fails. The block `n` begins at the round `∑_k ∑_{l < c_k} Λ_l`, for the
numbers `c_k` of the past blocks of the arms. -/
lemma lintegral_start_le {α Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {π : ∀ n, Kernel (Fin n → α × ℝ) α} [∀ n, IsMarkovKernel (π n)] {Λ : ℕ → ℕ}
    (hΛ : ∀ i, 1 ≤ Λ i) {Z : ℕ → (ℕ → ℝ) × ℝ → ℝ}
    {ζ : Type*} [MeasurableSpace ζ] {ρ : Measure ζ} [IsProbabilityMeasure ρ]
    {G : ∀ n, Set ((Fin (n + 1) → α × ℝ) × ζ)} (hG : ∀ n, MeasurableSet (G n))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {c : α → ℝ≥0∞} {E : ℕ → ℝ≥0∞}
    {X : ∀ n, Ω → Fin n → α × ℝ} (hX : ∀ n, Measurable (X n)) {A : ℕ → Ω → α}
    (hA : ∀ n, Measurable (A n)) (hXX : ∀ n ω, (fun j ↦ X (n + 1) ω (Fin.castSucc j)) = X n ω)
    (h0 : ∀ f : α → ℝ≥0∞, ∫⁻ ω, f (A 0 ω) ∂P = ∫⁻ a, f a ∂π 0 default)
    {r : ∀ n, (Fin n → α × ℝ) → α → ℕ}
    (hr : r = fun n h ↦ pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)))
    (hstep : ∀ n (F : (Fin (n + 1) → α × ℝ) × α → ℝ≥0∞), Measurable F →
      ∫⁻ ω, F (X (n + 1) ω, A (n + 1) ω) ∂P = ∫⁻ ω, ∫⁻ x, ∫⁻ a',
        F (Fin.snoc (X n ω) (A n ω, Z (r n (X n ω) (A n ω)) x), a')
          ∂π (n + 1) (Fin.snoc (X n ω) (A n ω, Z (r n (X n ω) (A n ω)) x))
          ∂blockLaw (ν (A n ω)) ∂P)
    {V : ℕ → ∀ n, (Fin n → α × ℝ) → α → ℝ≥0∞}
    (hVm : ∀ t n, Measurable fun q : (Fin n → α × ℝ) × α ↦ V t n q.1 q.2) (hVmono : Monotone V)
    (hV0 : ∀ n h a, V 0 n h a = 0)
    (hV : ∀ t n h a, V (t + 1) n h a ≤ (min (t + 1) (Λ (r n h a)) : ℕ) * c a + E n +
      ∫⁻ x, ∫⁻ z, (open scoped Classical in if (Fin.snoc h (a, Z (r n h a) x), z) ∈ G n then
          ∫⁻ a', V (t + 1 - Λ (r n h a)) (n + 1) (Fin.snoc h (a, Z (r n h a) x)) a'
            ∂π (n + 1) (Fin.snoc h (a, Z (r n h a) x))
        else ∫⁻ a', V (t + 1) 0 default a' ∂π 0 default) ∂ρ ∂blockLaw (ν a))
    {q : ℕ → Ω → ℝ≥0∞} (hq : q = fun n ω ↦ ρ {z | (X (n + 1) ω, z) ∈ G n})
    {S : ℕ → Ω → ℕ} (hS : S = fun n ω ↦ ∑ k, ∑ l ∈ range (r n (X n ω) k), Λ l) (T : ℕ) :
    ∫⁻ a, V T 0 default a ∂π 0 default ≤
      ∫⁻ ω, ∑ n ∈ range T, (∏ i ∈ range n, q i ω) * ((min (T - S n ω) (Λ (r n (X n ω) (A n ω))) : ℕ)
        * c (A n ω) + if S n ω < T then E n else 0) ∂P +
      (∫⁻ ω, ∑ n ∈ range T, (∏ i ∈ range n, q i ω) * (1 - q n ω) ∂P) *
        ∫⁻ a, V T 0 default a ∂π 0 default := by
  set v := ∫⁻ a, V T 0 default a ∂π 0 default with hv
  -- the functions of the past
  let s : ∀ n, (Fin n → α × ℝ) → ℕ := fun n h ↦ ∑ k, ∑ l ∈ range (r n h k), Λ l
  let p : ∀ n, (Fin (n + 1) → α × ℝ) → ℝ≥0∞ := fun n h ↦ ρ {z | (h, z) ∈ G n}
  let W : ∀ n, (Fin n → α × ℝ) → ℝ≥0∞ :=
    fun n ↦ Nat.rec (fun _ ↦ 1) (fun n W h ↦ W (fun j ↦ h j.castSucc) * p n h) n
  have hp : ∀ n, Measurable (p n) := fun n ↦ measurable_measure_prodMk_left (hG n)
  have hcast : ∀ n, Measurable fun (h : Fin (n + 1) → α × ℝ) (j : Fin n) ↦ h j.castSucc :=
    fun n ↦ by fun_prop
  have hW : ∀ n, Measurable (W n) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (ih.comp (hcast n)).mul (hp n)
  have hWX : ∀ n ω, W n (X n ω) = ∏ i ∈ range n, q i ω := fun n ω ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prod_range_succ, ← ih, hq]
      exact congrArg (fun h ↦ W n h * p n (X (n + 1) ω)) (hXX n ω)
  have hs : ∀ n, Measurable (s n) := fun n ↦ by
    subst hr
    exact (measurable_of_countable fun d : α → ℕ ↦ ∑ k, ∑ l ∈ range (d k), Λ l).comp
      (Measurable.of_eval fun k ↦ (measurable_pullCount' (𝓞 := Unit) (R := ℝ) n k).comp
        (f := fun h : Fin n → α × ℝ ↦ (fun j ↦ ((), h j) : Hist Unit α ℝ n)) (by fun_prop))
  have hs' : ∀ n h a y, s (n + 1) (Fin.snoc h (a, y)) = s n h + Λ (r n h a) := fun n h a y ↦ by
    have h1 : ∀ k, r (n + 1) (Fin.snoc h (a, y)) k = r n h k + if a = k then 1 else 0 :=
      fun k ↦ by
        simp only [hr, pullCount'_eq_sum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        rfl
    have h2 : ∀ k, ∑ l ∈ range (r (n + 1) (Fin.snoc h (a, y)) k), Λ l =
        ∑ l ∈ range (r n h k), Λ l + if a = k then Λ (r n h k) else 0 := fun k ↦ by
      rw [h1]
      split_ifs
      · exact sum_range_succ _ _
      · rfl
    simp only [s, h2, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hVs : ∀ n, Measurable fun y : (Fin n → α × ℝ) × α ↦ V (T - s n y.1) n y.1 y.2 := fun n ↦
    (measurable_from_prod_countable_right (f := fun y : ℕ × ((Fin n → α × ℝ) × α) ↦
      V (T - y.1) n y.2.1 y.2.2) fun i ↦ hVm (T - i) n).comp
        (((hs n).comp measurable_fst).prodMk measurable_id)
  have hite : ∀ {B : Set ζ}, MeasurableSet B → ∀ x y : ℝ≥0∞, ∫⁻ z, (open scoped Classical in
      if z ∈ B then x else y) ∂ρ = (1 - ρ B) * y + ρ B * x := fun {B} hB x y ↦ by
    rw [← lintegral_add_compl _ hB, add_comm, setLIntegral_congr_fun hB.compl
      (fun z hz ↦ ite_eq_right hz), setLIntegral_congr_fun hB (fun z hz ↦ ite_eq_left hz),
      setLIntegral_const, setLIntegral_const, prob_compl_eq_one_sub hB, mul_comm, mul_comm x]
  -- one block
  have hone : ∀ n, ∫⁻ ω, W n (X n ω) * V (T - s n (X n ω)) n (X n ω) (A n ω) ∂P ≤
      ∫⁻ ω, (∏ i ∈ range n, q i ω) * ((min (T - S n ω) (Λ (r n (X n ω) (A n ω))) : ℕ)
        * c (A n ω) + if S n ω < T then E n else 0) ∂P +
      (∫⁻ ω, (∏ i ∈ range n, q i ω) * (1 - q n ω) ∂P) * v +
      ∫⁻ ω, W (n + 1) (X (n + 1) ω) *
        V (T - s (n + 1) (X (n + 1) ω)) (n + 1) (X (n + 1) ω) (A (n + 1) ω) ∂P := fun n ↦ by
    let F : (Fin (n + 1) → α × ℝ) × α → ℝ≥0∞ := fun y ↦ W n (fun j ↦ y.1 j.castSucc) *
      ((1 - p n y.1) * v + p n y.1 * V (T - s (n + 1) y.1) (n + 1) y.1 y.2)
    have hF : Measurable F := ((hW n).comp ((hcast n).comp measurable_fst)).mul
      ((((measurable_const.sub (hp n)).comp measurable_fst).mul_const v).add
        (((hp n).comp measurable_fst).mul (hVs (n + 1))))
    have hqn : ∀ ω, q n ω = p n (X (n + 1) ω) := fun ω ↦ by rw [hq]
    have hF' : ∫⁻ ω, F (X (n + 1) ω, A (n + 1) ω) ∂P =
        (∫⁻ ω, (∏ i ∈ range n, q i ω) * (1 - q n ω) ∂P) * v + ∫⁻ ω, W (n + 1) (X (n + 1) ω) *
          V (T - s (n + 1) (X (n + 1) ω)) (n + 1) (X (n + 1) ω) (A (n + 1) ω) ∂P := by
      have h1 : Measurable fun ω ↦ (∏ i ∈ range n, q i ω) * (1 - q n ω) := by
        simp only [← hWX, hqn]
        exact ((hW n).comp (hX n)).mul (measurable_const.sub ((hp n).comp (hX (n + 1))))
      rw [← lintegral_mul_const _ h1, ← lintegral_add_left (h1.mul_const v)]
      refine lintegral_congr fun ω ↦ ?_
      have h2 : W (n + 1) (X (n + 1) ω) = W n (X n ω) * p n (X (n + 1) ω) :=
        congrArg (fun h ↦ W n h * p n (X (n + 1) ω)) (hXX n ω)
      simp only [F, h2, hXX, ← hWX, hqn]
      ring
    rw [add_assoc, ← hF', hstep n F hF]
    refine (lintegral_mono fun ω ↦ ?_).trans (lintegral_add_left' ?_ _).le
    · -- the inequality of the block, on a path
      set h := X n ω
      set a := A n ω
      have hSs : S n ω = s n h := by rw [hS]
      have hF1 : ∀ x, ∫⁻ a', F (Fin.snoc h (a, Z (r n h a) x), a')
          ∂π (n + 1) (Fin.snoc h (a, Z (r n h a) x)) = W n h *
            ((1 - p n (Fin.snoc h (a, Z (r n h a) x))) * v + p n (Fin.snoc h (a, Z (r n h a) x)) *
              ∫⁻ a', V (T - s n h - Λ (r n h a)) (n + 1) (Fin.snoc h (a, Z (r n h a) x)) a'
                ∂π (n + 1) (Fin.snoc h (a, Z (r n h a) x))) := fun x ↦ by
        simp only [F, Fin.snoc_castSucc, hs', Nat.sub_add_eq]
        rw [lintegral_const_mul _ (measurable_of_finite _), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (measurable_of_finite _)]
      simp only [hF1, ← hWX, hSs]
      refine le_trans (mul_le_mul_right ?_ (W n h)) ((mul_add _ _ _).trans_le
        (add_le_add_right (lintegral_const_mul_le _ _) _))
      rcases ht : T - s n h with _ | t
      · rw [hV0]
        exact zero_le
      · refine (hV t n h a).trans (add_le_add (add_le_add_right
          (ite_eq_left (by omega)).ge _) (lintegral_mono fun x ↦ ?_))
        have hE : MeasurableSet {z | (Fin.snoc h (a, Z (r n h a) x), z) ∈ G n} :=
          measurable_prodMk_left (hG n)
        refine (hite hE _ _).trans_le (add_le_add (mul_le_mul_right
          (lintegral_mono fun a' ↦ hVmono (by omega) _ _ _) _) le_rfl)
    · have h1 : Measurable fun ω ↦ r n (X n ω) (A n ω) := by
        subst hr
        exact (measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) n).comp
          (f := fun ω ↦ ((fun j ↦ ((), X n ω j) : Hist Unit α ℝ n), A n ω)) (by fun_prop)
      have h2 : Measurable fun ω ↦ S n ω := by
        rw [hS]
        exact (hs n).comp (hX n)
      simp only [← hWX]
      exact (((hW n).comp (hX n)).mul ((measurable_of_countable fun y : ℕ × ℕ × α ↦
        ((min (T - y.1) (Λ y.2.1) : ℕ) : ℝ≥0∞) * c y.2.2 + if y.1 < T then E n else 0).comp
          (h2.prodMk (h1.prodMk (hA n))))).aemeasurable
  -- all the blocks
  have hall : ∀ N, v ≤ ∫⁻ ω, ∑ n ∈ range N, (∏ i ∈ range n, q i ω) * ((min (T - S n ω)
      (Λ (r n (X n ω) (A n ω))) : ℕ) * c (A n ω) + if S n ω < T then E n else 0) ∂P +
      (∫⁻ ω, ∑ n ∈ range N, (∏ i ∈ range n, q i ω) * (1 - q n ω) ∂P) * v +
      ∫⁻ ω, W N (X N ω) * V (T - s N (X N ω)) N (X N ω) (A N ω) ∂P := fun N ↦ by
    induction N with
    | zero =>
      rw [hv, ← h0]
      simp only [range_zero, sum_empty, lintegral_zero, zero_mul, zero_add]
      refine lintegral_mono fun ω ↦ le_of_eq ?_
      have h1 : s 0 (X 0 ω) = 0 := by simp [s, hr, pullCount']
      rw [h1, Subsingleton.elim (X 0 ω) default]
      exact (one_mul _).symm
    | succ N ih =>
      simp only [sum_range_succ]
      refine (ih.trans ((add_le_add_right (hone N) _).trans_eq ?_)).trans (add_le_add_left
        (add_le_add (le_lintegral_add _ _) (mul_le_mul_left (le_lintegral_add _ _) v)) _)
      ring
  refine (hall T).trans_eq ?_
  have h1 : ∀ ω, T - s T (X T ω) = 0 := fun ω ↦ by
    refine Nat.sub_eq_zero_of_le ?_
    calc T = ∑ k, r T (X T ω) k := by rw [hr, sum_pullCount'_eq]
      _ ≤ _ := sum_le_sum fun k _ ↦ by
        simpa using card_nsmul_le_sum (range (r T (X T ω) k)) Λ 1 fun i _ ↦ hΛ i
  simp only [h1, hV0, mul_zero, lintegral_zero, add_zero]

end Incognita.Exploration.P017
