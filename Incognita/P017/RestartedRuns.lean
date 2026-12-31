/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.SequentialLearning.BlockLearner
public import Incognita.StochasticBandits.FollowTheGame

/-! # P017, `thm:attain`: runs with tests, as one learner

The learner of the proof of [INC-P017, Theorem `thm:attain`]. A run is a sequence of blocks: the arm
of the next block is drawn from a kernel `π n`, given the arms and the virtual rewards of the `n`
past blocks. After the block `n` come `D n` test rounds, with the arms `e 0, e 1, …`, and the run is
continued if its blocks and these samples pass the test `G n`; otherwise **the same run starts
again** from scratch. In [INC-P017, Definition `def:blockpolicy`], the test rounds follow a schedule
in rounds, and the first blocks of a new run are twice as long; the theorem asks for some policy. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Incognita.StochasticBandits.LimitGame

open scoped ENNReal

namespace Incognita.P017

/-- **Runs with tests, as one learner** [INC-P017, proof of Theorem `thm:attain`]. The block of rank
`i` of an arm has `Λ i` rounds, and its virtual reward is `Z i (x, g)`, for its rewards `x` and a
Gaussian noise `g`. Along a run without tests `𝔸`, the block `n` has the rank `R n`, and `X n` are
the arms and the virtual rewards of the first `n` blocks. The cost `v` of the learner over `T`
rounds is at most the cost along this run, where the block `n` and its test have the weight `∏ q_i`,
the probability that they are reached, plus `v` times the probability that a test fails. -/
lemma exists_algorithm_restart {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (v₀ : α × ℝ) {𝔸 : Algorithm Unit α ((ℕ → ℝ) × ℝ)}
    {π : ℕ → Kernel (ℕ → α × ℝ) α} [∀ n, IsMarkovKernel (π n)] {Λ D : ℕ → ℕ} (hΛ : ∀ i, 1 ≤ Λ i)
    (hD : ∀ n, 1 ≤ D n) (e : ℕ → α) {Z : ℕ → (ℕ → ℝ) × ℝ → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hZΛ : ∀ i x x' g, (∀ j < Λ i, x j = x' j) → Z i (x, g) = Z i (x', g))
    {G : ℕ → Set ((ℕ → α × ℝ) × (ℕ → ℝ))} (hG : ∀ n, MeasurableSet (G n))
    (hGD : ∀ n v z z', (∀ i < D n, z i = z' i) → ((v, z) ∈ G n ↔ (v, z') ∈ G n))
    {R : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℕ}
    (hR : R = fun n ω ↦ pullCount' n (IT.hist n ω) (IT.action n ω))
    {X : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℕ → α × ℝ}
    (hX : X = fun n ω i ↦ if i < n then (IT.action i ω, Z (R i ω) (IT.feedback i ω)) else v₀)
    (h𝔸 : ∀ n ω, 𝔸.policy n (IT.hist n ω, ()) = π n (X n ω)) :
    ∃ alg : Algorithm Unit α ℝ, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (c : α → ℝ≥0∞) (C : ℝ≥0∞),
      C ≠ ∞ → (∀ a, c a ≤ C) → ∀ (q : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞),
      (q = fun n ω ↦ Measure.infinitePi (fun i ↦ ν (e i)) {z | (X (n + 1) ω, z) ∈ G n}) →
      ∀ T : ℕ, ∃ v : ℝ≥0∞, v ≠ ∞ ∧
        ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤ v ∧
        v ≤ ∫⁻ ω, ∑ n ∈ range T, (∏ i ∈ range n, q i ω) *
          ((min (T - ∑ j ∈ range n, Λ (R j ω)) (Λ (R n ω)) : ℕ) * c (IT.action n ω) +
            (if ∑ j ∈ range n, Λ (R j ω) < T then D n * C else 0) + (1 - q n ω) * v)
          ∂(trajMeasure 𝔸 (Environment.bandit (blockKernel ν))) := by
  classical
  have := Fintype.ofFinite α
  -- the rank of the next block of the arm `a`, and the memory after it
  let r : ℕ → (ℕ → α × ℝ) → α → ℕ := fun n v a ↦ pullCount' (𝓞 := Unit) n (fun j ↦ ((), v j)) a
  have hr : ∀ n, Measurable fun q : (ℕ → α × ℝ) × α ↦ r n q.1 q.2 := fun n ↦
    (measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) n).comp
      (f := fun q : (ℕ → α × ℝ) × α ↦ ((fun j ↦ ((), q.1 j) : Hist Unit α ℝ n), q.2)) (by fun_prop)
  let u : ℕ → ((ℕ → α × ℝ) × α) × ((ℕ → ℝ) × ℝ) → ℕ → α × ℝ := fun n q ↦
    Function.update q.1.1 n (q.1.2, Z (r n q.1.1 q.1.2) q.2)
  have hu : ∀ n, Measurable (u n) := fun n ↦ measurable_update'.comp (f := fun q :
      ((ℕ → α × ℝ) × α) × ((ℕ → ℝ) × ℝ) ↦ (q.1.1, (q.1.2, Z (r n q.1.1 q.1.2) q.2)))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk ((measurable_from_prod_countable_right
      (f := fun p : ℕ × ((ℕ → ℝ) × ℝ) ↦ Z p.1 p.2) hZ).comp
        (((hr n).comp measurable_fst).prodMk measurable_snd))))
  -- the states of the learner: `(n, v, true, a)` before the block `n`, `(n, v, false, a)` after it
  let μ₀ : Measure (ℕ × (ℕ → α × ℝ) × Bool × α) :=
    (π 0 fun _ ↦ v₀).map fun a ↦ (0, fun _ ↦ v₀, true, a)
  let κ : ℕ × Bool → Kernel (((ℕ → α × ℝ) × α) × (ℕ → ℝ)) (ℕ × (ℕ → α × ℝ) × Bool × α) :=
    fun p ↦ if p.2 then (Kernel.id ×ₖ Kernel.const _ (gaussianReal 0 1)).map
      (fun q ↦ (p.1, u p.1 (q.1.1, (q.1.2, q.2)), false, q.1.1.2)) else
      Kernel.piecewise (s := {q | (q.1.1, q.2) ∈ G p.1}) ((hG p.1).preimage (by fun_prop))
        ((Kernel.id ×ₖ (π (p.1 + 1)).comap (fun q ↦ q.1.1) (by fun_prop)).map
          fun q ↦ (p.1 + 1, q.1.1.1, true, q.2)) (Kernel.const _ μ₀)
  have hφ : ∀ n, Measurable fun q : (((ℕ → α × ℝ) × α) × (ℕ → ℝ)) × ℝ ↦
      (n, u n (q.1.1, (q.1.2, q.2)), false, q.1.1.2) := by fun_prop
  have hκ : ∀ p, IsMarkovKernel (κ p) := fun ⟨n, b⟩ ↦ by
    cases b
    · have := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ (π (n + 1)).comap (fun q :
        ((ℕ → α × ℝ) × α) × (ℕ → ℝ) ↦ q.1.1) (by fun_prop)) (f := fun q ↦
          (n + 1, q.1.1.1, true, q.2)) (by fun_prop)
      simp only [κ, Bool.false_eq_true, ite_false]
      infer_instance
    · exact Kernel.IsMarkovKernel.map _ (hφ n)
  let N : Kernel ((ℕ × (ℕ → α × ℝ) × Bool × α) × (ℕ → ℝ)) (ℕ × (ℕ → α × ℝ) × Bool × α) :=
    ⟨fun q ↦ κ (q.1.1, q.1.2.2.1) ((q.1.2.1, q.1.2.2.2), q.2),
      (measurable_from_prod_countable_right (f := fun p : (ℕ × Bool) × _ ↦ κ p.1 p.2)
        fun p ↦ (κ p).measurable).comp (f := fun q : (ℕ × (ℕ → α × ℝ) × Bool × α) × (ℕ → ℝ) ↦
          ((q.1.1, q.1.2.2.1), ((q.1.2.1, q.1.2.2.2), q.2))) (by fun_prop)⟩
  have : IsMarkovKernel N := ⟨fun q ↦ inferInstanceAs (IsProbabilityMeasure (κ _ _))⟩
  have hN1 : ∀ n v a x (f : ℕ × (ℕ → α × ℝ) × Bool × α → ℝ≥0∞), Measurable f →
      ∫⁻ m, f m ∂N ((n, v, true, a), x) =
        ∫⁻ g, f (n, u n ((v, a), (x, g)), false, a) ∂gaussianReal 0 1 := fun n v a x f hf ↦ by
    change ∫⁻ m, f m ∂((Kernel.id ×ₖ Kernel.const _ (gaussianReal 0 1)).map _ ((v, a), x)) = _
    rw [Kernel.map_apply _ (hφ n), lintegral_map hf (hφ n)]
    exact Kernel.lintegral_id_prod (hf.comp (hφ n)) _ _
  have hN2 : ∀ n v a x (f : ℕ × (ℕ → α × ℝ) × Bool × α → ℝ≥0∞), Measurable f →
      ∫⁻ m, f m ∂N ((n, v, false, a), x) =
        if (v, x) ∈ G n then ∫⁻ a', f (n + 1, v, true, a') ∂π (n + 1) v else ∫⁻ m, f m ∂μ₀ :=
    fun n v a x f hf ↦ by
      refine (Kernel.lintegral_piecewise (hs := (hG n).preimage (by fun_prop : Measurable
        fun q : ((ℕ → α × ℝ) × α) × (ℕ → ℝ) ↦ (q.1.1, q.2))) (η := Kernel.const _ μ₀)
          ((v, a), x) f).trans (if_congr Iff.rfl ?_ rfl)
      rw [Kernel.map_apply _ (by fun_prop), lintegral_map hf (by fun_prop)]
      exact Kernel.lintegral_id_prod (hf.comp (by fun_prop)) _ _
  let L : ℕ × (ℕ → α × ℝ) × Bool × α → ℕ := fun m ↦
    if m.2.2.1 then Λ (r m.1 m.2.1 m.2.2.2) else D m.1
  have hL : Measurable L := measurable_from_prod_countable_right fun n ↦ Measurable.ite
    (measurable_snd.fst (measurableSet_singleton true)) ((measurable_of_countable Λ).comp
      ((hr n).comp (measurable_fst.prodMk measurable_snd.snd))) (measurable_const (a := D n))
  obtain ⟨alg, halg⟩ := exists_algorithm_blocks μ₀
    (arm := fun p ↦ if p.1.2.2.1 then p.1.2.2.2 else e p.2)
    (Measurable.ite (measurable_fst.snd.snd.fst (measurableSet_singleton true)) (by fun_prop)
      ((measurable_of_countable e).comp measurable_snd)) hL
    (fun ⟨n, v, b, a⟩ ↦ by cases b; exacts [hD n, hΛ _]) N (fun ⟨n, v, b, a⟩ x x' hx ↦ by
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      cases b
      · simp only [hN2 _ _ _ _ _ hf, hGD n v x x' hx]
      · simp only [hN1 _ _ _ _ _ hf, u, hZΛ _ x x' _ hx])
  refine ⟨alg, fun ν _ c C hC hc q hq T ↦ ?_⟩
  obtain ⟨V, hVm, hVmono, hV0, hVC, hV, hVT⟩ := halg ν c
  set ρ := Measure.infinitePi fun i ↦ ν (e i)
  set v := ∫⁻ m, V T m ∂μ₀
  -- the next block and its test
  have hblock : ∀ t n w a, V t (n, w, true, a) ≤ ∫⁻ y, (min t (Λ (r n w a)) : ℕ) * c a +
      V (t - Λ (r n w a)) (n, u n ((w, a), y), false, a) ∂blockLaw (ν a) := fun t n w a ↦ by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hV, blockLaw,
      lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
    simp only [hN1 _ _ _ _ _ (hVm _), L, ite_true, sum_const, card_range, nsmul_eq_mul, le_refl]
  have htest : ∀ t ≤ T, ∀ n w a, V t (n, w, false, a) ≤ D n * C + (1 - ρ {z | (w, z) ∈ G n}) * v +
      ρ {z | (w, z) ∈ G n} * ∫⁻ a', V t (n + 1, w, true, a') ∂π (n + 1) w := fun t ht n w a ↦ by
    have hB : MeasurableSet {z | (w, z) ∈ G n} := measurable_prodMk_left (hG n)
    rw [hV, add_assoc]
    simp only [hN2 _ _ _ _ _ (hVm _), L, Bool.false_eq_true, ite_false]
    refine add_le_add ((sum_le_sum fun j _ ↦ hc _).trans ?_) ?_
    · rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.2 (min_le_right _ _)) _
    · rw [← lintegral_add_compl _ hB, add_comm, ← prob_compl_eq_one_sub hB, mul_comm (ρ _),
        mul_comm (ρ _), ← setLIntegral_const, ← setLIntegral_const]
      refine add_le_add (setLIntegral_mono' hB.compl fun z hz ↦ ?_)
        (setLIntegral_mono' hB fun z hz ↦ ?_)
      · rw [ite_eq_right (show (w, z) ∉ G n from hz)]
        exact lintegral_mono fun m ↦ hVmono (by omega) m
      · rw [ite_eq_left (show (w, z) ∈ G n from hz)]
        exact lintegral_mono fun a' ↦ hVmono (Nat.sub_le _ _) _
  -- the blocks, the number of rounds and the weight of the first `n` blocks of the run
  let f : ∀ n, ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α × ((ℕ → ℝ) × ℝ) → (ℕ → α × ℝ) × ℕ × ℝ≥0∞ :=
    fun n p ↦ (u n ((p.1.1, p.2.1), p.2.2), p.1.2.1 + Λ (r n p.1.1 p.2.1),
      p.1.2.2 * ρ {z | (u n ((p.1.1, p.2.1), p.2.2), z) ∈ G n})
  have hrm : ∀ n, Measurable fun p : ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α × ((ℕ → ℝ) × ℝ) ↦
      Λ (r n p.1.1 p.2.1) := fun n ↦ (measurable_of_countable Λ).comp ((hr n).comp
    (measurable_fst.fst.prodMk measurable_snd.fst))
  have hpm : ∀ n, Measurable fun p : ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α × ((ℕ → ℝ) × ℝ) ↦
      ρ {z | (u n ((p.1.1, p.2.1), p.2.2), z) ∈ G n} := fun n ↦
    (measurable_measure_prodMk_left (hG n)).comp ((hu n).comp (by fun_prop))
  have hf : ∀ n, Measurable (f n) := fun n ↦ ((hu n).comp (by fun_prop)).prodMk
    ((measurable_fst.snd.fst.add (hrm n)).prodMk (measurable_fst.snd.snd.mul (hpm n)))
  let st : ∀ n, Hist Unit α ((ℕ → ℝ) × ℝ) n → (ℕ → α × ℝ) × ℕ × ℝ≥0∞ := fun n ↦
    Nat.rec (fun _ ↦ (fun _ ↦ v₀, 0, 1)) (fun n s h ↦ f n (s fun i ↦ h i.castSucc,
      (h (Fin.last n)).action, (h (Fin.last n)).feedback)) n
  have hst : ∀ n, Measurable (st n) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (hf n).comp ((ih.comp (by fun_prop)).prodMk (by fun_prop))
  have hrX : ∀ n ω a, r n (X n ω) a = pullCount' n (IT.hist n ω) a := fun n ω a ↦ by
    simp only [r, pullCount'_eq_sum, hX, Fin.is_lt, ite_true]
    rfl
  have huX : ∀ n ω, u n ((X n ω, IT.action n ω), IT.feedback n ω) = X (n + 1) ω := fun n ω ↦ by
    funext i
    simp only [u, hrX]
    simp only [hX, hR, Function.update_apply]
    split_ifs with h
    exacts [h ▸ rfl, by omega, rfl, by omega, by omega, rfl]
  have hstX : ∀ n ω, st n (IT.hist n ω) =
      (X n ω, ∑ j ∈ range n, Λ (R j ω), ∏ i ∈ range n, q i ω) := fun n ω ↦ by
    induction n with
    | zero => simp [st, hX]
    | succ n ih =>
      change f n (st n (IT.hist n ω), IT.action n ω, IT.feedback n ω) = _
      simp only [ih, f, huX, hrX, sum_range_succ, prod_range_succ, hq, hR]
  set P := trajMeasure 𝔸 (Environment.bandit (blockKernel ν))
  let Ψ : ℕ → (ℕ → α × ℝ) × ℕ × ℝ≥0∞ → ℝ≥0∞ := fun n p ↦
    p.2.2 * ∫⁻ a, V (T - p.2.1) (n, p.1, true, a) ∂π n p.1
  let Θ : ℕ → ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α × ((ℕ → ℝ) × ℝ) → ℝ≥0∞ := fun n p ↦
    p.1.2.2 * ((min (T - p.1.2.1) (Λ (r n p.1.1 p.2.1)) : ℕ) * c p.2.1 +
      (if p.1.2.1 < T then D n * C else 0) +
        (1 - ρ {z | (u n ((p.1.1, p.2.1), p.2.2), z) ∈ G n}) * v)
  have hΨ : ∀ n, Measurable (Ψ n) := fun n ↦ by
    have h1 : Measurable fun q : ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α ↦
        V (T - q.1.2.1) (n, q.1.1, true, q.2) := (measurable_from_prod_countable_right
      (f := fun y : ℕ × (ℕ × (ℕ → α × ℝ) × Bool × α) ↦ V (T - y.1) y.2) fun i ↦ hVm (T - i)).comp
        (f := fun q : ((ℕ → α × ℝ) × ℕ × ℝ≥0∞) × α ↦ (q.1.2.1, (n, q.1.1, true, q.2)))
          (by fun_prop)
    exact measurable_snd.snd.mul
      (h1.lintegral_kernel_prod_right' (κ := (π n).comap Prod.fst measurable_fst))
  have hΘ : ∀ n, Measurable (Θ n) := fun n ↦ measurable_fst.snd.snd.mul
    ((((measurable_of_countable fun y : ℕ × ℕ × α ↦ ((min (T - y.1) y.2.1 : ℕ) : ℝ≥0∞) * c y.2.2 +
      if y.1 < T then D n * C else 0).comp (measurable_fst.snd.fst.prodMk
        ((hrm n).prodMk measurable_snd.fst)))).add ((measurable_const.sub (hpm n)).mul_const v))
  let g : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞ := fun n ω ↦
    Θ n (st n (IT.hist n ω), IT.action n ω, IT.feedback n ω)
  have hg : ∀ n, Measurable (g n) := by fun_prop
  -- one block
  have hone : ∀ n, ∫⁻ ω, Ψ n (st n (IT.hist n ω)) ∂P ≤
      ∫⁻ ω, g n ω + Ψ (n + 1) (st (n + 1) (IT.hist (n + 1) ω)) ∂P := fun n ↦ by
    refine le_trans (lintegral_mono fun ω ↦ ?_) (lintegral_round 𝔸 (blockKernel ν) n
      (Φ := fun p ↦ Θ n (st n p.1.1, p.1.2, p.2) + Ψ (n + 1) (f n (st n p.1.1, p.1.2, p.2)))
        (by fun_prop)).ge
    rw [h𝔸]
    simp only [hstX]
    generalize X n ω = w, ∑ j ∈ range n, Λ (R j ω) = s, ∏ i ∈ range n, q i ω = W
    refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun a ↦ ?_)
    rcases ht : T - s with _ | t
    · exact ((congrArg _ (hV0 _)).trans (mul_zero _)).trans_le zero_le
    refine (mul_le_mul_right ((hblock _ n w a).trans (lintegral_mono fun y ↦ add_le_add_right
      (htest _ (by omega) n (u n ((w, a), y)) a) _)) W).trans
        ((lintegral_const_mul_le _ _).trans (lintegral_mono fun y ↦ le_of_eq ?_))
    simp only [Θ, Ψ, f, ht, Nat.sub_add_eq, ite_eq_left (show s < T by omega)]
    ring
  -- all the blocks
  have hall : ∀ n, v ≤ ∫⁻ ω, ∑ i ∈ range n, g i ω + Ψ n (st n (IT.hist n ω)) ∂P := fun n ↦ by
    induction n with
    | zero =>
      simp only [range_zero, sum_empty, zero_add]
      change ∫⁻ m, V T m ∂μ₀ ≤ ∫⁻ _, 1 * ∫⁻ a, V T (0, fun _ ↦ v₀, true, a) ∂π 0 (fun _ ↦ v₀) ∂P
      rw [lintegral_map (hVm T) (by fun_prop), lintegral_const, measure_univ, mul_one, one_mul]
    | succ n ih =>
      have hs : Measurable fun ω ↦ ∑ i ∈ range n, g i ω := Finset.measurable_sum _ fun i _ ↦ hg i
      refine ih.trans ?_
      simp only [sum_range_succ, add_assoc]
      rw [lintegral_add_left hs, lintegral_add_left hs]
      exact add_le_add_right (hone n) _
  refine ⟨v, ((lintegral_mono fun m ↦ hVC C hc T m).trans_lt ?_).ne, hVT T,
    (hall T).trans (lintegral_mono fun ω ↦ ?_)⟩
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top T) hC.lt_top
  · have h1 : T - ∑ j ∈ range T, Λ (R j ω) = 0 := Nat.sub_eq_zero_of_le (by
      simpa using card_nsmul_le_sum (range T) (fun j ↦ Λ (R j ω)) 1 fun i _ ↦ hΛ _)
    simp only [Ψ, hstX, h1, hV0, lintegral_zero, mul_zero, add_zero, g, Θ, hrX, huX, hq]
    rw [hR]

end Incognita.P017
