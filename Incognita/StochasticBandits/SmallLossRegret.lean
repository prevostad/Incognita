/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import LMLExplore.Bandits.TsallisINF.MirrorDescent

/-! # The minimax regret on `[0, 1]` for small losses

If the laws of a class are carried by `[0, 1]` and their losses `1 - X` have second moment at most
`s`, then the minimax regret of the class is at most `2 √(2 s K T)` at every horizon `T ≥ 1`.

The learner is LMLExplore's mirror descent with the 1/2-Tsallis potential and importance-weighted
losses, `LMLExplore.Bandits.tsallisMD`, with the learning rate `√(2 / (s T))`. LMLExplore proves the
case `s = 1` (`TsallisMD.integral_regret_le_two_mul_sqrt`); its inequality along each run
(`TsallisMD.sum_one_sub_sub_iwEstimator_le`) keeps the squares of the losses, and only the
expectation of the local norm changes here.

## Main statements

* `integral_localNorm_le`: the expected local norm of a round is at most `s √K`.
* `minimaxRegret_le_of_sq_loss`: `R⋆(T) ≤ 2 √(2 s K T)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset LMLExplore LMLExplore.Bandits

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
  {η s : ℝ}

/-- **The expected local norm of a round, for small losses.** Along a run of `tsallisMD η _` on a
bandit with rewards in `[0, 1]` and `∫ (1 - x)² dν_a ≤ s` for every arm `a`, the local norm
`∑_b P_t(b)^{3/2} G_t(b)²` of the importance-weighted losses `G_t` has expectation at most `s √K`:
it is `(1 - Y_t)² P_t(A_t)^{-1/2}`, of conditional expectation at most `s ∑_b √P_t(b)`. -/
lemma integral_localNorm_le (hη : 0 < η)
    (h : IsAlgEnvSeq O A Y (tsallisMD η hη.ne') (Environment.bandit ν) P) {t : ℕ}
    (hY : ∀ᵐ ω ∂P, Y t ω ∈ Set.Icc 0 1) (hs : ∀ a, ∫ x, (1 - x) ^ 2 ∂(ν a) ≤ s) :
    ∫ ω, ∑ b, tsallisMDWeights η t (history O A Y t ω) b *
      √(tsallisMDWeights η t (history O A Y t ω) b) *
      iwEstimator (tsallisMDWeights η t (history O A Y t ω)) (A t ω) (1 - Y t ω) b ^ 2 ∂P ≤
      s * √(Fintype.card α) := by
  have h' := (isAlgEnvSeq_tsallisMD_iff hη.ne').1 h
  have hpos := fun (x : Hist Unit α ℝ t) b ↦ tsallisMDWeights_pos hη.ne' t x b
  -- the local norm is `f(past)(A_t) (1 - Y_t)²` with `f = P_t^{-1/2}`
  have hf : ∀ ω, ∑ b, tsallisMDWeights η t (history O A Y t ω) b *
      √(tsallisMDWeights η t (history O A Y t ω) b) *
      iwEstimator (tsallisMDWeights η t (history O A Y t ω)) (A t ω) (1 - Y t ω) b ^ 2 =
      √(tsallisMDWeights η t (history O A Y t ω) (A t ω)) /
        tsallisMDWeights η t (history O A Y t ω) (A t ω) * (1 - Y t ω) ^ 2 := fun ω ↦ by
    rw [sum_eq_single (A t ω) (fun b _ hb ↦ by rw [iwEstimator_apply_of_ne hb]; ring) (by simp),
      iwEstimator_apply_self]
    have := hpos (history O A Y t ω) (A t ω)
    field_simp
  have hint := TsallisMD.integrable_sum_mul_sqrt_mul_iwEstimator_sq hη h hY
  simp_rw [hf] at hint ⊢
  have hZ : Integrable (fun ω ↦ (1 - Y t ω) ^ 2) P := by
    have hYm := h.measurable_feedback t
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) (hY.mono fun ω hω ↦ ⟨sq_nonneg _, ?_⟩)
    exact pow_le_one₀ (sub_nonneg.2 hω.2) (by linarith [hω.1])
  have hZm := h.condExp_feedback_comp t (g := fun y ↦ (1 - y) ^ 2)
    (by fun_prop : Measurable fun y : ℝ ↦ (1 - y) ^ 2).stronglyMeasurable hZ
  have hc := WeightAlgorithm.condExp_comp_action_mul h' t
    (f := fun x b ↦ √(tsallisMDWeights η t x.1 b) / tsallisMDWeights η t x.1 b)
    (m := fun _ b ↦ ∫ y, (1 - y) ^ 2 ∂(ν b)) (fun b ↦ by
      have : Measurable fun x : Hist Unit α ℝ t × Unit ↦ tsallisMDWeights η t x.1 b :=
        (measurable_pi_apply b).comp ((measurable_tsallisMDWeights hη.ne' t).comp measurable_fst)
      exact this.sqrt.div this) (fun b ↦ measurable_const) hZ hZm hint
  rw [← integral_condExp (h'.filtrationObs.le t), integral_congr_ae hc]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_)
    (integrable_const (s * √(Fintype.card α))) (ae_of_all _ fun ω ↦ ?_)).trans (by simp)
  · refine sum_nonneg fun b _ ↦ ?_
    have := hpos (history O A Y t ω) b
    have : 0 ≤ ∫ y, (1 - y) ^ 2 ∂(ν b) := integral_nonneg fun y ↦ sq_nonneg _
    positivity
  · have h0 : 0 ≤ s := (integral_nonneg fun y ↦ sq_nonneg _).trans (hs (A t ω))
    calc _ ≤ ∑ b, s * √(tsallisMDWeights η t (history O A Y t ω) b) := by
          refine sum_le_sum fun b _ ↦ ?_
          have := hpos (history O A Y t ω) b
          rw [← mul_assoc, mul_div_cancel₀ _ this.ne', mul_comm]
          exact mul_le_mul_of_nonneg_right (hs b) (Real.sqrt_nonneg _)
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_sqrt_le_sqrt_card (tsallisMDWeights_mem_simplex hη.ne' _ _)) h0

omit [DecidableEq α] in
/-- **Minimax regret on `[0, 1]` for small losses.** Let `C` be a class of probability laws on
`[0, 1]` with `∫ (1 - x)² dQ ≤ s` for `Q ∈ C`, `s > 0`. For `K` arms and every horizon `T ≥ 1`,
`R⋆(T) ≤ 2 √(2 s K T)`. The learner is `tsallisMD` with `η = √(2 / (s T))`. -/
theorem minimaxRegret_le_of_sq_loss {C : Set (Measure ℝ)} (hs : 0 < s)
    (hC : ∀ Q ∈ C, (∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ x, (1 - x) ^ 2 ∂Q ≤ s) {T : ℕ}
    (hT : 0 < T) :
    minimaxRegret (productClass fun _ : α ↦ C) T ≤
      ENNReal.ofReal (2 * √(2 * s * Fintype.card α * T)) := by
  classical
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  set η : ℝ := √(2 / (s * T)) with hηdef
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  refine iInf_le_of_le (tsallisMD η hη.ne') (iSup₂_le fun ν hν ↦ iSup_le fun hνm ↦
    ENNReal.ofReal_le_ofReal ?_)
  have h := IT.isAlgEnvSeq_trajMeasure (tsallisMD (𝓞 := Unit) (α := α) η hη.ne')
    (Environment.bandit ν)
  have h' := (isAlgEnvSeq_tsallisMD_iff hη.ne').1 h
  refine h.integral_regret_le_of_pseudoRegret_le (fun a ↦ (hC _ (hν a)).1) fun hY ↦
    pseudoRegret_le_iff.2 fun a ↦ ?_
  have hYt (t : ℕ) (ht : t < T) := hY.mono fun _ hω ↦ hω t ht
  have hV (t : ℕ) (ht : t ∈ range T) :=
    TsallisMD.integrable_sum_mul_sqrt_mul_iwEstimator_sq hη h (hYt t (mem_range.1 ht))
  have hint (t : ℕ) (ht : t ∈ range T) :=
    ((integrable_const 1).sub (Integrable.of_mem_Icc 0 1 (h.measurable_feedback t).aemeasurable
      (hYt t (mem_range.1 ht)))).sub
      (WeightAlgorithm.integrable_iwEstimator_one_sub h' (hYt t (mem_range.1 ht)) a)
  rw [WeightAlgorithm.integral_sum_means_sub_eq_integral_sum_one_sub_sub_iwEstimator h' hYt
    fun t _ ↦ ae_of_all _ fun ω ↦ tsallisMDWeights_pos hη.ne' _ _ a]
  -- the inequality along the runs, integrated
  refine (integral_mono_ae (integrable_finsetSum _ hint)
    ((integrable_const _).add ((integrable_finsetSum _ hV).const_mul _))
    (hY.mono fun ω hω ↦ TsallisMD.sum_one_sub_sub_iwEstimator_le hη _ _ _ ω
      (fun t ht ↦ (hω t ht).2) a)).trans ?_
  rw [integral_add' (integrable_const _) ((integrable_finsetSum _ hV).const_mul _),
    integral_const_mul, integral_finsetSum _ hV, integral_const, probReal_univ, one_smul]
  have hsum := sum_le_sum fun t ht ↦
    integral_localNorm_le hη h (hYt t (mem_range.1 ht)) fun a ↦ (hC _ (hν a)).2
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hsum hη.le) _).trans ?_
  -- the choice of the learning rate
  have hη2 : η ^ 2 = 2 / (s * T) := Real.sq_sqrt (by positivity)
  have h1 : √(2 * s * Fintype.card α * T) = √(Fintype.card α) * (η * (s * T)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ η * (s * T)), ← Real.sqrt_mul (by positivity),
      mul_pow, hη2]
    congr 1
    field_simp
  have h2 : 2 / η = η * (s * T) := by
    rw [div_eq_iff hη.ne']
    calc (2 : ℝ) = 2 / (s * T) * (s * T) := by field_simp
      _ = _ := by rw [← hη2]; ring
  have h3 : 2 * (√(Fintype.card α) - 1) / η ≤ √(Fintype.card α) * (η * (s * T)) := by
    rw [← h2, mul_div_right_comm, mul_comm]
    gcongr
    linarith
  rw [h1]
  linarith

end Incognita.StochasticBandits
