/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.AttainHiddenState

/-! # Learners that play in blocks

A learner that plays in blocks is in a state `m ∈ M` at the beginning of a block. The block has
`L m ≥ 1` rounds, the round `j` of the block pulls the arm `arm (m, j)`, and its feedback is written
in a buffer `x ∈ X` (the map `w`). At the end of the block, the next state is drawn from `N (m, x)`.

## Main statement

* `exists_algorithm_blocks`: one LML algorithm whose total cost over `T` rounds is at most
  the mean of `V T`, where `V` satisfies the dynamic programming **equation of the blocks**: the
  buffer is drawn at once, from any law `lam` which is the law of the feedbacks.

Draft (not reviewed, namespace `Incognita.Exploration.P017`), without `sorry`: a part of the proof
of [INC-P017, Theorem `thm:attain`]. It waits for the proof pull requests of `attain_upper`, which
move it to `Incognita/ForLML/SequentialLearning/BlockLearner.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Incognita.Exploration.P017

open Learning

variable {α 𝓨 M X : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace 𝓨] [MeasurableSpace M] [MeasurableSpace X]

/-- **A learner that plays in blocks is an algorithm.** The buffer starts at `x₀`. The relation
`R m j x x'` says that the buffers `x` and `x'` agree on what is not overwritten after the round
`j` of the block: at the end of the block, the next state does not depend on the initial buffer. A
law `lam` is the law of the feedbacks of the block when it is invariant if one entry is drawn again.
`V t m` is the cost of the next `t` rounds, from the beginning of a block in the state `m`. -/
theorem exists_algorithm_blocks (μ₀ : Measure M) [IsProbabilityMeasure μ₀] {arm : M × ℕ → α}
    (harm : Measurable arm) {L : M → ℕ} (hL : Measurable L) (hL1 : ∀ m, 1 ≤ L m)
    {w : (M × ℕ) × X × 𝓨 → X} (hw : Measurable w) (x₀ : X) (N : Kernel (M × X) M)
    [IsMarkovKernel N] (R : M → ℕ → X → X → Prop) (hR0 : ∀ m x x', R m 0 x x')
    (hRs : ∀ m j x x' y, j < L m → R m j x x' → R m (j + 1) (w ((m, j), x, y)) (w ((m, j), x', y)))
    (hRL : ∀ m x x', R m (L m) x x' → N (m, x) = N (m, x')) :
    ∃ alg : Algorithm Unit α 𝓨, ∀ (ν : Kernel α 𝓨) [IsMarkovKernel ν] (c : α → ℝ≥0∞),
      ∃ V : ℕ → M → ℝ≥0∞, (∀ t, Measurable (V t)) ∧ Monotone V ∧ (∀ m, V 0 m = 0) ∧
        (∀ D : ℝ≥0∞, (∀ a, c a ≤ D) → ∀ t m, V t m ≤ t * D) ∧
        (∀ m (lam : Measure X) [IsProbabilityMeasure lam],
          (∀ j < L m, ∀ f : X → ℝ≥0∞, Measurable f →
            ∫⁻ y, ∫⁻ x, f (w ((m, j), x, y)) ∂lam ∂ν (arm (m, j)) = ∫⁻ x, f x ∂lam) →
          ∀ t, V t m = ∑ j ∈ range (min t (L m)), c (arm (m, j)) +
            ∫⁻ x, ∫⁻ m', V (t - L m) m' ∂N (m, x) ∂lam) ∧
        ∀ T, ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤
          ∫⁻ m, V T m ∂μ₀ := by
  classical
  let act : M × ℕ × X → α := fun s ↦ arm (s.1, s.2.1)
  have hact : Measurable act := harm.comp (by fun_prop)
  let st : M → M × ℕ × X := fun m ↦ (m, 0, x₀)
  have hst : Measurable st := by fun_prop
  -- the transitions
  let up : (M × ℕ × X) × 𝓨 → X := fun q ↦ w ((q.1.1, q.1.2.1), q.1.2.2, q.2)
  have hup : Measurable up := hw.comp (by fun_prop)
  have hS : MeasurableSet {q : (M × ℕ × X) × 𝓨 | q.1.2.1 + 1 < L q.1.1} :=
    measurableSet_lt (by fun_prop) (hL.comp (by fun_prop))
  let U : Kernel ((M × ℕ × X) × 𝓨) (M × ℕ × X) := Kernel.piecewise hS
    (Kernel.deterministic (fun q ↦ (q.1.1, q.1.2.1 + 1, up q)) (by fun_prop))
    ((N.comap (fun q ↦ (q.1.1, up q)) (by fun_prop)).map st)
  have hUM : IsMarkovKernel U := by
    have := Kernel.IsMarkovKernel.map (N.comap (fun q : (M × ℕ × X) × 𝓨 ↦ (q.1.1, up q))
      (by fun_prop)) hst
    infer_instance
  have hU1 : ∀ m j x y (f : M × ℕ × X → ℝ≥0∞), Measurable f → j + 1 < L m →
      ∫⁻ s, f s ∂U ((m, j, x), y) = f (m, j + 1, w ((m, j), x, y)) := fun m j x y f hf hj ↦ by
    have : U ((m, j, x), y) = Measure.dirac (m, j + 1, w ((m, j), x, y)) := by
      rw [Kernel.piecewise_apply, ite_eq_left (by exact hj), Kernel.deterministic_apply]
    rw [this, lintegral_dirac' _ hf]
  have hU2 : ∀ m j x y (f : M × ℕ × X → ℝ≥0∞), Measurable f → ¬ j + 1 < L m →
      ∫⁻ s, f s ∂U ((m, j, x), y) = ∫⁻ m', f (st m') ∂N (m, w ((m, j), x, y)) :=
    fun m j x y f hf hj ↦ by
      have : U ((m, j, x), y) = (N (m, w ((m, j), x, y))).map st := by
        rw [Kernel.piecewise_apply, ite_eq_right (by exact hj), Kernel.map_apply _ hst,
          Kernel.comap_apply]
      rw [this, lintegral_map hf hst]
  obtain ⟨alg, halg⟩ := exists_algorithm_hiddenState (μ₀.map st) hact U
  refine ⟨alg, fun ν _ c ↦ ?_⟩
  -- the cost of the next `t` rounds
  let J : ℕ → M × ℕ × X → ℝ≥0∞ := fun t ↦ Nat.rec (fun _ ↦ 0)
    (fun _ J s ↦ c (act s) + ∫⁻ y, ∫⁻ s', J s' ∂U (s, y) ∂ν (act s)) t
  have hJs : ∀ t s, J (t + 1) s = c (act s) + ∫⁻ y, ∫⁻ s', J t s' ∂U (s, y) ∂ν (act s) :=
    fun _ _ ↦ rfl
  have hJ : ∀ t, Measurable (J t) := fun t ↦ by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      exact ((measurable_of_finite c).comp hact).add
        (ih.lintegral_kernel.lintegral_kernel_prod_right' (κ := ν.comap act hact))
  have hmono : Monotone J := monotone_nat_of_le_succ fun t ↦ by
    induction t with
    | zero => exact fun s ↦ zero_le
    | succ t ih =>
      intro s
      rw [hJs t, hJs (t + 1)]
      gcongr with y s'
      exact ih s'
  -- the initial buffer does not matter
  have hins : ∀ t m j x x', j < L m → R m j x x' → J t (m, j, x) = J t (m, j, x') := fun t ↦ by
    induction t with
    | zero => intros; rfl
    | succ t ih =>
      intro m j x x' hj hR
      rw [hJs, hJs]
      refine congrArg (c (arm (m, j)) + ·) (lintegral_congr fun y ↦ ?_)
      by_cases hj' : j + 1 < L m
      · rw [hU1 _ _ _ _ _ (hJ t) hj', hU1 _ _ _ _ _ (hJ t) hj']
        exact ih _ _ _ _ hj' (hRs _ _ _ _ y hj hR)
      · rw [hU2 _ _ _ _ _ (hJ t) hj', hU2 _ _ _ _ _ (hJ t) hj', hRL m _ (w ((m, j), x', y))]
        rw [show L m = j + 1 by omega]
        exact hRs _ _ _ _ y hj hR
  refine ⟨fun t m ↦ J t (st m), fun t ↦ (hJ t).comp hst, fun _ _ h m ↦ hmono h _, fun _ ↦ rfl,
    fun D hD t m ↦ ?_, fun m lam _ hlam t ↦ ?_, fun T ↦ ?_⟩
  · have : ∀ t s, J t s ≤ t * D := fun t ↦ by
      induction t with
      | zero => exact fun s ↦ zero_le
      | succ t ih =>
        intro s
        rw [hJs, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        refine add_le_add ((lintegral_mono fun y ↦ lintegral_mono fun s' ↦ ih s').trans ?_) (hD _)
        simp
    exact this t _
  · have key : ∀ t j, j < L m → ∫⁻ x, J t (m, j, x) ∂lam =
        ∑ i ∈ range (min t (L m - j)), c (arm (m, j + i)) +
          ∫⁻ x, ∫⁻ m', J (t - (L m - j)) (st m') ∂N (m, x) ∂lam := fun t ↦ by
      induction t with
      | zero =>
        intro j hj
        simp only [Nat.zero_min, range_zero, sum_empty, Nat.zero_sub, zero_add]
        change ∫⁻ _, 0 ∂lam = ∫⁻ x, ∫⁻ _, 0 ∂N (m, x) ∂lam
        simp
      | succ t ih =>
        intro j hj
        have hJj : ∀ j, Measurable fun x ↦ J t (m, j, x) := fun j ↦ (hJ t).comp (by fun_prop)
        have hswap : ∀ f : X → ℝ≥0∞, Measurable f →
            ∫⁻ x, ∫⁻ y, f (w ((m, j), x, y)) ∂ν (arm (m, j)) ∂lam = ∫⁻ x, f x ∂lam :=
          fun f hf ↦ by
            rw [lintegral_lintegral_swap (f := fun x y ↦ f (w ((m, j), x, y)))
              (hf.comp (hw.comp (by fun_prop))).aemeasurable]
            exact hlam j hj f hf
        have h1 : ∫⁻ x, J (t + 1) (m, j, x) ∂lam = c (arm (m, j)) +
            ∫⁻ x, ∫⁻ y, ∫⁻ s', J t s' ∂U ((m, j, x), y) ∂ν (arm (m, j)) ∂lam := by
          simp only [hJs]
          change ∫⁻ x, c (arm (m, j)) + _ ∂lam = _
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rw [h1]
        by_cases hj' : j + 1 < L m
        · simp only [hU1 _ _ _ _ _ (hJ t) hj']
          rw [hswap _ (hJj (j + 1)), ih (j + 1) hj', ← add_assoc]
          have h2 : min (t + 1) (L m - j) = min t (L m - (j + 1)) + 1 := by omega
          have h3 : t + 1 - (L m - j) = t - (L m - (j + 1)) := by omega
          rw [h2, h3, sum_range_succ', add_zero, add_comm (c _)]
          simp only [add_assoc, add_comm 1]
        · simp only [hU2 _ _ _ _ _ (hJ t) hj']
          rw [hswap (fun x ↦ ∫⁻ m', J t (st m') ∂N (m, x))
            (((hJ t).comp hst).lintegral_kernel.comp measurable_prodMk_left)]
          have h2 : L m - j = 1 := by omega
          simp [h2]
    have h0 : 0 < L m := hL1 m
    calc J t (st m) = ∫⁻ x, J t (m, 0, x) ∂lam := by
          rw [lintegral_congr fun x ↦ hins t m 0 x x₀ h0 (hR0 _ _ _), lintegral_const,
            measure_univ, mul_one]
      _ = _ := by simpa using key t 0 h0
  · exact (halg ν c J hJ (fun t s ↦ (hJs t s).ge) T).trans_eq (lintegral_map (hJ T) hst)

end Incognita.Exploration.P017
