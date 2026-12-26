/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LogInequalities
public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P013.WassersteinEmpirical
public import Incognita.TransferBandits.CappedTransferEvents
public import Incognita.TransferBandits.LawTransferUpper

/-! # P016: typical samples

`typical_samples` [INC-P016, Lemma `lem:cap-event`]: at a round `t ≥ 3`, the target samples are
typical with probability at least `1 - 2 K t⁻³` (Hoeffding's inequality at each number of values
`s ≤ t`), and, when `g(t) ≥ 8`, the target samples and the large source samples are typical with
probability at least `1 - 3 K t⁻³` (the concentration of the empirical law in `W₁`,
[INC-P013, Lemma `lem:w1-emp`(b)], and a geometric series). The proof is that of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

section OneArm

variable {α : Type*} [MeasurableSpace α]

/-- [INC-P016, proof of Lemma `lem:cap-event`, first claim] Hoeffding's inequality for the stack of
one arm, at each number `1 ≤ s ≤ t` of values. -/
lemma measure_exists_sqrt_le_abs_sub_le {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) (k : α) {t : ℕ}
    (ht : 1 ≤ t) :
    Bandits.streamMeasure ν {X | ∃ s ∈ Icc 1 t, √(2 * Real.log t / s) ≤
        |(∑ j ∈ range s, X j k) / s - (ν k)[id]|} ≤ ENNReal.ofReal (2 / (t : ℝ) ^ 3) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log t := Real.log_natCast_nonneg t
  have hlaw (j : ℕ) : MeasurePreserving (fun X : ℕ → α → ℝ ↦ X j k) (Bandits.streamMeasure ν)
      (ν k) := ⟨by fun_prop, (Bandits.hasLaw_eval_eval_streamMeasure ν j k).map_eq⟩
  have hsub : {X : ℕ → α → ℝ | ∃ s ∈ Icc 1 t, √(2 * Real.log t / s) ≤
      |(∑ j ∈ range s, X j k) / s - (ν k)[id]|} ⊆ ⋃ s ∈ Icc 1 t,
        {X | s * √(2 * Real.log t / s) ≤ |∑ j ∈ range s, (X j k - (ν k)[id])|} := by
    rintro X ⟨s, hs, hX⟩
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 hs).1
    refine Set.mem_biUnion hs ?_
    have h : ∑ j ∈ range s, (X j k - (ν k)[id]) =
        s * ((∑ j ∈ range s, X j k) / s - (ν k)[id]) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    rw [Set.mem_ofPred_eq, h, abs_mul, abs_of_pos hs0]
    gcongr
  have hmean (j : ℕ) : ∫ X, X j k ∂(Bandits.streamMeasure ν) = (ν k)[id] := by
    rw [← (hlaw j).map_eq, integral_map (hlaw j).measurable.aemeasurable (by fun_prop)]
    rfl
  have hterm (s : ℕ) (hs : s ∈ Icc 1 t) : Bandits.streamMeasure ν
      {X | s * √(2 * Real.log t / s) ≤ |∑ j ∈ range s, (X j k - (ν k)[id])|} ≤
        ENNReal.ofReal (2 / (t : ℝ) ^ 4) := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.1 hs).1
    refine (measure_mul_le_abs_sum_range_sub_le (Bandits.iIndepFun_eval_streamMeasure'' ν k)
      (fun j ↦ (hlaw j).measurable.aemeasurable)
      (fun j ↦ (hlaw j).quasiMeasurePreserving.ae (hν.2 k)) hmean (mem_Icc.1 hs).1
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.exp_natCast_mul, Real.sq_sqrt (by positivity)]
    have h : (s : ℝ) * -(2 * (2 * Real.log t / s)) = -((4 : ℕ) * Real.log t) := by
      push_cast
      field_simp
      ring
    rw [h, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log ht0, div_eq_mul_inv]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((sum_le_sum hterm).trans ?_))
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul ht0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- [INC-P016, proof of Lemma `lem:cap-event`, second claim] The numerical bound: for
`8 ≤ g ≤ log t`, the sum over `n ≥ g log t` of the bounds `(8/r) e^{-4n/g}`, with `r = √(8/g)`, is
at most `t⁻³`. -/
lemma eight_div_mul_inv_le {g t : ℝ} (ht : 0 < t) (hg : 8 ≤ g) (hgt : g ≤ Real.log t) :
    8 / √(8 / g) * ((t ^ 4)⁻¹ * (1 - Real.exp (-(4 / g)))⁻¹) ≤ 1 / t ^ 3 := by
  have hg0 : 0 < g := by linarith
  have hb0 : 0 < 4 / g := by positivity
  -- `1 - e^{-b} ≥ b/2` on `[0, 1]`
  have h1 : (1 - Real.exp (-(4 / g)))⁻¹ ≤ g / 2 := by
    have h := BatchedBandits.min_div_two_le_one_sub_exp_neg hb0.le
    rw [min_eq_left (by rw [div_le_one hg0]; linarith)] at h
    calc _ ≤ (4 / g / 2)⁻¹ := inv_anti₀ (by positivity) h
      _ = g / 2 := by field_simp; norm_num
  -- `8/r = √(8 g)`, and `√(8 g) g / 2 ≤ t`
  have h2 : 8 / √(8 / g) = √(8 * g) := by
    rw [div_eq_iff (by positivity), ← Real.sqrt_mul (by positivity),
      show 8 * g * (8 / g) = 8 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
  have h3 : √(8 * g) * (g / 2) ≤ t := by
    refine (sq_le_sq₀ (by positivity) ht.le).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : (2 * Real.log t) ^ 4 / (4 : ℕ).factorial ≤ t ^ 2 := by
      refine (Real.pow_div_factorial_le_exp _ (by linarith) 4).trans_eq ?_
      rw [show 2 * Real.log t = (2 : ℕ) * Real.log t by norm_num, Real.exp_natCast_mul,
        Real.exp_log ht]
    refine le_trans ?_ h4
    have h5 : g ^ 4 ≤ Real.log t ^ 4 := by gcongr
    have h6 : 8 * g ^ 3 ≤ g ^ 4 := by nlinarith [pow_pos hg0 3]
    have h7 : (2 * Real.log t) ^ 4 / (4 : ℕ).factorial = 2 / 3 * Real.log t ^ 4 := by
      norm_num [Nat.factorial]
      ring
    rw [h7]
    nlinarith [pow_pos hg0 3]
  calc _ ≤ √(8 * g) * ((t ^ 4)⁻¹ * (g / 2)) := by rw [h2]; gcongr
    _ = √(8 * g) * (g / 2) * (t ^ 4)⁻¹ := by ring
    _ ≤ t * (t ^ 4)⁻¹ := by gcongr
    _ = 1 / t ^ 3 := by field_simp

/-- [INC-P016, proof of Lemma `lem:cap-event`, second claim] For one arm, the source samples of at
least `g log t` values are all within `√(8/g)` of the source law in `W₁`, with probability at least
`1 - t⁻³`. -/
lemma measure_exists_sqrt_le_unitIpm_le {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α)
    {t : ℕ} (ht : 0 < t) {g : ℝ} (hg : 8 ≤ g) (hgt : g ≤ Real.log t) :
    sourceMeasure ν' {ω | ∃ n : ℕ, g * Real.log t ≤ n ∧ √(8 / g) ≤ unitIpm unitW1Class
        ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (ω.2 k j)) (ν' k)} ≤
      ENNReal.ofReal (1 / (t : ℝ) ^ 3) := by
  have hν1 : IsMarkovKernel ν' := hν'.1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hg0 : 0 < g := by linarith
  have hlog : 0 < Real.log t := by linarith
  set n₀ := ⌈g * Real.log t⌉₊
  have hn₀ : 1 ≤ n₀ := Nat.ceil_pos.2 (by positivity)
  set q := Real.exp (-(4 / g)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 (by positivity))
  have hdev := (P013.w1_empirical.2 (P := ⟨ν' k, inferInstance⟩)
    (LMLExplore.Identification.mem_unitIntervalLaws_iff.2 (hν'.2 k))
    (X := fun j (ω : SourceSpace α) ↦ ω.2 k j) (fun j ↦ by fun_prop)
    (map_eval_sourceMeasure ν' k) (iIndepFun_stack_sourceMeasure ν' k) (√(8 / g))
    ⟨by positivity, Real.sqrt_le_one.2 (by rw [div_le_one hg0]; exact hg)⟩).1
  calc _ ≤ sourceMeasure ν' (⋃ i : ℕ, {ω | √(8 / g) ≤ unitIpm unitW1Class
        (((n₀ + i : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ range (n₀ + i), Measure.dirac (ω.2 k j)) (ν' k)}) := by
        refine measure_mono fun ω ⟨n, hn, hω⟩ ↦ Set.mem_iUnion.2 ⟨n - n₀, ?_⟩
        rw [show n₀ + (n - n₀) = n from Nat.add_sub_cancel' (Nat.ceil_le.2 hn)]
        exact hω
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (8 / √(8 / g) * q ^ n₀ * q ^ i) := by
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦
          (hdev (n₀ + i) (by omega)).trans_eq ?_)
        rw [Real.sq_sqrt (by positivity), mul_assoc, ← pow_add, hq, ← Real.exp_natCast_mul]
        congr 3
        ring
    _ = ENNReal.ofReal (8 / √(8 / g) * (q ^ n₀ * (1 - q)⁻¹)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
          ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0.le hq1, mul_assoc]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (eight_div_mul_inv_le ht0 hg hgt))
        have hqn : q ^ n₀ ≤ ((t : ℝ) ^ 4)⁻¹ := by
          have h : (t : ℝ) ^ 4 = Real.exp ((4 : ℕ) * Real.log t) := by
            rw [Real.exp_natCast_mul, Real.exp_log ht0]
          rw [h, ← Real.exp_neg, hq, ← Real.exp_natCast_mul, Real.exp_le_exp, mul_neg,
            neg_le_neg_iff]
          have h1 := Nat.le_ceil (g * Real.log t)
          rw [← mul_div_assoc, le_div_iff₀ hg0]
          push_cast
          linarith
        have h1q := inv_pos.2 (sub_pos.2 hq1)
        gcongr

end OneArm

/-- [INC-P016, Lemma `lem:cap-event`] At a round `t ≥ 3`, the target samples are typical with
probability at least `1 - 2 K t^{-3}`; if `g(t) ≥ 8`, the target samples and the large source
samples are typical with probability at least `1 - 3 K t^{-3}`. `K ≥ 2` is not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem typical_samples {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (S : CappedSchedule) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {t : ℕ} (ht : 3 ≤ t) :
    Bandits.streamMeasure ν {X | ¬ TypicalTarget ν t X} ≤
        ENNReal.ofReal (2 * Fintype.card α / (t : ℝ) ^ 3) ∧
      (8 ≤ S.rate t →
        ((sourceMeasure ν').prod (Bandits.streamMeasure ν))
            {p | ¬ TypicalSamples S.rate ν ν' t p.2 p.1.2} ≤
          ENNReal.ofReal (3 * Fintype.card α / (t : ℝ) ^ 3)) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  -- a union bound over the arms
  have hsum {Ω : Type _} [MeasurableSpace Ω] (μ : Measure Ω) (E : α → Set Ω) {c : ℝ}
      (h : ∀ k, μ (E k) ≤ ENNReal.ofReal c) :
      μ (⋃ k, E k) ≤ ENNReal.ofReal (Fintype.card α * c) := by
    refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun k _ ↦ h k).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have htarget : Bandits.streamMeasure ν {X | ¬ TypicalTarget ν t X} ≤
      ENNReal.ofReal (2 * Fintype.card α / (t : ℝ) ^ 3) := by
    refine (measure_mono fun X hX ↦ ?_).trans ((hsum _ _ fun k ↦
      measure_exists_sqrt_le_abs_sub_le hν k (by omega : 1 ≤ t)).trans_eq ?_)
    · simp only [TypicalTarget, Set.mem_ofPred_eq, not_forall, not_lt] at hX
      obtain ⟨k, s, hs1, hst, hX⟩ := hX
      exact Set.mem_iUnion.2 ⟨k, s, mem_Icc.2 ⟨hs1, hst⟩, hX⟩
    · congr 1
      ring
  refine ⟨htarget, fun hg ↦ ?_⟩
  have hgt : S.rate t ≤ Real.log t := by
    have h := S.rate_le t
    rwa [max_eq_left (by exact_mod_cast ht)] at h
  set E : Set (SourceSpace α) := {ω | ∃ k, ∃ n : ℕ, S.rate t * Real.log t ≤ n ∧
    √(8 / S.rate t) ≤ unitIpm unitW1Class
      ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (ω.2 k j)) (ν' k)}
  have hsource : sourceMeasure ν' E ≤ ENNReal.ofReal (Fintype.card α * (1 / (t : ℝ) ^ 3)) :=
    (measure_mono fun ω hω ↦ Set.mem_iUnion.2 hω).trans (hsum _ _ fun k ↦
      measure_exists_sqrt_le_unitIpm_le hν' k (by omega : 0 < t) hg hgt)
  calc _ ≤ ((sourceMeasure ν').prod (Bandits.streamMeasure ν))
        (Set.univ ×ˢ {X | ¬ TypicalTarget ν t X} ∪ E ×ˢ Set.univ) := by
        refine measure_mono fun p hp ↦ ?_
        by_cases h1 : TypicalTarget ν t p.2
        · refine .inr ⟨?_, Set.mem_univ _⟩
          by_contra h2
          refine hp ⟨h1, fun k n hn ↦ not_le.1 fun h ↦ h2 ⟨k, n, hn, h⟩⟩
        · exact .inl ⟨Set.mem_univ _, h1⟩
    _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
        refine (add_le_add htarget hsource).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Incognita.P016
