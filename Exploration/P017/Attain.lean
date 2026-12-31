/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.AttainRun
public import Incognita.P017.LowerWindow
public import Incognita.P017.ValueAttained
public import Incognita.StochasticBandits.RandomizedMinimax

/-! # P017, `thm:attain`, `eq:attain`: the anytime upper bound without richness

The end of the proof of [INC-P017, Theorem `thm:attain`], for the learner of
`Exploration.P017.AttainLearner`, whose cost `v` over `T` rounds is bounded along one run without
tests (`lintegral_start_le`).

* `exists_test`: the test after a block compares the virtual rewards of the past blocks with the
  means of fresh samples. `sum_prod_test_le`: what the tests give on one path.
* `exists_sum_test_le`, `exists_sum_exp_le`: the test samples cost at most `ε √T + C`, and the
  blocks after an outlier have a bounded cost.
* `exists_algorithm_le`: `v` is at most the bound of Lemma `lem:run`, plus `ε √T + C`, plus
  `C₀ b^{-1/8} v`, where `b` is the size of the first blocks and `C₀ b^{-1/8}` bounds the
  probability that a test fails. As `v` is finite, a large `b` gives the theorem.

## Main statements

They have the types of the frozen statements `Incognita.Statements.P017.*`.

* `attain_upper` [INC-P017, Theorem `thm:attain`, first claim].
* `main_upper` [INC-P017, Theorem `thm:main`(ii)].
* `attain_exact` [INC-P017, Theorem `thm:attain`, second claim].

Draft (not reviewed, namespace `Incognita.Exploration.P017`), without `sorry`: a part of the proof
of [INC-P017, Theorem `thm:attain`]. It waits for the proof pull requests of `attain_upper`, which
move it to `Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning

open scoped ENNReal NNReal

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- **The test** [INC-P017, Definition `def:blockpolicy`], with fresh samples `z (k, l)`, `l < D`,
of the arms. A block of size `B ≤ D` is accepted when its virtual reward is at distance at most
`2 B^{1/2 + 1/16}` from `B` times the mean of the samples of its arm. Up to the probability
`2 K exp(-c D^{1/8})`, the test accepts the virtual rewards at distance `B^{1/2 + 1/16}` from their
means, and refuses an outlier. -/
lemma exists_test {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b σbar σp : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (ς : ℝ) {D : ℕ → ℕ}, (∀ n, 1 ≤ D n) →
      ∀ {B : ∀ n, (Fin (n + 1) → α × ℝ) → Fin (n + 1) → ℕ}, (∀ n i, Measurable fun h ↦ B n h i) →
      ∃ G : ∀ n, Set ((Fin (n + 1) → α × ℝ) × (α × ℕ → ℝ)), (∀ n, MeasurableSet (G n)) ∧
        (∀ n h z z', (∀ k, ∀ i < D n, z (k, i) = z' (k, i)) → ((h, z) ∈ G n ↔ (h, z') ∈ G n)) ∧
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], (∀ k, ν k ∈ subGaussClass a b σbar σp) → ∀ n h,
          ((∀ i, |ς * (h i).2 - B n h i * ∫ x, x ∂ν (h i).1| ≤
              (B n h i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)) →
            1 - (Measure.infinitePi fun p : α × ℕ ↦ ν p.1) {z | (h, z) ∈ G n} ≤
              Fintype.card α * ENNReal.ofReal (2 * Real.exp (-c * (D n : ℝ) ^ (1 / 8 : ℝ)))) ∧
          ((∃ i, B n h i ≤ D n ∧ 3 * (B n h i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) <
              |ς * (h i).2 - B n h i * ∫ x, x ∂ν (h i).1|) →
            (Measure.infinitePi fun p : α × ℕ ↦ ν p.1) {z | (h, z) ∈ G n} ≤
              Fintype.card α * ENNReal.ofReal (2 * Real.exp (-c * (D n : ℝ) ^ (1 / 8 : ℝ)))) := by
  refine ⟨(2 * (σp ^ 2 + 1))⁻¹, by positivity, fun ς D hD B hB ↦ ⟨fun n ↦ {p | ∀ i,
    B n p.1 i ≤ D n → |ς * (p.1 i).2 - B n p.1 i * ((∑ l ∈ range (D n), p.2 ((p.1 i).1, l)) / D n)|
      ≤ 2 * (B n p.1 i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)}, fun n ↦ ?_, fun n h z z' hz ↦ ?_,
    fun ν _ hν n h ↦ ?_⟩⟩
  · have h1 : Measurable fun p : (α × ℕ) × (α × ℕ → ℝ) ↦ p.2 p.1 :=
      measurable_from_prod_countable_right fun k ↦ measurable_pi_apply k
    have h2 : ∀ i l, Measurable fun p : (Fin (n + 1) → α × ℝ) × (α × ℕ → ℝ) ↦
        p.2 ((p.1 i).1, l) := fun i l ↦ h1.comp (by fun_prop :
      Measurable fun p : (Fin (n + 1) → α × ℝ) × (α × ℕ → ℝ) ↦ (((p.1 i).1, l), p.2))
    have h3 : ∀ i, Measurable fun p : (Fin (n + 1) → α × ℝ) × (α × ℕ → ℝ) ↦ (B n p.1 i : ℝ) :=
      fun i ↦ (measurable_of_countable _).comp ((hB n i).comp measurable_fst)
    exact measurableSet_setOfPred.2 (Measurable.forall fun i ↦ Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le ((hB n i).comp measurable_fst)
        measurable_const)) (measurableSet_setOfPred.1 (measurableSet_le (by fun_prop)
          (((h3 i).pow_const _).const_mul 2))))
  · have h1 : ∀ k, ∑ l ∈ range (D n), z (k, l) = ∑ l ∈ range (D n), z' (k, l) := fun k ↦
      sum_congr rfl fun l hl ↦ hz k l (mem_range.1 hl)
    simp only [Set.mem_ofPred_eq, h1]
  · set ρ := Measure.infinitePi fun p : α × ℕ ↦ ν p.1
    set μ : α → ℝ := fun k ↦ ∫ x, x ∂ν k with hμ
    have hD0 : (0 : ℝ) < D n := by exact_mod_cast hD n
    set y := (D n : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) with hy
    let g : Set (α × ℕ → ℝ) := ⋃ k, {z | y < |∑ l ∈ range (D n), (z (k, l) - μ k)|}
    -- the probability that the mean of a sample is far from the mean of the arm
    have hg : ρ g ≤ Fintype.card α * ENNReal.ofReal (2 * Real.exp (-(2 * (σp ^ 2 + 1))⁻¹ *
        (D n : ℝ) ^ (1 / 8 : ℝ))) := by
      refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans_eq (by
        rw [sum_const, card_univ, nsmul_eq_mul]))
      have h1 : ∀ l ∈ range (D n), HasSubgaussianMGF (fun z : α × ℕ → ℝ ↦ z (k, l) - μ k)
          ((σp ^ 2).toNNReal + 1) ρ := fun l _ ↦ by
        refine HasSubgaussianMGF.of_map (X := fun x ↦ x - μ k) (Y := fun z : α × ℕ → ℝ ↦ z (k, l))
          (measurable_pi_apply _).aemeasurable ?_
        rw [Measure.infinitePi_map_eval (fun p : α × ℕ ↦ ν p.1) (k, l)]
        exact (hν k).2.2.2.mono le_self_add
      have h2 := LMLExplore.measureReal_le_abs_sum_le_of_iIndepFun ((iIndepFun_infinitePi
        (P := fun p : α × ℕ ↦ ν p.1) (X := fun p x ↦ x - μ p.1) fun _ ↦ by fun_prop).precomp
          (g := fun l : ℕ ↦ (k, l)) (Prod.mk_right_injective k)) h1
            (show 0 ≤ y by positivity)
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun _ hz ↦ (Set.mem_ofPred.1 hz).le).trans
        (h2.trans_eq ?_))
      have e : y ^ 2 = D n * (D n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_one_add' hD0.le
          (by norm_num)]
        norm_num
      rw [e, sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      congr 2
      field_simp
    -- otherwise the mean of the sample can replace the mean of the arm
    have hz : ∀ z ∉ g, ∀ i, B n h i ≤ D n → |B n h i * ((∑ l ∈ range (D n), z ((h i).1, l)) / D n) -
        B n h i * μ (h i).1| ≤ (B n h i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) := fun z hz i hi ↦ by
      have h1 : |∑ l ∈ range (D n), (z ((h i).1, l) - μ (h i).1)| ≤ y :=
        not_lt.1 fun h' ↦ hz (Set.mem_iUnion.2 ⟨_, h'⟩)
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
      have h2 : (B n h i : ℝ) * ((∑ l ∈ range (D n), z ((h i).1, l)) / D n) - B n h i * μ (h i).1 =
          B n h i / D n * (∑ l ∈ range (D n), z ((h i).1, l) - D n * μ (h i).1) := by
        field_simp
      rw [h2, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hD0]
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
      have h3 : ∀ x : ℕ, (x : ℝ) = (x : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) * (x : ℝ) ^ (7 / 16 : ℝ) :=
        fun x ↦ by
          rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
          norm_num
      calc (B n h i : ℝ) * y = (B n h i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) *
            (y * (B n h i : ℝ) ^ (7 / 16 : ℝ)) := by
              conv_lhs => rw [h3 (B n h i)]
              ring
        _ ≤ (B n h i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) * (y * (D n : ℝ) ^ (7 / 16 : ℝ)) := by gcongr
        _ = _ := by rw [hy, ← h3]
    refine ⟨fun hi ↦ ?_, fun ⟨i, hi, hi'⟩ ↦ ?_⟩
    · refine le_trans ?_ hg
      rw [tsub_le_iff_right, ← measure_univ (μ := ρ)]
      refine (measure_mono fun z _ ↦ ?_).trans (measure_union_le _ _)
      refine or_iff_not_imp_left.2 fun hzg i hiD ↦ ?_
      have h1 := abs_le.1 (hz z hzg i hiD)
      have h2 := abs_le.1 (hi i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine (measure_mono fun z hzG ↦ not_not.1 fun hzg ↦ ?_).trans hg
      have h1 := abs_le.1 (hz z hzg i hi)
      have h2 := abs_le.1 (hzG i hi)
      exact absurd (abs_le.2 ⟨by linarith, by linarith⟩) hi'.not_ge

/-- **The rounds of the tests** are negligible: the sizes of the test samples are polynomial in the
number of blocks, and the lengths of the blocks grow geometrically. -/
lemma exists_sum_test_le {α : Type*} [Fintype α] [Nonempty α] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ} (hb : 2 ≤ b) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ → α → ℕ), (∀ n, ∑ k, m n k = n) → ∀ T : ℕ, 1 ≤ T →
      ∑ n ∈ range T, (if ∑ k, ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l) < T then
        M * ((n : ℝ) + 1) ^ 16 else 0) ≤ ε * √T + C := by
  have hδ0 := hδ.1
  have hK : 0 < Fintype.card α := Fintype.card_pos
  set p : ℝ := (1 + δ) ^ (((4 * Fintype.card α : ℕ) : ℝ)⁻¹)
  have hpK : p ^ (4 * Fintype.card α) = 1 + δ := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hp1 : 1 < p := Real.one_lt_rpow (by linarith) (by positivity)
  clear_value p
  have hq : ‖p⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp1
  have hu : Summable fun n : ℕ ↦ M * ((n : ℝ) + 1) ^ 16 * p⁻¹ ^ n := by
    refine (((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 16 * p⁻¹ ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 16 hq)).mul_left (M * p)).congr fun n ↦ ?_
    push_cast
    rw [pow_succ p⁻¹ n]
    field_simp
  set U := ∑' n : ℕ, M * ((n : ℝ) + 1) ^ 16 * p⁻¹ ^ n
  refine ⟨U ^ 2 / (4 * ε), by positivity, fun m hm T hT ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx : √√(T : ℝ) ^ 2 = √T := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hterm : ∀ n, (if ∑ k, ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l) < T then
      M * ((n : ℝ) + 1) ^ 16 else 0) ≤ M * ((n : ℝ) + 1) ^ 16 * p⁻¹ ^ n * √√T := fun n ↦ by
    split_ifs with h
    · have h1 : ∀ k, (1 + δ) ^ m n k ≤ (T : ℝ) := fun k ↦ by
        rcases hi : m n k with _ | i
        · simpa using hT1
        · have h2 : blockLevel δ b (i + 1) ≤ T := by
            rw [← sum_blockSize, ← hi]
            refine le_trans ?_ h.le
            exact (sum_le_sum fun l _ ↦ Nat.le_add_right _ _).trans
              (single_le_sum (f := fun k ↦ ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l))
                (fun _ _ ↦ Nat.zero_le _) (mem_univ k))
          have h3 : (2 : ℝ) ≤ b := by exact_mod_cast hb
          rw [pow_succ]
          exact ((mul_le_mul_of_nonneg_left (by linarith [hδ.2]) (by positivity)).trans
            (pow_mul_le_blockLevel hδ0 b i)).trans (Nat.cast_le.2 h2)
      have h2 : p ^ n ≤ √√(T : ℝ) := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity)
          (by omega : 4 * Fintype.card α ≠ 0)).1 ?_
        rw [← pow_mul, mul_comm n, pow_mul, hpK, pow_mul, show √√(T : ℝ) ^ 4 = T by
          rw [show 4 = 2 * 2 from rfl, pow_mul, hx, Real.sq_sqrt (Nat.cast_nonneg _)]]
        calc (1 + δ) ^ n = ∏ k, (1 + δ) ^ m n k := by rw [prod_pow_eq_pow_sum, hm]
          _ ≤ ∏ _k : α, (T : ℝ) := by gcongr with k; exact h1 k
          _ = _ := by rw [prod_const, card_univ]
      calc M * ((n : ℝ) + 1) ^ 16 = M * ((n : ℝ) + 1) ^ 16 * p⁻¹ ^ n * p ^ n := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
        _ ≤ _ := by gcongr
    · positivity
  refine (sum_le_sum fun n _ ↦ hterm n).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (hu.sum_le_tsum _ fun _ _ ↦ by positivity)
    (Real.sqrt_nonneg _)).trans ?_
  have h1 : ε * √√T ^ 2 + U ^ 2 / (4 * ε) - U * √√T = (2 * ε * √√T - U) ^ 2 / (4 * ε) := by
    field_simp
    ring
  rw [hx] at h1
  have h2 : 0 ≤ (2 * ε * √√T - U) ^ 2 / (4 * ε) := by positivity
  linarith

/-- **The blocks after an outlier**: their lengths grow at most geometrically, and the probability
that the next test accepts an outlier decreases faster. -/
lemma exists_sum_exp_le {c : ℝ} (hc : 0 < c) (M : ℝ) : ∃ C : ℝ, ∀ N : ℕ,
    ∑ n ∈ range N, M * (6 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤ C := by
  set s := Real.log 6
  have h : Summable fun n : ℕ ↦ |M| * Real.exp ((s + 1) ^ 2 / (4 * c)) * Real.exp (-n) :=
    Real.summable_exp_neg_nat.mul_left _
  refine ⟨_, fun N ↦ (sum_le_sum fun n _ ↦ ?_).trans
    (h.sum_le_tsum (range N) fun _ _ ↦ by positivity)⟩
  have h6 : (6 : ℝ) ^ n = Real.exp (n * s) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [mul_assoc, mul_assoc, h6, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 ?_) (by positivity) (abs_nonneg M)
  have h1 : (s + 1) ^ 2 / (4 * c) + -n - (n * s + -c * (n : ℝ) ^ 2) =
      (2 * c * n - (s + 1)) ^ 2 / (4 * c) := by
    field_simp
    ring
  have h2 : 0 ≤ (2 * c * n - (s + 1)) ^ 2 / (4 * c) := by positivity
  linarith

/-- The lengths of the blocks grow at most geometrically. -/
lemma blockLength_le_pow {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {b : ℕ} (hb : 2 / δ ^ 2 ≤ b)
    (i : ℕ) : (blockLength δ (blockSize δ b i) : ℝ) ≤ 4 * (b * 3 ^ (i + 1)) := by
  have hb1 : 1 ≤ b := by simpa [blockSize_zero] using one_le_blockSize hδ hb 0
  have h : ∀ i, (blockLevel δ b i : ℝ) ≤ b * 3 ^ i := fun i ↦ by
    induction i with
    | zero => simp [blockLevel]
    | succ i ih =>
      have h1 : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have h3 := blockLevel_succ_le hδ.1 hb1 i
      have h4 : δ * blockLevel δ b i ≤ 1 * blockLevel δ b i := by gcongr; exact hδ.2.le
      rw [pow_succ]
      nlinarith
  refine (blockLength_blockSize_le hδ hb i).trans (mul_le_mul (by linarith [hδ.2])
    ((Nat.cast_le.2 (Nat.sub_le _ _)).trans (h (i + 1))) (Nat.cast_nonneg _) (by norm_num))

/-- **The tests along one run**: `q n` is the probability that the test `n` is passed, `B` the sizes
of the blocks and `d` the deviations of their virtual rewards. A test fails after a deviation, or
with the small probability `γ`; the tests are passed after an outlier only with the probability `γ`,
if the size of its block is at most `D`. -/
lemma sum_prod_test_le {q γ : ℕ → ℝ≥0∞} (hq : ∀ n, q n ≤ 1) {B D : ℕ → ℕ} {d : ℕ → ℝ}
    (hpass : ∀ n, (∀ i : Fin (n + 1), d i ≤ (B i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)) → 1 - q n ≤ γ n)
    (hfail : ∀ n, (∃ i : Fin (n + 1), B i ≤ D n ∧ 3 * (B i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d i) →
      q n ≤ γ n) (n : ℕ) :
    ∑ m ∈ range n, (∏ i ∈ range m, q i) * (1 - q m) ≤
        ∑ j ∈ range n, (if (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j then 1 else 0) +
          ∑ m ∈ range n, γ m ∧
      ((∃ j < n, 3 * (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j) → ∏ i ∈ range n, q i ≤ γ (n - 1) +
        ∑ j ∈ range n, (if (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j then
          (if D (n - 1) < B j then 1 else 0) else 0)) := by
  have hw : ∀ m, ∏ i ∈ range m, q i ≤ 1 := fun m ↦ prod_le_one fun i _ ↦ hq i
  constructor
  · by_cases h : ∃ j ∈ range n, (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j
    · have h1 : ∀ m, ∑ m ∈ range m, (∏ i ∈ range m, q i) * (1 - q m) + ∏ i ∈ range m, q i = 1 :=
        fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, prod_range_succ, add_assoc, ← mul_add, tsub_add_cancel_of_le (hq m),
              mul_one, ih]
      obtain ⟨j, hj, hd⟩ := h
      refine (le_self_add.trans_eq (h1 n)).trans (le_trans ?_ le_self_add)
      exact (ite_eq_left hd).ge.trans (single_le_sum (f := fun j ↦
        if (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j then (1 : ℝ≥0∞) else 0) (fun _ _ ↦ zero_le) hj)
    · push Not at h
      refine (sum_le_sum fun m hm ↦ ?_).trans le_add_self
      refine (mul_le_of_le_one_left' (hw m)).trans (hpass m fun i ↦ h i (mem_range.2 ?_))
      have := mem_range.1 hm
      omega
  · rintro ⟨j, hj, hd⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    by_cases hB : B j ≤ D m
    · rw [prod_range_succ]
      exact (mul_le_of_le_one_left' (hw m)).trans ((hfail m ⟨⟨j, hj⟩, hB, hd⟩).trans le_self_add)
    · have hd' : (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j := by
        have : (0 : ℝ) ≤ (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) := by positivity
        linarith
      refine (hw _).trans (le_trans ?_ le_add_self)
      refine le_trans ?_ (single_le_sum (f := fun j ↦ if (B j : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j then
        (if D m < B j then (1 : ℝ≥0∞) else 0) else 0) (fun _ _ ↦ zero_le) (mem_range.2 hj))
      rw [ite_eq_left hd', ite_eq_left (not_le.1 hB)]

section Run

variable {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Q : Measure (OmegaHalfLine α)} [IsProbabilityMeasure Q]
  {σbar δ : ℝ} {b : ℕ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- **The deviation of the block `n` of a run**: its data are fresh, so the tail of its virtual
reward is the one of its law. -/
lemma lintegral_deviation_le {μ : α → ℝ} {φ : ℕ → ℝ≥0∞}
    (hφ : ∀ k i, virtualLaw (ν k) σbar δ (blockSize δ b i) {z | (blockSize δ b i : ℝ) ^
      (1 / 2 + 1 / 16 : ℝ) < |z - blockSize δ b i * μ k|} ≤ φ i) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ ω, (if (blockSize δ b (pullCount' n (IT.hist n ω) (IT.action n ω)) : ℝ) ^
          (1 / 2 + 1 / 16 : ℝ) < |virtualReward σbar δ (blockSize δ b (pullCount' n (IT.hist n ω)
            (IT.action n ω))) (IT.feedback n ω).1 (IT.feedback n ω).2 -
              blockSize δ b (pullCount' n (IT.hist n ω) (IT.action n ω)) * μ (IT.action n ω)|
        then g (pullCount' n (IT.hist n ω) (IT.action n ω)) else 0)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ∫⁻ ω, φ (pullCount' n (IT.hist n ω) (IT.action n ω)) *
        g (pullCount' n (IT.hist n ω) (IT.action n ω))
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) := by
  let F : (ℕ × α) × ((ℕ → ℝ) × ℝ) → ℝ≥0∞ := fun q ↦ if (blockSize δ b q.1.1 : ℝ) ^
      (1 / 2 + 1 / 16 : ℝ) < |virtualReward σbar δ (blockSize δ b q.1.1) q.2.1 q.2.2 -
        blockSize δ b q.1.1 * μ q.1.2| then g q.1.1 else 0
  have hs : ∀ i k, MeasurableSet {x : (ℕ → ℝ) × ℝ | (blockSize δ b i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) <
      |virtualReward σbar δ (blockSize δ b i) x.1 x.2 - blockSize δ b i * μ k|} := fun i k ↦
    measurableSet_lt measurable_const (((measurable_virtualReward σbar δ _).sub_const _).abs)
  have hF : Measurable F := measurable_from_prod_countable_right fun q ↦
    Measurable.ite (hs q.1 q.2) (measurable_const (a := g q.1)) measurable_const
  have hle : ∀ i k, ∫⁻ x, F ((i, k), x) ∂blockLaw (ν k) ≤ φ i * g i := fun i k ↦ by
    have h : (fun x ↦ F ((i, k), x)) = Set.indicator {x : (ℕ → ℝ) × ℝ | (blockSize δ b i : ℝ) ^
        (1 / 2 + 1 / 16 : ℝ) < |virtualReward σbar δ (blockSize δ b i) x.1 x.2 -
          blockSize δ b i * μ k|} fun _ ↦ g i := by
      ext x
      simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h, lintegral_indicator_const (hs i k), mul_comm]
    refine mul_le_mul_left ((Measure.map_apply (measurable_virtualReward σbar δ _)
      (measurableSet_lt (by fun_prop) (by fun_prop))).ge.trans (hφ k i)) _
  have hG : Measurable fun q : ((Hist Unit α ((ℕ → ℝ) × ℝ) n × Unit) × α) × ((ℕ → ℝ) × ℝ) ↦
      F ((pullCount' n q.1.1.1 q.1.2, q.1.2), q.2) := hF.comp
    ((((measurable_uncurry_pullCount' n).comp (measurable_fst.fst.fst.prodMk
      measurable_fst.snd)).prodMk measurable_fst.snd).prodMk measurable_snd)
  have h := ((IT.isAlgEnvSeq_trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit
    (blockKernel ν))).hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral hG
  refine Eq.trans_le ?_ (lintegral_mono fun ω ↦
    hle (pullCount' n (IT.hist n ω) (IT.action n ω)) (IT.action n ω))
  exact h

omit [Fintype α] [Nontrivial α] in
/-- The pulls that count in Lemma `lem:run` are a measurable function of the run. -/
lemma measurable_earlyPulls [Countable α] (μ : α → ℝ) (k : α) (T : ℕ) :
    Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ earlyPulls σbar δ b μ k T H := by
  have h1 : ∀ i : Fin T, Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ runSize δ b H i :=
    fun i ↦ (measurable_of_countable (blockSize δ b)).comp (measurable_blockRank i)
  have h2 : ∀ i : Fin T, Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ runStart δ b H i :=
    fun i ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_of_countable (blockLength δ)).comp (h1 j)
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ (((((h2 i).add
    ((measurable_of_countable (blockLength δ)).comp (h1 i))).min measurable_const)).sub
      ((h2 i).min measurable_const)) measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1
    ((measurableSet_singleton k).preimage (by fun_prop : Measurable fun H : Hist Unit α
      ((ℕ → ℝ) × ℝ) T ↦ (H i).action))) (Measurable.forall fun j ↦ Measurable.imp measurable_const
        (measurableSet_setOfPred.1 ?_)))
  have h3 : Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ (runSize δ b H j : ℝ) :=
    (measurable_of_countable _).comp (h1 j)
  simp only [IsOutlier, not_lt]
  exact measurableSet_le ((measurable_runVirtual σbar δ b j).sub (h3.mul
    ((measurable_of_countable μ).comp (by fun_prop :
      Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ (H j).action)))).abs
        ((h3.pow_const _).const_mul 3)

omit [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The rounds of the blocks that begin before the first outlier, with their costs `c`. -/
lemma sum_early_le (μ : α → ℝ) (c : α → ℝ≥0∞) (T : ℕ) (ω : ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) :
    ∑ n ∈ range T, (open scoped Classical in if ∃ j < n, 3 * (blockSize δ b (pullCount' j
          (IT.hist j ω) (IT.action j ω)) : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < |virtualReward σbar δ
            (blockSize δ b (pullCount' j (IT.hist j ω) (IT.action j ω))) (IT.feedback j ω).1
              (IT.feedback j ω).2 - blockSize δ b (pullCount' j (IT.hist j ω) (IT.action j ω)) *
                μ (IT.action j ω)|
        then 0 else (min (T - ∑ k, ∑ l ∈ range (pullCount' n (IT.hist n ω) k),
          blockLength δ (blockSize δ b l)) (blockLength δ (blockSize δ b (pullCount' n (IT.hist n ω)
            (IT.action n ω)))) : ℕ) * c (IT.action n ω)) ≤
      ∑ k, c k * (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) := by
  classical
  simp only [earlyPulls, Nat.cast_sum, mul_sum]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · exact zero_le
  · refine le_trans ?_ (single_le_sum (fun _ _ ↦ zero_le) (mem_univ (IT.action (i : ℕ) ω)))
    have h1 : ∀ k, pullCount IT.action k i ω = pullCount' (i : ℕ) (IT.hist (i : ℕ) ω) k := fun k ↦
      pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)
    rw [ite_eq_left ⟨rfl, fun j hj hout ↦ h ⟨j, hj, hout⟩⟩, mul_comm, runStart_hist_eq]
    simp only [h1]
    refine mul_le_mul_right (Nat.cast_le.2 ?_) _
    change _ ≤ min (_ + blockLength δ (blockSize δ b (pullCount' (i : ℕ) (IT.hist (i : ℕ) ω)
      (IT.action (i : ℕ) ω)))) T - _
    omega

omit [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A sum over the blocks of a run, of a function of their ranks, is a sum over the arms. -/
lemma sum_rank_le {f : ℕ → ℝ} {C : ℝ} (hf : ∀ N, ∑ i ∈ range N, f i ≤ C) (T : ℕ)
    (ω : ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) :
    ∑ n ∈ range T, f (pullCount' n (IT.hist n ω) (IT.action n ω)) ≤ Fintype.card α * C := by
  have h1 : ∀ n k, pullCount IT.action k n ω = pullCount' n (IT.hist n ω) k := fun n k ↦
    pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)
  have h2 := Incognita.P001.sum_range_lengths_eq (IT.action (𝓞 := Unit) (𝓨 := (ℕ → ℝ) × ℝ)) ω
    (fun _ j ↦ ∑ l ∈ range j, f l) (by simp) T
  simp only [sum_range_succ, add_sub_cancel_left, h1] at h2
  rw [h2]
  exact (sum_le_sum fun k _ ↦ hf _).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])

end Run

/-- **The cost of the learner**: `v` is the cost of the learner with tests, whose runs have first
blocks of size `b`. It is at most the bound of Lemma `lem:run`, plus the cost of the tests, plus `v`
times the probability `C₀ b^{-1/8}` that a test fails. -/
lemma exists_algorithm_le {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a a' σbar σp δ : ℝ} (hσ : 0 < σbar)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ b : ℕ, 2 / δ ^ 2 ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ (alg : Algorithm Unit α ℝ) (C : ℝ), ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
        (∀ k, ν k ∈ subGaussClass a a' σbar σp) → ∀ T : ℕ, 1 ≤ T → ∃ v : ℝ≥0∞, v ≠ ∞ ∧
          ∫⁻ ω, ∑ t ∈ range T, ENNReal.ofReal (Bandits.gap ν (IT.action t ω))
            ∂(trajMeasure alg (Environment.bandit ν)) ≤ v ∧
          v ≤ ENNReal.ofReal ((1 + 3 * δ) * Real.exp (C₀ * (b : ℝ) ^ (-(1 / 8) : ℝ))) *
              (ENNReal.ofReal ((1 + δ) * √(σbar ^ 2 + δ)) * anytimeValue α * ENNReal.ofReal √T) +
            ENNReal.ofReal (ε * √T + C) + ENNReal.ofReal (C₀ * (b : ℝ) ^ (-(1 / 8) : ℝ)) * v := by
  obtain ⟨C₁, hC₁, hrun⟩ := one_run (α := α) (a := a) (b := a') (σp := σp) hσ hδ
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_rpow_blockSize_le hδ.1
  obtain ⟨c₁, hc₁, htail⟩ := virtual_tail (a := a) (b := a') (σp := σp) hσ hδ
  obtain ⟨c₂, hc₂, htest⟩ := exists_test (α := α) a a' σbar σp
  obtain ⟨Q, hQ, hmin⟩ := (value_attained (α := α)).1
  have := hQ.isProbabilityMeasure
  have hδ0 := hδ.1
  set K : ℝ := ((Fintype.card α : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  have hζ : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  set Cζ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hCζ : 0 ≤ Cζ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C₁ + K * (2 / c₁ * Cs) + K * (2 / c₂) * Cζ, by positivity, fun b hb ε hε ↦ ?_⟩
  set C₀ := C₁ + K * (2 / c₁ * Cs) + K * (2 / c₂) * Cζ
  have hb2 : 2 ≤ b := by
    have h : (2 : ℝ) ≤ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hδ.2]
    exact_mod_cast h.trans hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set x : ℝ := (b : ℝ) ^ (-(1 / 8) : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hς : 0 < √(σbar ^ 2 + δ) := Real.sqrt_pos.2 (by positivity)
  set ς := √(σbar ^ 2 + δ)
  -- the sizes of the test samples
  let D : ℕ → ℕ := fun n ↦ (b * (n + 1) ^ 2) ^ 8
  have hD8 : ∀ n, (D n : ℝ) ^ (1 / 8 : ℝ) = b * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    simp only [D]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  let rk : ∀ n, (Fin n → α × ℝ) → α → ℕ := fun n h ↦ pullCount' (𝓞 := Unit) n fun j ↦ ((), h j)
  obtain ⟨G, hG, hGD, hGν⟩ := htest ς (D := D) (fun n ↦ Nat.one_le_pow _ _ (by positivity))
    (B := fun n h i ↦ blockSize δ b (rk i (fun j ↦ h (Fin.castLE i.isLt.le j)) (h i).1))
    fun n i ↦ (measurable_of_countable (blockSize δ b)).comp
      ((measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) (i : ℕ)).comp (f := fun
        h : Fin (n + 1) → α × ℝ ↦ ((fun j ↦ ((), h (Fin.castLE i.isLt.le j)) : Hist Unit α ℝ i),
          (h i).1)) (by fun_prop))
  have hΛ : ∀ i, 1 ≤ blockLength δ (blockSize δ b i) := fun i ↦
    (one_le_blockSize hδ hb i).trans (Nat.le_add_right _ _)
  obtain ⟨alg, halg⟩ := exists_algorithm_tested (fun n ↦ requestKernel Q (blockLevel δ b) n)
    (D := D) hΛ (Z := fun i x ↦ virtualReward σbar δ (blockSize δ b i) x.1 x.2 / ς)
    (fun i ↦ (measurable_virtualReward σbar δ _).div_const _) (fun i x x' g h ↦ by
      have h1 : ∑ j ∈ range (blockSize δ b i), x j = ∑ j ∈ range (blockSize δ b i), x' j :=
        sum_congr rfl fun j hj ↦ h j (Nat.lt_add_right _ (mem_range.1 hj))
      have h2 : pairVariance δ (blockSize δ b i) x = pairVariance δ (blockSize δ b i) x' := by
        unfold pairVariance
        congr 2
        refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.1 hj
        rw [h _ (by unfold blockLength; omega), h _ (by unfold blockLength; omega)]
      simp only [virtualReward, h1, h2]) hG hGD
  set Cg : ℝ := max (a' - a) 0
  have hCg : 0 ≤ Cg := le_max_right _ _
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_sum_test_le (α := α) hδ hb2 (M := K * b ^ 8 * Cg)
    (by positivity) hε
  set c := min c₁ c₂
  obtain ⟨C₃, hC₃⟩ := exists_sum_exp_le (c := c) (lt_min hc₁ hc₂) (24 * b * Cg * K)
  refine ⟨alg, (1 + 3 * δ) * Real.exp (C₀ * x) * (b * (K * Cg)) + C₂ + C₃, fun ν _ hν T hT ↦ ?_⟩
  let μ : α → ℝ := fun k ↦ ∫ y, y ∂ν k
  have hgap : ∀ k, Bandits.gap ν k ≤ Cg := fun k ↦
    (sub_le_sub (ciSup_le fun i ↦ (hν i).2.1.2) (hν k).2.1.1).trans (le_max_left _ _)
  obtain ⟨V, hVm, hVmono, hV0, hVC, hV, hVT⟩ := halg ν (fun k ↦ ENNReal.ofReal (Bandits.gap ν k))
    (ENNReal.ofReal Cg) fun k ↦ ENNReal.ofReal_le_ofReal (hgap k)
  set P := trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν)) with hP
  let red : ∀ n, Hist Unit α ((ℕ → ℝ) × ℝ) n → Fin n → α × ℝ := fun _ H i ↦
    ((H i).action, runVirtual σbar δ b H i / ς)
  have h0 : ∀ f : α → ℝ≥0∞, ∫⁻ ω, f (IT.action 0 ω) ∂P =
      ∫⁻ k, f k ∂requestKernel Q (blockLevel δ b) 0 default := fun f ↦ by
    have h := ((IT.isAlgEnvSeq_trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit
      (blockKernel ν))).hasCondDistrib_action 0).lintegral_comp_prodMk_eq_lintegral_lintegral
        (g := fun q ↦ f q.2) ((measurable_of_finite f).comp measurable_snd)
    refine h.trans ((lintegral_congr fun ω ↦ ?_).trans (by
      rw [lintegral_const, measure_univ, mul_one]))
    exact congrArg (fun y ↦ ∫⁻ k, f k ∂requestKernel Q (blockLevel δ b) 0 y) (Subsingleton.elim _ _)
  have H := lintegral_start_le (P := P) (ρ := Measure.infinitePi fun p : α × ℕ ↦ ν p.1) hΛ
    (Z := fun i x ↦ virtualReward σbar δ (blockSize δ b i) x.1 x.2 / ς) hG
    (c := fun k ↦ ENNReal.ofReal (Bandits.gap ν k))
    (E := fun n ↦ Fintype.card α * D n * ENNReal.ofReal Cg) (X := fun n ω ↦ red n (IT.hist n ω))
    (fun n ↦ (measurable_reduced σbar δ b n).comp (IT.measurable_hist n)) (A := IT.action)
    IT.measurable_action (fun _ _ ↦ rfl) h0 rfl (fun n F hF ↦ lintegral_reduced_succ rfl n hF)
    hVm hVmono hV0 hV rfl rfl T
  -- the ranks, the deviations and the probabilities of the tests, along the run
  let R : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℕ := fun j ω ↦
    pullCount' j (IT.hist j ω) (IT.action j ω)
  let d : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ := fun j ω ↦
    |virtualReward σbar δ (blockSize δ b (R j ω)) (IT.feedback j ω).1 (IT.feedback j ω).2 -
      blockSize δ b (R j ω) * μ (IT.action j ω)|
  let φ : ℕ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (2 * Real.exp (-c₁ * (blockSize δ b i : ℝ) ^ (1 / 8 : ℝ)))
  let γ : ℕ → ℝ≥0∞ := fun n ↦
    Fintype.card α * ENNReal.ofReal (2 * Real.exp (-c₂ * (D n : ℝ) ^ (1 / 8 : ℝ)))
  have hdev : ∀ n ω (i : Fin (n + 1)), |ς * (red (n + 1) (IT.hist (n + 1) ω) i).2 -
      blockSize δ b (rk i (fun j ↦ red (n + 1) (IT.hist (n + 1) ω) (Fin.castLE i.isLt.le j))
        (red (n + 1) (IT.hist (n + 1) ω) i).1) * μ (red (n + 1) (IT.hist (n + 1) ω) i).1| =
      d i ω := fun n ω i ↦ by
    have h : ς * (red (n + 1) (IT.hist (n + 1) ω) i).2 =
        runVirtual σbar δ b (IT.hist (n + 1) ω) i :=
      mul_div_cancel₀ _ hς.ne'
    rw [h]
    rfl
  have hpath := fun ω ↦ sum_prod_test_le (q := fun n ↦ (Measure.infinitePi fun p : α × ℕ ↦ ν p.1)
    {z | (red (n + 1) (IT.hist (n + 1) ω), z) ∈ G n}) (γ := γ) (fun n ↦ prob_le_one)
    (B := fun j ↦ blockSize δ b (R j ω)) (D := D) (d := fun j ↦ d j ω)
    (fun n h ↦ (hGν ν hν n _).1 fun i ↦ (hdev n ω i).trans_le (h i))
    fun n ⟨i, h1, h2⟩ ↦ (hGν ν hν n _).2 ⟨i, h1, h2.trans_eq (hdev n ω i).symm⟩
  have hdφ := fun j g ↦ lintegral_deviation_le (Q := Q) (σbar := σbar) (δ := δ) (b := b) (ν := ν)
    (μ := μ) (φ := φ) (fun k i ↦ htail (ν k) (hν k) _ (one_le_blockSize hδ hb i)) j g
  have hR : ∀ j, Measurable (R j) := fun j ↦
    (measurable_uncurry_pullCount' j).comp ((IT.measurable_hist j).prodMk (IT.measurable_action j))
  have hBR : ∀ j, Measurable fun ω ↦ (blockSize δ b (R j ω) : ℝ) := fun j ↦
    (measurable_of_countable fun i ↦ (blockSize δ b i : ℝ)).comp (hR j)
  have hd : ∀ j, MeasurableSet {ω | (blockSize δ b (R j ω) : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j ω} :=
    fun j ↦ measurableSet_lt ((hBR j).pow_const _) (((measurable_runVirtual σbar δ b
      (Fin.last j)).comp (IT.measurable_hist (j + 1))).sub ((hBR j).mul
        ((measurable_of_countable μ).comp (IT.measurable_action j)))).abs
  have hexp : ∀ y : ℝ, 0 < y → Real.exp (-y) ≤ y⁻¹ := fun y hy ↦ by
    rw [Real.exp_neg]
    exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])
  refine ⟨_, ?_, hVT T, H.trans (add_le_add ?_ (mul_le_mul_left ?_ _))⟩
  · refine ((lintegral_mono fun k ↦ hVC T 0 default k).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top T) ENNReal.ofReal_lt_top
  · -- the cost of the blocks and of the tests
    let θ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.exp (-c * (n : ℝ) ^ 2))
    let L : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 * (b * 3 ^ (n + 1))) * ENNReal.ofReal Cg
    let o : ℕ → ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞ := fun n j ω ↦
      if (blockSize δ b (R j ω) : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < d j ω then
        (if D (n - 1) < blockSize δ b (R j ω) then 1 else 0) else 0
    have hθ : ∀ n (y c' : ℝ), c ≤ c' → (D (n - 1) : ℝ) ^ (1 / 8 : ℝ) ≤ y →
        ENNReal.ofReal (2 * Real.exp (-c' * y)) ≤ θ n := fun n y c' hc hy ↦ by
      have h1 : (n : ℝ) ^ 2 ≤ (D (n - 1) : ℝ) ^ (1 / 8 : ℝ) := by
        rw [hD8]
        have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
        rcases n with _ | n
        · rw [Nat.cast_zero, zero_pow two_ne_zero]
          positivity
        · rw [Nat.add_sub_cancel, Nat.cast_succ]
          exact le_mul_of_one_le_left (by positivity) hb1
      have h2 : c * (n : ℝ) ^ 2 ≤ c' * y :=
        mul_le_mul hc (h1.trans hy) (by positivity) ((lt_min hc₁ hc₂).le.trans hc)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
      linarith
    have ho : ∀ n j, ∫⁻ ω, o n j ω ∂P ≤ θ n := fun n j ↦ by
      refine (hdφ j fun i ↦ if D (n - 1) < blockSize δ b i then 1 else 0).trans
        ((lintegral_mono fun ω ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
      split_ifs with h
      · rw [mul_one]
        exact hθ n _ c₁ (min_le_left _ _)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 h.le) (by norm_num))
      · rw [mul_zero]
        exact zero_le
    have hom : ∀ n j, Measurable (o n j) := fun n j ↦ Measurable.ite (hd j)
      ((measurable_of_countable fun i ↦ if D (n - 1) < blockSize δ b i then (1 : ℝ≥0∞) else 0).comp
        (hR j)) measurable_const
    have hκ : ∀ n ω, R n ω ≤ n := fun n ω ↦ (card_filter_le _ _).trans_eq (by simp)
    refine (lintegral_mono (g := fun ω ↦ ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
        (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) + (ENNReal.ofReal (ε * √T + C₂) +
          ∑ n ∈ range T, L n * (γ (n - 1) + ∑ j ∈ range n, o n j ω))) fun ω ↦ ?_).trans ?_
    · refine le_trans ?_ (add_le_add (sum_early_le (σbar := σbar) (δ := δ) (b := b) μ
        (fun k ↦ ENNReal.ofReal (Bandits.gap ν k)) T ω) (add_le_add_left (le_trans (le_of_eq
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by split_ifs <;> positivity).symm)
            (ENNReal.ofReal_le_ofReal (hC₂' (fun n k ↦ rk n (red n (IT.hist n ω)) k)
              (fun n ↦ sum_pullCount'_eq n _) T hT))) _))
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun n _ ↦ ?_
      have hw := prod_le_one (s := range n) fun i _ ↦ prob_le_one
        (μ := Measure.infinitePi fun p : α × ℕ ↦ ν p.1)
        (s := {z | (red (i + 1) (IT.hist (i + 1) ω), z) ∈ G i})
      rw [mul_add, add_left_comm, add_comm]
      refine add_le_add ((mul_le_of_le_one_left' hw).trans (le_of_eq ?_)) ?_
      · split_ifs
        · simp only [D]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
            (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring
        · exact ENNReal.ofReal_zero.symm
      · split_ifs with h
        · rw [zero_add, mul_comm]
          refine mul_le_mul ?_ ((hpath ω n).2 h) zero_le zero_le
          refine mul_le_mul ?_ (ENNReal.ofReal_le_ofReal (hgap _)) zero_le zero_le
          refine (Nat.cast_le.2 (min_le_right _ _)).trans ?_
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ((blockLength_le_pow hδ hb _).trans ?_)
          have := hκ n ω
          gcongr
          · norm_num
          · exact this
        · exact (mul_le_of_le_one_left' hw).trans le_self_add
    have hem : ∀ k, Measurable fun ω ↦ (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) := fun k ↦
      (measurable_of_countable _).comp ((measurable_earlyPulls μ k T).comp (IT.measurable_hist T))
    have hLm : ∀ n, Measurable fun ω ↦ γ (n - 1) + ∑ j ∈ range n, o n j ω := fun n ↦
      measurable_const.add (Finset.measurable_sum _ fun j _ ↦ hom n j)
    have hrun' := hrun b hb 0 Q hQ hmin ν hν T hT
    simp only [pow_zero, one_mul] at hrun'
    rw [lintegral_add_left (Finset.measurable_sum _ fun k _ ↦ (hem k).const_mul _),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun k _ ↦ (hem k).const_mul _, lintegral_finsetSum _ fun n _ ↦
        (hLm n).const_mul _]
    simp only [lintegral_const_mul _ (hem _)]
    -- the blocks after an outlier
    have hLs : ∑ n ∈ range T, ∫⁻ ω, L n * (γ (n - 1) + ∑ j ∈ range n, o n j ω) ∂P ≤
        ENNReal.ofReal C₃ := by
      refine le_trans (sum_le_sum fun n _ ↦ ?_) ((ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by
        positivity).ge.trans (ENNReal.ofReal_le_ofReal (hC₃ T)))
      rw [lintegral_const_mul _ (hLm n), lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_finsetSum _ fun j _ ↦ hom n j]
      refine (mul_le_mul_right (add_le_add
        (mul_le_mul_right (hθ n _ c₂ (min_le_right _ _) le_rfl) _) ((sum_le_sum fun j _ ↦
          ho n j).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))) _).trans ?_
      simp only [L, θ]
      rw [← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((Fintype.card α + n : ℕ) : ℝ) ≤ K * 2 ^ n := by
        have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        push_cast
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc _ ≤ 4 * (b * 3 ^ (n + 1)) * Cg * (K * 2 ^ n * (2 * Real.exp (-c * (n : ℝ) ^ 2))) := by
            gcongr
        _ = _ := by
            rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, pow_succ]
            ring
    have hC₃0 : 0 ≤ C₃ := by simpa using hC₃ 0
    refine (add_le_add hrun' (add_le_add_right hLs _)).trans ?_
    rw [mul_add, add_assoc, ← ENNReal.ofReal_add (by positivity) hC₃0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity)
        (mul_nonneg hb0.le (sum_nonneg fun k _ ↦ Bandits.gap_nonneg))) (by positivity)]
    have hC : C₁ ≤ C₀ := by
      have : 0 ≤ K * (2 / c₁ * Cs) + K * (2 / c₂) * Cζ := by positivity
      simp only [C₀]
      linarith
    have hκ' : (1 + 3 * δ) * Real.exp (C₁ * x) ≤ (1 + 3 * δ) * Real.exp (C₀ * x) := by gcongr
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hκ') _)
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ∑ k, Bandits.gap ν k ≤ K * Cg :=
      (sum_le_sum fun k _ ↦ hgap k).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    have h2 := mul_le_mul hκ' (mul_le_mul_of_nonneg_left h1 hb0.le) (mul_nonneg hb0.le
      (sum_nonneg fun k _ ↦ Bandits.gap_nonneg)) (by positivity)
    linarith
  · -- the probability that a test fails
    have hφs : ∀ N, ∑ i ∈ range N, 2 * Real.exp (-c₁ * (blockSize δ b i : ℝ) ^ (1 / 8 : ℝ)) ≤
        2 / c₁ * (Cs * x) := fun N ↦ by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum b (by omega) N) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hB : (0 : ℝ) < blockSize δ b i := by exact_mod_cast one_le_blockSize hδ hb i
      have h := hexp (c₁ * (blockSize δ b i : ℝ) ^ (1 / 8 : ℝ)) (by positivity)
      rw [Real.rpow_neg hB.le, neg_mul]
      refine (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq ?_
      field_simp
    have hγs : ∑ n ∈ range T, γ n ≤ ENNReal.ofReal (K * (2 / c₂) * Cζ * x) := by
      have h1 : ∀ n, γ n ≤ ENNReal.ofReal (K * (2 / c₂) * x * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        fun n ↦ by
          have h2 : (b : ℝ)⁻¹ ≤ x := by
            rw [hx, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b))
              (by norm_num)
          have h3 := hexp (c₂ * (b * ((n : ℝ) + 1) ^ 2)) (by positivity)
          simp only [γ, hD8]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), neg_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc K * (2 * Real.exp (-(c₂ * (b * ((n : ℝ) + 1) ^ 2))))
              ≤ K * (2 * (c₂ * (b * ((n : ℝ) + 1) ^ 2))⁻¹) := by gcongr
            _ = K * (2 / c₂) * (b : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
              push_cast
              field_simp
            _ ≤ _ := by gcongr
      refine (sum_le_sum fun n _ ↦ h1 n).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← mul_sum]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (hζ.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring))
    refine (lintegral_mono fun ω ↦ (hpath ω T).1).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun j _ ↦ Measurable.ite (hd j) measurable_const measurable_const]
    refine (add_le_add (sum_le_sum fun j _ ↦ hdφ j fun _ ↦ 1) hγs).trans ?_
    rw [← lintegral_finsetSum (f := fun j ω ↦ φ (pullCount' j (IT.hist j ω) (IT.action j ω)) * 1) _
      fun j _ ↦ (((measurable_of_countable φ).comp (hR j)).mul_const 1)]
    refine (add_le_add_left ((lintegral_mono fun ω ↦ ?_).trans_eq (by
      rw [lintegral_const, measure_univ, mul_one])) _).trans (b := ENNReal.ofReal (K * (2 / c₁ *
        (Cs * x))) + _) ?_
    · simp only [mul_one, φ]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal (sum_rank_le hφs T ω)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ C₁ * x := by positivity
      simp only [C₀]
      linarith

/-- [INC-P017, Theorem `thm:attain`, first claim `eq:attain`] For every `ε > 0` there are an anytime
policy and a constant `B` such that its regret is at most `(σ̄ W_K + ε) √T + B` for all `T ≥ 1`: the
type of the frozen statement `Incognita.Statements.P017.attain_upper`. -/
theorem attain_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {a b σbar σp : ℝ} (hσ : 0 < σbar)
    (hC : C ⊆ Incognita.StochasticBandits.subGaussClass a b σbar σp) {ε : ℝ} (hε : 0 < ε) :
    ∃ (alg : Learning.Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
      Incognita.StochasticBandits.worstCaseRegret alg
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α +
          ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) + ENNReal.ofReal B := by
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  obtain rfl : ‹DecidableEq α› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hWtop : anytimeValue α ≠ ∞ :=
    ((value_bounds (α := α)).2.2.1.trans_lt (value_bounds (α := α)).2.2.2.1).ne
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ anytimeValue α = ENNReal.ofReal w :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hWtop).symm⟩
  -- the choice of `δ`
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      (1 + 3 * δ) * ((1 + δ) * √(σbar ^ 2 + δ) * w) < σbar * w + ε / 3 := by
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ (1 + 3 * δ) * ((1 + δ) * √(σbar ^ 2 + δ) * w))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σbar * w)) := by
      have h : Continuous fun δ : ℝ ↦ (1 + 3 * δ) * ((1 + δ) * √(σbar ^ 2 + δ) * w) := by fun_prop
      simpa [Real.sqrt_sq hσ.le] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_lt_const (by linarith : σbar * w < σbar * w + ε / 3)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨C₀, hC₀, halg⟩ := exists_algorithm_le (α := α) (a := a) (a' := b) (σp := σp) hσ hδ
  set κ := (1 + 3 * δ) * ((1 + δ) * √(σbar ^ 2 + δ) * w)
  -- the choice of the size of the first blocks
  obtain ⟨m, hm, hm2, hmε⟩ : ∃ m : ℕ, 2 / δ ^ 2 ≤ m ∧ C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ) < 1 / 2 ∧
      (Real.exp (C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ)) * κ + ε / 3) /
        (1 - C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ)) < σbar * w + ε := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul C₀
    have h2 : Filter.Tendsto (fun y : ℝ ↦ (Real.exp y * κ + ε / 3) / (1 - y)) (nhds 0)
        (nhds (κ + ε / 3)) := by
      have h : ContinuousAt (fun y : ℝ ↦ (Real.exp y * κ + ε / 3) / (1 - y)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa using h.tendsto
    obtain ⟨m, h3, h4, h5⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / δ ^ 2)).and
      ((h1.eventually_lt_const one_half_pos).and ((h2.comp h1).eventually_lt_const
        (by linarith : κ + ε / 3 < σbar * w + ε)))).exists
    exact ⟨m, h3, h4, h5⟩
  obtain ⟨alg, B, hB⟩ := halg m hm (ε / 3) (by positivity)
  set y := C₀ * (m : ℝ) ^ (-(1 / 8) : ℝ)
  have hy : 0 ≤ y := by positivity
  refine ⟨alg, 2 * |B|, fun T hT ↦ worstCaseRegret_le_iff.2 fun ν hν _ ↦ ?_⟩
  obtain ⟨v, hv, hcost, hle⟩ := hB ν (fun k ↦ hC (hν k)) T hT
  have hreg : ENNReal.ofReal (∫ ω, Bandits.regret ν IT.action T ω
      ∂(trajMeasure alg (Environment.bandit ν))) ≤ v := by
    rw [ofReal_integral_regret_eq_lintegral]
    refine (lintegral_congr fun ω ↦ ?_).trans_le hcost
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Bandits.gap_nonneg]
    exact Fin.sum_univ_eq_sum_range (fun t ↦ ENNReal.ofReal (Bandits.gap ν (IT.action t ω))) T
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ v = ENNReal.ofReal u :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hv).symm⟩
  have hδ0 := hδ.1
  have hκ : 0 ≤ κ := by positivity
  have hT0 := Real.sqrt_nonneg (T : ℝ)
  -- the inequality in real numbers
  have hu : u ≤ (Real.exp y * κ + ε / 3) * √T + |B| + y * u := by
    have h1 : ENNReal.ofReal (ε / 3 * √T + B) ≤ ENNReal.ofReal (ε / 3 * √T + |B|) :=
      ENNReal.ofReal_le_ofReal (by linarith [le_abs_self B])
    have h2 := hle.trans (add_le_add_left (add_le_add_right h1 _) _)
    rw [hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hy,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans_eq ?_
    simp only [κ]
    ring
  refine hreg.trans ?_
  rw [hw, ← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_add (by positivity) hε.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 < 1 - y := by linarith
  have h2 := mul_le_mul_of_nonneg_right ((div_lt_iff₀ h1).1 hmε).le hT0
  have h3 : |B| ≤ 2 * |B| * (1 - y) := by nlinarith [abs_nonneg B]
  refine le_of_mul_le_mul_right (?_ : u * (1 - y) ≤ _ * (1 - y)) h1
  nlinarith

/-- [INC-P017, Theorem `thm:main`(ii)] The anytime upper bound for a regular class: the type of the
frozen statement `Incognita.Statements.P017.main_upper`. -/
theorem main_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (alg : Learning.Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
      Incognita.StochasticBandits.worstCaseRegret alg
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α +
          ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) + ENNReal.ofReal B := by
  obtain ⟨⟨hσ, a, b, σp, -, -, h⟩, -⟩ := hC
  exact attain_upper hσ h hε

/-- [INC-P017, Theorem `thm:attain`, second claim `eq:exact`] The best anytime constant of a regular
class is `σ̄ W_K`: the type of the frozen statement `Incognita.Statements.P017.attain_exact`. -/
theorem attain_exact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) :
    ⨅ alg : Learning.Algorithm Unit α ℝ, Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop =
      ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_iInf fun alg ↦ main_lower hC.2 alg)
  obtain ⟨alg, B, h⟩ := main_upper (α := α) hC (NNReal.coe_pos.2 hε)
  refine (iInf_le _ alg).trans ?_
  rw [ENNReal.ofReal_coe_nnreal] at h
  have h1 : Filter.Tendsto (fun T : ℕ ↦ ENNReal.ofReal σbar * anytimeValue α + ε +
      ENNReal.ofReal (B / √T)) Filter.atTop (nhds (ENNReal.ofReal σbar * anytimeValue α + ε)) := by
    have h2 : Filter.Tendsto (fun T : ℕ ↦ B / √(T : ℝ)) Filter.atTop (nhds 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop B
    simpa using (tendsto_const_nhds (x := ENNReal.ofReal σbar * anytimeValue α + (ε : ℝ≥0∞))).add
      (ENNReal.tendsto_ofReal h2)
  rw [← h1.limsup_eq]
  refine Filter.limsup_le_limsup (Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
  have hT0 : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  rw [ENNReal.ofReal_div_of_pos hT0, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hT0).ne'
    ENNReal.ofReal_ne_top, add_mul, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hT0).ne'
      ENNReal.ofReal_ne_top]
  exact h T hT

end Incognita.Exploration.P017
