/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LowerWindow
public import Incognita.P017.OneRun
public import Incognita.P017.RestartedRuns
public import Incognita.P017.ValueAttained
public import Incognita.P017.VirtualReward
public import Incognita.StochasticBandits.RandomizedMinimax

/-! # P017, `thm:attain` and `thm:main`(ii): the anytime upper bound

The learner is that of `exists_algorithm_restart`, for the run `blockFollowTheGame` of Lemma
`lem:run`. The test after the block `n` takes `D_n = (b (n + 1)²)⁸` fresh samples of each arm (`b`
is the size of the first blocks), and refuses a past block of size `B ≤ D_n` whose virtual reward is
at distance more than `2 B^{1/2 + 1/16}` from `B` times the mean of the samples of its arm.

* `attain_upper` [INC-P017, Theorem `thm:attain`, first claim].
* `main_upper` [INC-P017, Theorem `thm:main`(ii)].
* `attain_exact` [INC-P017, Theorem `thm:attain`, second claim]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- **The test** [INC-P017, Definition `def:blockpolicy`]: a test of `D` samples of each arm accepts
the virtual rewards at distance `B^{1/2 + 1/16}` from their means, and refuses an outlier, if the
sizes are `B ≤ D`, up to the probability `2 K exp(-c D^{1/8})`. The virtual reward of the block `i`
is `ς (v i).2`, its arm is `(v i).1` and its size is `B i v`. -/
lemma exists_test {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b σbar σp : ℝ) : ∃ (e : ℕ → α) (c : ℝ), 0 < c ∧
      ∀ (ς : ℝ) {D : ℕ → ℕ}, (∀ n, 1 ≤ D n) → ∀ {B : ℕ → (ℕ → α × ℝ) → ℕ}, (∀ i, Measurable (B i)) →
      ∃ G : ℕ → Set ((ℕ → α × ℝ) × (ℕ → ℝ)), (∀ n, MeasurableSet (G n)) ∧
        (∀ n v z z', (∀ i < Fintype.card α * D n, z i = z' i) → ((v, z) ∈ G n ↔ (v, z') ∈ G n)) ∧
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], (∀ k, ν k ∈ subGaussClass a b σbar σp) → ∀ n v,
          ((∀ i ≤ n, |ς * (v i).2 - B i v * ∫ x, x ∂ν (v i).1| ≤
              (B i v : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)) →
            1 - (Measure.infinitePi fun i ↦ ν (e i)) {z | (v, z) ∈ G n} ≤
              ENNReal.ofReal (Fintype.card α * (2 * Real.exp (-c * (D n : ℝ) ^ (1 / 8 : ℝ))))) ∧
          ((∃ i ≤ n, B i v ≤ D n ∧ 3 * (B i v : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) <
              |ς * (v i).2 - B i v * ∫ x, x ∂ν (v i).1|) →
            (Measure.infinitePi fun i ↦ ν (e i)) {z | (v, z) ∈ G n} ≤
              ENNReal.ofReal (Fintype.card α * (2 * Real.exp (-c * (D n : ℝ) ^ (1 / 8 : ℝ))))) := by
  set K := Fintype.card α
  have : NeZero K := ⟨Fintype.card_ne_zero⟩
  -- the round `s k l` of a test takes the sample `l` of the arm `k`
  let s : α → ℕ → ℕ := fun k l ↦ (Nat.divModEquiv K).symm (l, Fintype.equivFin α k)
  have hs : ∀ k l D, l < D → s k l < K * D := fun k l D hl ↦ by
    simp only [s, Nat.divModEquiv, Equiv.coe_fn_symm_mk]
    nlinarith [(Fintype.equivFin α k).isLt]
  let e : ℕ → α := fun i ↦ (Fintype.equivFin α).symm (Nat.divModEquiv K i).2
  have he : ∀ k l, e (s k l) = k := fun k l ↦ (congrArg (fun p ↦ (Fintype.equivFin α).symm p.2)
    (Equiv.apply_symm_apply (Nat.divModEquiv K) _)).trans (Equiv.symm_apply_apply _ _)
  refine ⟨e, (2 * (σp ^ 2 + 1))⁻¹, by positivity, fun ς D hD B hB ↦ ⟨fun n ↦ {p | ∀ i ≤ n,
    B i p.1 ≤ D n → |ς * (p.1 i).2 - B i p.1 * ((∑ l ∈ range (D n), p.2 (s (p.1 i).1 l)) / D n)|
      ≤ 2 * (B i p.1 : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)}, fun n ↦ ?_, fun n v z z' hz ↦ ?_,
    fun ν _ hν n v ↦ ?_⟩⟩
  · have h1 : ∀ i, Measurable fun p : (ℕ → α × ℝ) × (ℕ → ℝ) ↦
        ∑ l ∈ range (D n), p.2 (s (p.1 i).1 l) := fun i ↦ Finset.measurable_sum _ fun l _ ↦
      (measurable_from_prod_countable_right (f := fun q : α × (ℕ → ℝ) ↦ q.2 (s q.1 l))
        fun k ↦ measurable_pi_apply (s k l)).comp (f := fun p : (ℕ → α × ℝ) × (ℕ → ℝ) ↦
          ((p.1 i).1, p.2)) (by fun_prop)
    have h3 : ∀ i, Measurable fun p : (ℕ → α × ℝ) × (ℕ → ℝ) ↦ B i p.1 := by fun_prop
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ .imp (measurableSet_le (h3 i) measurable_const)
      (measurableSet_le (by fun_prop) (by fun_prop))
  · have h1 : ∀ k, ∑ l ∈ range (D n), z (s k l) = ∑ l ∈ range (D n), z' (s k l) := fun k ↦
      sum_congr rfl fun l hl ↦ hz _ (hs k l _ (mem_range.1 hl))
    simp only [Set.mem_ofPred_eq, h1]
  set ρ := Measure.infinitePi fun i ↦ ν (e i)
  set μ : α → ℝ := fun k ↦ ∫ x, x ∂ν k
  have hD0 : (0 : ℝ) < D n := by exact_mod_cast hD n
  let g : Set (ℕ → ℝ) := ⋃ k, {z | (D n : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) <
    |∑ l ∈ range (D n), (z (s k l) - μ k)|}
  -- the probability that the mean of a sample is far from the mean of the arm
  have hg : ρ g ≤ ENNReal.ofReal (K * (2 * Real.exp (-(2 * (σp ^ 2 + 1))⁻¹ *
      (D n : ℝ) ^ (1 / 8 : ℝ)))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul]))
    have h1 : ∀ l ∈ range (D n), HasSubgaussianMGF (fun z : ℕ → ℝ ↦ z (s k l) - μ k)
        ((σp ^ 2).toNNReal + 1) ρ := fun l _ ↦ by
      refine HasSubgaussianMGF.of_map (X := fun x ↦ x - μ k) (Y := fun z : ℕ → ℝ ↦ z (s k l))
        (measurable_pi_apply _).aemeasurable ?_
      rw [Measure.infinitePi_map_eval (fun i ↦ ν (e i)) (s k l), he]
      exact (hν k).2.2.2.mono le_self_add
    have h2 := LMLExplore.measureReal_le_abs_sum_le_of_iIndepFun (((iIndepFun_infinitePi
      (P := fun i ↦ ν (e i)) (X := fun i x ↦ x - μ (e i)) fun _ ↦ by fun_prop).precomp
        (g := s k) fun l l' h ↦ congrArg Prod.fst ((Nat.divModEquiv K).symm.injective h)).congr
          fun l ↦ .of_forall fun z ↦ by rw [he]) h1 (Real.rpow_nonneg hD0.le (1 / 2 + 1 / 16))
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun _ hz ↦ (Set.mem_ofPred.1 hz).le).trans
      (h2.trans_eq ?_))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, show (1 / 2 + 1 / 16 : ℝ) * (2 : ℕ) =
      1 + 1 / 8 by norm_num, Real.rpow_one_add' hD0.le (by norm_num), sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    congr 2
    field_simp
  -- otherwise the mean of the sample can replace the mean of the arm
  have hz : ∀ z ∉ g, ∀ i, B i v ≤ D n → |B i v * ((∑ l ∈ range (D n), z (s (v i).1 l)) / D n) -
      B i v * μ (v i).1| ≤ (B i v : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) := fun z hz i hi ↦ by
    have h1 : |∑ l ∈ range (D n), (z (s (v i).1 l) - μ (v i).1)| ≤
        (D n : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) := not_lt.1 fun h' ↦ hz (Set.mem_iUnion.2 ⟨_, h'⟩)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
    calc _ = (B i v / D n : ℝ) * |∑ l ∈ range (D n), z (s (v i).1 l) - D n * μ (v i).1| := by
          rw [← abs_of_nonneg (show (0 : ℝ) ≤ B i v / D n by positivity), ← abs_mul]
          congr 1
          field_simp
      _ ≤ (B i v / D n : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) * (D n : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) :=
          mul_le_mul (Real.self_le_rpow_of_le_one (by positivity) (div_le_one_of_le₀
            (Nat.cast_le.2 hi) hD0.le) (by norm_num)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by rw [← Real.mul_rpow (by positivity) hD0.le, div_mul_cancel₀ _ hD0.ne']
  refine ⟨fun hi ↦ ?_, fun ⟨i, hin, hi, hi'⟩ ↦ ?_⟩
  · refine le_trans ?_ hg
    rw [tsub_le_iff_right, ← measure_univ (μ := ρ)]
    refine (measure_mono fun z _ ↦ or_iff_not_imp_left.2 fun hzg i hin hiD ↦ ?_).trans
      (measure_union_le _ _)
    have h1 := abs_le.1 (hz z hzg i hiD)
    exact abs_le.2 (by constructor <;> linarith [(abs_le.1 (hi i hin)).1, (abs_le.1 (hi i hin)).2])
  · refine (measure_mono fun z hzG ↦ not_not.1 fun hzg ↦ hi'.not_ge ?_).trans hg
    have h1 := abs_le.1 (hz z hzg i hi)
    have h2 := abs_le.1 (hzG i hin hi)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The rounds of the tests** are negligible: the sizes of the test samples are polynomial in the
number of blocks, and the lengths of the blocks grow geometrically. -/
lemma exists_sum_test_le {α : Type*} [Fintype α] [Nonempty α] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ} (hb : 2 ≤ b) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ → α → ℕ), (∀ n, ∑ k, m n k = n) → ∀ T : ℕ, 1 ≤ T →
      ∑ n ∈ range T, (if ∑ k, ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l) < T then
        M * ((n : ℝ) + 1) ^ 16 else 0) ≤ ε * √T + C := by
  have hδ0 := hδ.1
  have hK : 0 < Fintype.card α := Fintype.card_pos
  -- the number `n` of blocks satisfies `p ^ n ≤ T ^ (1 / 4)`
  obtain ⟨p, hp1, hpK⟩ : ∃ p : ℝ, 1 < p ∧ p ^ (4 * Fintype.card α) = 1 + δ :=
    ⟨_, Real.one_lt_rpow (by linarith) (by positivity : 0 < ((4 * Fintype.card α : ℕ) : ℝ)⁻¹),
      Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  have hu : Summable fun n : ℕ ↦ M * p * (((n + 1 : ℕ) : ℝ) ^ 16 * p⁻¹ ^ (n + 1)) :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 16 * p⁻¹ ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 16 (by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ hp1))).mul_left (M * p)
  set U := ∑' n : ℕ, M * p * (((n + 1 : ℕ) : ℝ) ^ 16 * p⁻¹ ^ (n + 1))
  refine ⟨U ^ 2 / (4 * ε), by positivity, fun m hm T hT ↦ ?_⟩
  have hx : √√(T : ℝ) ^ 2 = √T := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hterm : ∀ n, (if ∑ k, ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l) < T then
      M * ((n : ℝ) + 1) ^ 16 else 0) ≤ M * p * (((n + 1 : ℕ) : ℝ) ^ 16 * p⁻¹ ^ (n + 1)) * √√T :=
      fun n ↦ by
    split_ifs with h
    swap
    · positivity
    have h1 : ∀ k, (1 + δ) ^ m n k ≤ (T : ℝ) := fun k ↦ by
      rcases hi : m n k with _ | i
      · simpa using hT
      have h2 : blockLevel δ b (i + 1) ≤ T := by
        rw [← sum_blockSize, ← hi]
        exact ((sum_le_sum fun l _ ↦ Nat.le_add_right _ _).trans (single_le_sum (f := fun k ↦
          ∑ l ∈ range (m n k), blockLength δ (blockSize δ b l)) (fun _ _ ↦ Nat.zero_le _)
            (mem_univ k))).trans h.le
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
    calc _ = M * p * (((n + 1 : ℕ) : ℝ) ^ 16 * p⁻¹ ^ (n + 1)) * p ^ n := by
          rw [pow_succ p⁻¹, inv_pow]; push_cast; field_simp
      _ ≤ _ := by gcongr
  refine (sum_le_sum fun n _ ↦ hterm n).trans ?_
  rw [← sum_mul, div_add' _ _ _ (by positivity) |> (add_comm _ _).trans]
  refine (mul_le_mul_of_nonneg_right (hu.sum_le_tsum _ fun _ _ ↦ by positivity)
    (Real.sqrt_nonneg _)).trans ((le_div_iff₀ (by positivity)).2 ?_)
  have h := sq_nonneg (2 * ε * √√T - U)
  rw [sub_sq, mul_pow, hx] at h
  linarith

/-- **The blocks after an outlier**: their lengths grow at most geometrically, and the probability
that the next test accepts an outlier decreases faster. -/
lemma exists_sum_exp_le {c : ℝ} (hc : 0 < c) (M : ℝ) : ∃ C : ℝ, ∀ N : ℕ,
    ∑ n ∈ range N, M * (6 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤ C := by
  set s := Real.log 6
  refine ⟨_, fun N ↦ (sum_le_sum fun n _ ↦ ?_).trans ((Real.summable_exp_neg_nat.mul_left
    (|M| * Real.exp ((s + 1) ^ 2 / (4 * c)))).sum_le_tsum (range N) fun _ _ ↦ by positivity)⟩
  rw [mul_assoc, mul_assoc, ← Real.exp_log (show (0 : ℝ) < 6 by norm_num), ← Real.exp_natCast_mul,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 ?_) (by positivity) (abs_nonneg M)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * c * n - (s + 1))]

/-- The lengths of the blocks grow at most geometrically. -/
lemma blockLength_le_pow {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {b : ℕ} (hb : 2 / δ ^ 2 ≤ b)
    (i : ℕ) : (blockLength δ (blockSize δ b i) : ℝ) ≤ 4 * (b * 3 ^ (i + 1)) := by
  have hb1 : 1 ≤ b := by simpa [blockSize_zero] using one_le_blockSize hδ hb 0
  have h : ∀ i, (blockLevel δ b i : ℝ) ≤ b * 3 ^ i := fun i ↦ by
    induction i with
    | zero => simp [blockLevel]
    | succ i ih =>
      have h1 : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
      have h2 : δ * blockLevel δ b i ≤ 1 * blockLevel δ b i := by gcongr; exact hδ.2.le
      rw [pow_succ]
      nlinarith [blockLevel_succ_le hδ.1 hb1 i, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  exact (blockLength_blockSize_le hδ hb i).trans (mul_le_mul (by linarith [hδ.2])
    ((Nat.cast_le.2 (Nat.sub_le _ _)).trans (h (i + 1))) (Nat.cast_nonneg _) (by norm_num))

/-- **The tests along one run**: `q n` is the probability that the test `n` is passed. A test fails
after a deviation (`dev i`), or with the small probability `γ`; the tests are passed after an
outlier (`out i`) only with the probability `γ`, if its block is small enough (`small n i`). -/
lemma sum_prod_test_le {q γ : ℕ → ℝ≥0∞} (hq : ∀ n, q n ≤ 1) {dev out : ℕ → Prop}
    [DecidablePred dev] {small : ℕ → ℕ → Prop} [∀ n, DecidablePred (small n)]
    (hod : ∀ i, out i → dev i) (hpass : ∀ n, (∀ i ≤ n, ¬ dev i) → 1 - q n ≤ γ n)
    (hfail : ∀ n, (∃ i ≤ n, small n i ∧ out i) → q n ≤ γ n) (n : ℕ) :
    ∑ m ∈ range n, (∏ i ∈ range m, q i) * (1 - q m) ≤
        ∑ j ∈ range n, (if dev j then 1 else 0) + ∑ m ∈ range n, γ m ∧
      ((∃ j < n, out j) → ∏ i ∈ range n, q i ≤ γ (n - 1) +
        ∑ j ∈ range n, if dev j then (if small (n - 1) j then 0 else 1) else 0) := by
  have hw : ∀ m, ∏ i ∈ range m, q i ≤ 1 := fun m ↦ prod_le_one fun i _ ↦ hq i
  constructor
  · by_cases h : ∃ j ∈ range n, dev j
    · have h1 : ∀ m, ∑ m ∈ range m, (∏ i ∈ range m, q i) * (1 - q m) + ∏ i ∈ range m, q i = 1 :=
        fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [sum_range_succ, prod_range_succ, add_assoc, ← mul_add,
              tsub_add_cancel_of_le (hq m), mul_one, ih]
      obtain ⟨j, hj, hd⟩ := h
      refine (le_self_add.trans_eq (h1 n)).trans (le_trans ?_ le_self_add)
      exact (ite_eq_left hd).ge.trans (single_le_sum (f := fun j ↦
        if dev j then (1 : ℝ≥0∞) else 0) (fun _ _ ↦ zero_le) hj)
    · push Not at h
      exact (sum_le_sum fun m hm ↦ (mul_le_of_le_one_left' (hw m)).trans (hpass m fun i hi ↦
        h i (mem_range.2 (hi.trans_lt (mem_range.1 hm))))).trans le_add_self
  · rintro ⟨j, hj, hd⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    by_cases hB : small m j
    · rw [prod_range_succ]
      exact (mul_le_of_le_one_left' (hw m)).trans
        ((hfail m ⟨j, by omega, hB, hd⟩).trans le_self_add)
    · refine (hw _).trans (le_trans ?_ le_add_self)
      refine le_trans ?_ (single_le_sum (f := fun j ↦ if dev j then
        (if small m j then (0 : ℝ≥0∞) else 1) else 0) (fun _ _ ↦ zero_le) (mem_range.2 hj))
      rw [ite_eq_left (hod j hd), ite_eq_right hB]

/-- The pulls that count in Lemma `lem:run` are a measurable function of the run. -/
lemma measurable_earlyPulls {α : Type*} [Countable α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (σbar δ : ℝ) (b : ℕ) (μ : α → ℝ) (k : α) (T : ℕ) :
    Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ earlyPulls σbar δ b μ k T H := by
  have h1 : ∀ {M : Type} [MeasurableSpace M] (f : ℕ → M) (i : Fin T), Measurable
      fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ f (runSize δ b H i) := fun f i ↦
    (measurable_of_countable fun j ↦ f (blockSize δ b j)).comp (measurable_blockRank i)
  have h2 : ∀ i : Fin T, Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) T ↦ runStart δ b H i :=
    fun i ↦ Finset.measurable_sum _ fun j _ ↦ h1 (blockLength δ) j
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ ((((h2 i).add (h1 (blockLength δ)
    i)).min measurable_const).sub ((h2 i).min measurable_const)) measurable_const
  simp only [IsOutlier, not_lt, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter (.iInter fun j ↦
    .iInter fun _ ↦ measurableSet_le ((measurable_runVirtual σbar δ b j).sub ((h1 Nat.cast j).mul
      ((measurable_of_countable μ).comp (by fun_prop)))).abs
        (h1 (fun B ↦ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)) j))

/-- **The cost of the learner** with tests, `v`, is at most the bound of Lemma `lem:run`, plus the
cost of the tests and of the blocks after an outlier, plus `v` times the probability `δ` that a test
fails. -/
lemma exists_algorithm_le {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a a' σbar σp δ : ℝ} (hσ : 0 < σbar)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : ∃ (alg : Algorithm Unit α ℝ) (C : ℝ),
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], (∀ k, ν k ∈ subGaussClass a a' σbar σp) →
        ∀ T : ℕ, 1 ≤ T → ∃ v : ℝ≥0∞, v ≠ ∞ ∧
          ∫⁻ ω, ∑ t ∈ range T, ENNReal.ofReal (Bandits.gap ν (IT.action t ω))
            ∂(trajMeasure alg (Environment.bandit ν)) ≤ v ∧
          v ≤ ENNReal.ofReal ((1 + 3 * δ) * Real.exp δ) *
              (ENNReal.ofReal ((1 + δ) * √(σbar ^ 2 + δ)) * anytimeValue α * ENNReal.ofReal √T) +
            ENNReal.ofReal (δ * √T + C) + ENNReal.ofReal δ * v := by
  obtain ⟨C₁, hC₁, hrun⟩ := one_run (α := α) (a := a) (b := a') (σp := σp) hσ hδ
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_rpow_blockSize_le hδ.1
  obtain ⟨c₁, hc₁, htail⟩ := virtual_tail (a := a) (b := a') (σp := σp) hσ hδ
  obtain ⟨e, c₂, hc₂, htest⟩ := exists_test (α := α) a a' σbar σp
  obtain ⟨Q, hQ, hmin⟩ := (value_attained (α := α)).1
  have := hQ.isProbabilityMeasure
  have hδ0 := hδ.1
  set K : ℝ := ((Fintype.card α : ℕ) : ℝ)
  have hK1 : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  have hζ : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  set Cζ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hCζ : 0 ≤ Cζ := tsum_nonneg fun _ ↦ by positivity
  -- the size `b` of the first blocks
  obtain ⟨b, hb, hbδ⟩ : ∃ b : ℕ, 2 / δ ^ 2 ≤ b ∧
      (C₁ + K * (2 / c₁ * Cs) + K * (2 / c₂) * Cζ) * (b : ℝ) ^ (-(1 / 8) : ℝ) < δ :=
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / δ ^ 2)).and
      ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul _).eventually_lt_const (by simpa using hδ0))).exists
  have hb2 : 2 ≤ b := by
    exact_mod_cast (show (2 : ℝ) ≤ 2 / δ ^ 2 by
      rw [le_div_iff₀ (by positivity)]; nlinarith [hδ.2]).trans hb
  have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast one_le_two.trans hb2
  set x : ℝ := (b : ℝ) ^ (-(1 / 8) : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hς : 0 < √(σbar ^ 2 + δ) := Real.sqrt_pos.2 (by positivity)
  set ς := √(σbar ^ 2 + δ)
  -- the sizes of the test samples
  let D : ℕ → ℕ := fun n ↦ (b * (n + 1) ^ 2) ^ 8
  have hD8 : ∀ n, (D n : ℝ) ^ (1 / 8 : ℝ) = b * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hD1 : ∀ n, 1 ≤ D n := fun n ↦ Nat.one_le_pow _ _ (by positivity)
  let B : ℕ → (ℕ → α × ℝ) → ℕ := fun i v ↦
    blockSize δ b (pullCount' (𝓞 := Unit) i (fun j ↦ ((), v j)) (v i).1)
  obtain ⟨G, hG, hGD, hGν⟩ := htest ς hD1 (B := B) fun i ↦
    (measurable_of_countable (blockSize δ b)).comp ((measurable_uncurry_pullCount' (𝓞 := Unit)
      (R := ℝ) i).comp (f := fun v : ℕ → α × ℝ ↦ ((fun j ↦ ((), v j) : Hist Unit α ℝ i), (v i).1))
        (by fun_prop))
  let Z : ℕ → (ℕ → ℝ) × ℝ → ℝ := fun i x ↦ virtualReward σbar δ (blockSize δ b i) x.1 x.2 / ς
  let R : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℕ := fun n ω ↦
    pullCount' n (IT.hist n ω) (IT.action n ω)
  let X : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℕ → α × ℝ := fun n ω i ↦
    if i < n then (IT.action i ω, Z (R i ω) (IT.feedback i ω)) else (Classical.arbitrary α, 0)
  obtain ⟨alg, halg⟩ := exists_algorithm_restart (Classical.arbitrary α, 0)
    (𝔸 := blockFollowTheGame Q σbar δ b) (π := fun n ↦ (requestKernel Q (blockLevel δ b) n).comap
      (fun v i ↦ v i) (by fun_prop)) (Λ := fun i ↦ blockLength δ (blockSize δ b i))
    (D := fun n ↦ Fintype.card α * D n)
    (fun i ↦ (one_le_blockSize hδ hb i).trans (Nat.le_add_right _ _))
    (fun n ↦ Nat.mul_pos Fintype.card_pos (hD1 n)) e (Z := Z)
    (fun i ↦ (measurable_virtualReward σbar δ _).div_const _) (fun i x x' g h ↦ by
      have h1 : ∑ j ∈ range (blockSize δ b i), x j = ∑ j ∈ range (blockSize δ b i), x' j :=
        sum_congr rfl fun j hj ↦ h j (Nat.lt_add_right _ (mem_range.1 hj))
      have h2 : pairVariance δ (blockSize δ b i) x = pairVariance δ (blockSize δ b i) x' :=
        congrArg (· / _ / 2) (sum_congr rfl fun j hj ↦ by
          have := mem_range.1 hj
          rw [h _ (by unfold blockLength; omega), h _ (by unfold blockLength; omega)])
      simp only [Z, virtualReward, h1, h2]) hG hGD (R := R) rfl (X := X) rfl fun n ω ↦
        congrArg (requestKernel Q (blockLevel δ b) n) (funext fun i ↦ (ite_eq_left i.isLt).symm)
  set Cg : ℝ := max (a' - a) 0
  have hCg : 0 ≤ Cg := le_max_right _ _
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_sum_test_le (α := α) hδ hb2 (M := K * b ^ 8 * Cg)
    (by positivity) hδ0
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  obtain ⟨C₃, hC₃⟩ := exists_sum_exp_le hc (24 * b * Cg * K)
  refine ⟨alg, (1 + 3 * δ) * Real.exp δ * (b * (K * Cg)) + C₂ + C₃, fun ν _ hν T hT ↦ ?_⟩
  let μ : α → ℝ := fun k ↦ ∫ y, y ∂ν k
  have hgap : ∀ k, Bandits.gap ν k ≤ Cg := fun k ↦
    (sub_le_sub (ciSup_le fun i ↦ (hν i).2.1.2) (hν k).2.1.1).trans (le_max_left _ _)
  let q : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞ := fun n ω ↦
    Measure.infinitePi (fun i ↦ ν (e i)) {z | (X (n + 1) ω, z) ∈ G n}
  obtain ⟨v, hv, hcost, hle⟩ := halg ν (fun k ↦ ENNReal.ofReal (Bandits.gap ν k))
    (ENNReal.ofReal Cg) ENNReal.ofReal_ne_top (fun k ↦ ENNReal.ofReal_le_ofReal (hgap k)) q rfl T
  set P := trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))
  -- the deviations and the probabilities of the tests, along the run
  let β : ℕ → ℝ := fun i ↦ (blockSize δ b i : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)
  let d : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ := fun j ω ↦
    |virtualReward σbar δ (blockSize δ b (R j ω)) (IT.feedback j ω).1 (IT.feedback j ω).2 -
      blockSize δ b (R j ω) * μ (IT.action j ω)|
  let φ : ℕ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (2 * Real.exp (-c₁ * (blockSize δ b i : ℝ) ^ (1 / 8 : ℝ)))
  let γ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (K * (2 * Real.exp (-c₂ * (D n : ℝ) ^ (1 / 8 : ℝ))))
  have hdev : ∀ n ω, ∀ i ≤ n, B i (X (n + 1) ω) = blockSize δ b (R i ω) ∧
      |ς * (X (n + 1) ω i).2 - blockSize δ b (R i ω) * ∫ y, y ∂ν (X (n + 1) ω i).1| = d i ω :=
    fun n ω i hi ↦ by
    have h1 : ∀ j ≤ n, X (n + 1) ω j = (IT.action j ω, Z (R j ω) (IT.feedback j ω)) :=
      fun j hj ↦ ite_eq_left (Nat.lt_succ_of_le hj)
    have h2 : B i (X (n + 1) ω) = blockSize δ b (R i ω) := by
      simp only [B, R, h1 i hi, pullCount'_eq_sum]
      exact congrArg _ (sum_congr rfl fun j _ ↦ by rw [h1 j (j.isLt.le.trans hi)]; rfl)
    exact ⟨h2, by simp only [h1 i hi, Z, mul_div_cancel₀ _ hς.ne', d, μ]⟩
  have hpath := fun ω ↦ sum_prod_test_le (q := fun n ↦ q n ω) (γ := γ) (fun n ↦ prob_le_one)
    (dev := fun j ↦ β (R j ω) < d j ω) (out := fun j ↦ 3 * β (R j ω) < d j ω)
    (small := fun n j ↦ blockSize δ b (R j ω) ≤ D n)
    (fun j h ↦ (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by norm_num)).trans_lt h)
    (fun n h ↦ (hGν ν hν n _).1 fun i hi ↦ by
      simpa only [(hdev n ω i hi).2, (hdev n ω i hi).1, β] using not_lt.1 (h i hi))
    fun n ⟨i, hi, h⟩ ↦ (hGν ν hν n _).2 ⟨i, hi, by
      simpa only [(hdev n ω i hi).2, (hdev n ω i hi).1, β] using h⟩
  -- the virtual rewards are fresh
  have hdφ : ∀ (g : ℕ → ℝ≥0∞) j, Measurable (fun ω ↦ if β (R j ω) < d j ω then g (R j ω) else 0) ∧
      ∫⁻ ω, (if β (R j ω) < d j ω then g (R j ω) else 0) ∂P ≤ ∫⁻ ω, φ (R j ω) * g (R j ω) ∂P :=
    fun g j ↦ by
      have hs : ∀ i k, MeasurableSet {z : ℝ | β i < |z - blockSize δ b i * μ k|} := fun i k ↦
        measurableSet_lt (by fun_prop) (by fun_prop)
      have hs' : ∀ i k, MeasurableSet {x : (ℕ → ℝ) × ℝ | β i < |virtualReward σbar δ
          (blockSize δ b i) x.1 x.2 - blockSize δ b i * μ k|} := fun i k ↦
        measurable_virtualReward σbar δ _ (hs i k)
      have hF : ∀ i k, Measurable fun x : (ℕ → ℝ) × ℝ ↦ if β i < |virtualReward σbar δ
          (blockSize δ b i) x.1 x.2 - blockSize δ b i * μ k| then g i else 0 := fun i k ↦
        Measurable.ite (hs' i k) measurable_const measurable_const
      have h := lintegral_pullCount_feedback (blockFollowTheGame Q σbar δ b) (blockKernel ν)
        (R := R) rfl j (F := fun p ↦ if β p.1.1 < |virtualReward σbar δ (blockSize δ b p.1.1)
          p.2.1 p.2.2 - blockSize δ b p.1.1 * μ p.1.2| then g p.1.1 else 0) fun p ↦ hF p.1 p.2
      refine ⟨h.1, h.2.trans_le (lintegral_mono fun ω ↦ ?_)⟩
      refine (lintegral_indicator_const (hs' (R j ω) (IT.action j ω)) (g (R j ω))).trans_le
        ((mul_comm _ _).trans_le (mul_le_mul_left ((Measure.map_apply (measurable_virtualReward
          σbar δ _) (hs _ _)).ge.trans (htail _ (hν _) _ (one_le_blockSize hδ hb _))) _))
  have hcst : ∀ u : ℝ≥0∞, ∫⁻ _, u ∂P = u := fun u ↦ by simp
  have hrank : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M) n (ω : ℕ → Round Unit α ((ℕ → ℝ) × ℝ)),
      ∑ k, ∑ l ∈ range (pullCount IT.action k n ω), f l = ∑ j ∈ range n, f (R j ω) := fun f n ω ↦
    (sum_comp_pullCount f n ω).symm.trans (sum_congr rfl fun _ _ ↦ congrArg f
      (pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)))
  have hexp : ∀ y : ℝ, 0 < y → Real.exp (-y) ≤ y⁻¹ := fun y hy ↦ by
    rw [Real.exp_neg]
    exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])
  let L : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 * (b * 3 ^ (n + 1))) * ENNReal.ofReal Cg
  let I : ℕ → ℕ → ℝ≥0∞ := fun n i ↦ if blockSize δ b i ≤ D (n - 1) then 0 else 1
  let o : ℕ → ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞ := fun n j ω ↦
    if β (R j ω) < d j ω then I n (R j ω) else 0
  have hem : ∀ k, Measurable fun ω ↦ (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) := fun k ↦
    (measurable_of_countable _).comp
      ((measurable_earlyPulls σbar δ b μ k T).comp (IT.measurable_hist T))
  have hom : ∀ n j, Measurable (o n j) := fun n j ↦ (hdφ (I n) j).1
  have hLm : ∀ n, Measurable fun ω ↦ γ (n - 1) + ∑ j ∈ range n, o n j ω := by fun_prop
  have hdm : Measurable fun ω ↦ ∑ j ∈ range T, (if β (R j ω) < d j ω then (1 : ℝ≥0∞) else 0) :=
    Finset.measurable_sum _ fun j _ ↦ (hdφ (fun _ ↦ 1) j).1
  refine ⟨v, hv, hcost, hle.trans ((lintegral_mono (g := fun ω ↦
    (∑ k, ENNReal.ofReal (Bandits.gap ν k) * (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) +
      ∑ n ∈ range T, L n * (γ (n - 1) + ∑ j ∈ range n, o n j ω)) + ENNReal.ofReal (δ * √T + C₂) +
        (∑ j ∈ range T, (if β (R j ω) < d j ω then 1 else 0) + ∑ n ∈ range T, γ n) * v)
          fun ω ↦ ?_).trans ?_)⟩
  · -- the cost along one run
    have hw : ∀ n, ∏ i ∈ range n, q i ω ≤ 1 := fun n ↦ prod_le_one fun i _ ↦ prob_le_one
    have hstart := hrank (fun l ↦ blockLength δ (blockSize δ b l))
    conv_lhs => simp only [mul_add, sum_add_distrib]
    refine add_le_add (add_le_add ?_
      ((sum_le_sum fun n _ ↦ (mul_le_of_le_one_left' (hw n)).trans (le_of_eq ?_)).trans
        ((ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by split_ifs <;> positivity).ge.trans
          (ENNReal.ofReal_le_ofReal (hC₂' (fun n k ↦ pullCount IT.action k n ω)
            (fun n ↦ sum_pullCount) T hT))))) (by
      simpa only [sum_mul, mul_assoc] using mul_le_mul_left (hpath ω T).1 v)
    · simp only [earlyPulls, Nat.cast_sum, mul_sum]
      rw [sum_comm, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
      refine sum_le_sum fun n _ ↦ ?_
      by_cases h : ∃ j < (n : ℕ), 3 * β (R j ω) < d j ω
      · refine le_trans ?_ le_add_self
        rw [mul_comm]
        have : R n ω ≤ n := (card_filter_le _ _).trans_eq (by simp)
        refine mul_le_mul (mul_le_mul ?_ (ENNReal.ofReal_le_ofReal (hgap _)) zero_le zero_le)
          ((hpath ω n).2 h) zero_le zero_le
        refine ((Nat.cast_le.2 (min_le_right _ _)).trans_eq (ENNReal.ofReal_natCast _).symm).trans
          (ENNReal.ofReal_le_ofReal ((blockLength_le_pow hδ hb _).trans (by gcongr; norm_num)))
      · refine (mul_le_of_le_one_left' (hw n)).trans (le_trans ?_ (le_add_right (single_le_sum
          (fun _ _ ↦ zero_le) (mem_univ (IT.action (n : ℕ) ω)))))
        rw [ite_eq_left ⟨rfl, fun j hj hout ↦ h ⟨j, hj, hout⟩⟩, mul_comm, runStart_hist_eq, hstart]
        refine mul_le_mul_right (Nat.cast_le.2 ?_) _
        change _ ≤ min (_ + blockLength δ (blockSize δ b (R n ω))) T - _
        omega
    · rw [hstart]
      split_ifs
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact congrArg _ (by simp only [D]; push_cast; ring)
      · exact ENNReal.ofReal_zero.symm
  rw [lintegral_add_right _ ((hdm.add_const _).mul_const _), lintegral_add_right _ measurable_const,
    hcst, lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun k _ ↦ (hem k).const_mul _,
    lintegral_finsetSum _ fun n _ ↦ (hLm n).const_mul _, lintegral_mul_const' _ _ hv]
  simp only [lintegral_const_mul _ (hem _)]
  have hC : 0 ≤ K * (2 / c₁ * Cs) + K * (2 / c₂) * Cζ := by positivity
  refine add_le_add ?_ (mul_le_mul_left ?_ v)
  · -- the blocks before and after an outlier
    have hθ : ∀ n (y c' : ℝ), c ≤ c' → (D (n - 1) : ℝ) ^ (1 / 8 : ℝ) ≤ y →
        2 * Real.exp (-c' * y) ≤ 2 * Real.exp (-c * (n : ℝ) ^ 2) := fun n y c' hc' hy ↦ by
      have h1 : (n : ℝ) ^ 2 ≤ (D (n - 1) : ℝ) ^ (1 / 8 : ℝ) := by
        refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) hb0).trans_eq (hD8 _).symm)
        gcongr
        exact_mod_cast (by omega : n ≤ n - 1 + 1)
      have h2 := mul_le_mul hc' (h1.trans hy) (by positivity) (hc.le.trans hc')
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
    have ho : ∀ n j, ∫⁻ ω, o n j ω ∂P ≤ ENNReal.ofReal (2 * Real.exp (-c * (n : ℝ) ^ 2)) :=
      fun n j ↦ by
      refine (hdφ (I n) j).2.trans ((lintegral_mono fun ω ↦ ?_).trans_eq (hcst _))
      simp only [I]
      split_ifs with h
      · exact (mul_zero _).trans_le zero_le
      · rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (hθ n _ c₁ (min_le_left _ _)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (not_le.1 h).le) (by norm_num)))
    have hLs : ∑ n ∈ range T, ∫⁻ ω, L n * (γ (n - 1) + ∑ j ∈ range n, o n j ω) ∂P ≤
        ENNReal.ofReal C₃ := by
      refine le_trans (sum_le_sum fun n _ ↦ ?_) ((ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by
        positivity).ge.trans (ENNReal.ofReal_le_ofReal (hC₃ T)))
      rw [lintegral_const_mul _ (hLm n), lintegral_add_left measurable_const, hcst,
        lintegral_finsetSum _ fun j _ ↦ hom n j]
      refine (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hθ n _ c₂ (min_le_right _ _) le_rfl) (by positivity))) ((sum_le_sum fun j _ ↦
          ho n j).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))) _).trans ?_
      simp only [L]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_add
        (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← add_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : K + n ≤ K * 2 ^ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc _ ≤ 4 * (b * 3 ^ (n + 1)) * Cg * (K * 2 ^ n * (2 * Real.exp (-c * (n : ℝ) ^ 2))) := by
            gcongr
        _ = _ := by rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, pow_succ]; ring
    have hrun' := by simpa only [pow_zero, one_mul] using hrun b hb 0 Q hQ hmin ν hν T hT
    have hC₃0 : 0 ≤ C₃ := by simpa using hC₃ 0
    have hg0 : 0 ≤ ∑ k, Bandits.gap ν k := sum_nonneg fun k _ ↦ Bandits.gap_nonneg
    have hκ : C₁ * x ≤ δ := by nlinarith
    refine (add_le_add_left (add_le_add hrun' hLs) _).trans ?_
    rw [mul_add, add_assoc, add_assoc, ← ENNReal.ofReal_add hC₃0 (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ∑ k, Bandits.gap ν k ≤ K * Cg :=
      (sum_le_sum fun k _ ↦ hgap k).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    have h2 : (1 + 3 * δ) * Real.exp (C₁ * x) * (b * ∑ k, Bandits.gap ν k) ≤
      (1 + 3 * δ) * Real.exp δ * (b * (K * Cg)) := by gcongr
    linarith
  · -- the probability that a test fails
    have hφs : ∀ N, ∑ i ∈ range N, 2 * Real.exp (-c₁ * (blockSize δ b i : ℝ) ^ (1 / 8 : ℝ)) ≤
        2 / c₁ * (Cs * x) := fun N ↦ by
      refine le_trans ((sum_le_sum fun i _ ↦ ?_).trans_eq (mul_sum _ _ _).symm)
        (mul_le_mul_of_nonneg_left (hsum b (by omega) N) (by positivity))
      have hB : (0 : ℝ) < blockSize δ b i := by exact_mod_cast one_le_blockSize hδ hb i
      rw [Real.rpow_neg hB.le, neg_mul]
      refine (mul_le_mul_of_nonneg_left (hexp _ (by positivity)) zero_le_two).trans_eq ?_
      field_simp
    have hγs : ∑ n ∈ range T, γ n ≤ ENNReal.ofReal (K * (2 / c₂) * Cζ * x) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun n _ ↦ ?_).trans ((mul_sum _ _ _).ge.trans
        ((mul_le_mul_of_nonneg_left (hζ.sum_le_tsum (range T) fun _ _ ↦ by positivity)
          (by positivity : 0 ≤ K * (2 / c₂) * x)).trans_eq (mul_right_comm _ _ _))))
      have h1 : (b : ℝ)⁻¹ ≤ x := by
        rw [hx, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hb0 (by norm_num)
      rw [hD8, neg_mul]
      calc _ ≤ K * (2 * (c₂ * (b * ((n : ℝ) + 1) ^ 2))⁻¹) := by gcongr; exact hexp _ (by positivity)
        _ = K * (2 / c₂) * (b : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by push_cast; field_simp
        _ ≤ _ := by gcongr
    have hR : ∀ j, Measurable (R j) := fun j ↦ (measurable_uncurry_pullCount' j).comp
      ((IT.measurable_hist j).prodMk (IT.measurable_action j))
    rw [lintegral_add_right _ measurable_const, hcst,
      lintegral_finsetSum _ fun j _ ↦ (hdφ (fun _ ↦ 1) j).1]
    refine (add_le_add (sum_le_sum fun j _ ↦ (hdφ (fun _ ↦ 1) j).2) hγs).trans ?_
    rw [← lintegral_finsetSum (f := fun j ω ↦ φ (R j ω) * 1) _
      fun j _ ↦ ((measurable_of_countable φ).comp (hR j)).mul_const 1]
    refine (add_le_add_left ((lintegral_mono fun ω ↦ ?_).trans_eq (hcst (ENNReal.ofReal
      (K * (2 / c₁ * (Cs * x)))))) _).trans ?_
    · simp only [mul_one, φ]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ((hrank _ T ω).ge.trans
        ((sum_le_sum fun k _ ↦ hφs _).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])))
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_pos hC₁ hx0]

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
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ anytimeValue α = ENNReal.ofReal w :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal
      ((value_bounds (α := α)).2.2.1.trans_lt (value_bounds (α := α)).2.2.2.1).ne).symm⟩
  -- the choice of `δ`
  let κ : ℝ → ℝ := fun δ ↦ (1 + 3 * δ) * Real.exp δ * ((1 + δ) * √(σbar ^ 2 + δ) * w)
  obtain ⟨δ, hδε, hδ0, hδ2⟩ : ∃ δ, (κ δ + δ) / (1 - δ) < σbar * w + ε ∧
      δ ∈ Set.Ioo (0 : ℝ) 2⁻¹ := by
    have h : ContinuousAt (fun δ ↦ (κ δ + δ) / (1 - δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [κ, mul_zero, add_zero, Real.exp_zero, mul_one, one_mul, Real.sqrt_sq hσ.le, sub_zero,
      div_one] at h1
    exact ((h1.eventually_lt_const (lt_add_of_pos_right _ hε)).and
      (Ioo_mem_nhdsGT (by norm_num))).exists
  obtain ⟨alg, B, hB⟩ := exists_algorithm_le (α := α) (a := a) (a' := b) (σp := σp) hσ
    (δ := δ) ⟨hδ0, hδ2.trans (by norm_num)⟩
  refine ⟨alg, 2 * |B|, fun T hT ↦ worstCaseRegret_le_iff.2 fun ν hν _ ↦ ?_⟩
  obtain ⟨v, hv, hcost, hle⟩ := hB ν (fun k ↦ hC (hν k)) T hT
  rw [ofReal_integral_regret_eq_lintegral]
  refine (Eq.trans_le (lintegral_congr fun ω ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    Bandits.gap_nonneg).trans (Fin.sum_univ_eq_sum_range (fun t ↦ ENNReal.ofReal
      (Bandits.gap ν (IT.action t ω))) T)) hcost).trans ?_
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ v = ENNReal.ofReal u :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hv).symm⟩
  -- the inequality in real numbers
  have hu := hle.trans (add_le_add_left (add_le_add_right (ENNReal.ofReal_le_ofReal
    (add_le_add_right (le_abs_self B) (δ * √T))) _) _)
  rw [hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at hu
  rw [hw, ← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_add (by positivity) hε.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h1 : 0 < 1 - δ := by linarith
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right (?_ : u * (1 - δ) ≤ _ * (1 - δ)) h1)
  have h2 := mul_le_mul_of_nonneg_right ((div_lt_iff₀ h1).1 hδε).le (Real.sqrt_nonneg (T : ℝ))
  have h3 : |B| ≤ 2 * |B| * (1 - δ) := by nlinarith [abs_nonneg B]
  simp only [κ] at h2
  linarith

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
  have h1 := (tendsto_const_nhds (x := ENNReal.ofReal σbar * anytimeValue α + (ε : ℝ≥0∞))).add
    (ENNReal.tendsto_ofReal ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).const_div_atTop B))
  rw [ENNReal.ofReal_zero, add_zero] at h1
  refine (Filter.limsup_le_limsup (Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)).trans_eq
    h1.limsup_eq
  have hT0 : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hT1 := (ENNReal.ofReal_pos.2 hT0).ne'
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos hT0, ENNReal.div_le_iff hT1
    ENNReal.ofReal_ne_top, add_mul, ENNReal.div_mul_cancel hT1 ENNReal.ofReal_ne_top]
  exact h T hT

end Incognita.P017
