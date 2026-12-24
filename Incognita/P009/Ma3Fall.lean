/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.FrozenDecomposition
public import Incognita.P009.Ma3NormalCost
public import Incognita.ForLML.Probability.SubGaussianMaximal
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # P009, `thm:ma3`(i), Step 3: the mean fall of the optimal index of `MA-3`

The paper bounds `E D_+`, `D = max_{1 ≤ k ≤ T} (-S_k / k - b_k / √k)`, by blocks of ratio `1.15`
(`lem:ma3-blocks`) and evaluates the resulting integral in floating point. Here the bound is
analytic, with blocks of ratio `4`, thanks to a sharper inequality on a block:

* `measure_exists_block_le`: `P(∃ n ∈ [s², 4 s²], S_n ≤ -x n - g √n) ≤
  exp (-(s² x² / 2 + x g s + (3/8) g²))`, by Ville's inequality at the slope `x + g / (2 s)`. Unlike
  `lem:ma3-blocks`, it keeps the cross term `x g s`;
* `lintegral_fall_le`: the layer cake formula and a union bound over the blocks `[4^j, 4^{j+1}]`;
* `sum_half_pow_mul_min_le`: `∑_j 2^{-j} min {1, (w √2^j)³} ≤ (9/2) w²`;
* `lintegral_ma3_fall_le`: `E D_+ ≤ (3/4) (2 e^{-(3/4) ℓ_T} + 36 e^{-3/8} √(K / T))` for `MA-3` with
  the frozen values.
-/

@[expose] public section

open MeasureTheory Real Finset Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

section Fall

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- **One block of a Gaussian walk**: for a walk `S` with `𝒩(0, 1)` steps, `x, g ≥ 0` and `s > 0`,
`P(∃ n ∈ [s², 4 s²], S_n ≤ -x n - g √n) ≤ exp (-(s² x² / 2 + x g s + (3/8) g²))`. It is Ville's
inequality at the slope `θ = x + g / (2 s)`: for `t = √n ∈ [s, 3 s]`,
`θ (x t² + g t) - θ² t² / 2` is at least the exponent, the difference being
`x² (t² - s²) / 2 + x g (t - s) + g² (t - s) (3 s - t) / (8 s²)`. -/
lemma measure_exists_block_le (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) {x g s : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hs : 0 < s) :
    ℙ {ω | ∃ n : ℕ, s ^ 2 ≤ n ∧ (n : ℝ) ≤ (2 * s) ^ 2 ∧
        ∑ i ∈ range n, ξ i ω ≤ -(x * n) - g * √(n : ℝ)} ≤
      ENNReal.ofReal (exp (-(s ^ 2 * x ^ 2 / 2 + x * g * s + 3 / 8 * g ^ 2))) := by
  have hYind : iIndepFun (fun k ω ↦ -ξ k ω) ℙ :=
    hξind.comp (fun _ y ↦ -y) fun _ ↦ measurable_neg
  have hYsub : ∀ k, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ -ξ k ω) 1 ℙ := fun k ↦ by
    have h := LMLExplore.hasSubgaussianMGF_sub_of_hasLaw_gaussianReal (hξ k)
    simp only [sub_zero] at h
    exact h.neg
  set θ := x + g / (2 * s) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  refine (measure_mono fun ω hω ↦ ?_).trans
    (Incognita.measure_exists_le_mul_sum_sub_le_of_iIndepFun hYind hYsub θ _)
  obtain ⟨n, hn1, hn2, hle⟩ := hω
  refine ⟨n, ?_⟩
  set t := √(n : ℝ) with ht
  have ht2 : (n : ℝ) = t ^ 2 := (sq_sqrt (Nat.cast_nonneg n)).symm
  have hst : s ≤ t := le_sqrt_of_sq_le hn1
  have hts : t ≤ 2 * s := sqrt_le_iff.2 ⟨by positivity, hn2⟩
  rw [sum_neg_distrib]
  have h1 : θ * (x * n + g * t) ≤ θ * -∑ i ∈ range n, ξ i ω :=
    mul_le_mul_of_nonneg_left (by linarith) hθ0
  have h2 : θ * (x * n + g * t) - θ ^ 2 * n / 2 =
      s ^ 2 * x ^ 2 / 2 + x * g * s + 3 / 8 * g ^ 2 + (x ^ 2 * ((t - s) * (t + s)) / 2 +
        x * g * (t - s) + g ^ 2 * ((t - s) * (3 * s - t)) / (8 * s ^ 2)) := by
    rw [ht2, hθ]; field_simp; ring
  have h3 : 0 ≤ t - s := by linarith
  have h4 : 0 ≤ 3 * s - t := by linarith
  have h5 : 0 ≤ x ^ 2 * ((t - s) * (t + s)) / 2 + x * g * (t - s) +
      g ^ 2 * ((t - s) * (3 * s - t)) / (8 * s ^ 2) := by
    have : 0 ≤ t + s := by linarith
    positivity
  simp only [NNReal.coe_one, one_mul]
  linarith

/-- `e^{9/50} ≤ 6/5`. -/
lemma exp_nine_div_fifty_le : exp (9 / 50) ≤ 6 / 5 := by
  have h : exp (9 / 50) ^ 50 ≤ (6 / 5) ^ 50 := by
    rw [← exp_natCast_mul, show ((50 : ℕ) : ℝ) * (9 / 50) = (9 : ℕ) * 1 by norm_num,
      exp_natCast_mul]
    calc exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- **The mean fall of an index, by blocks of ratio `4`**: for a walk `S` with `𝒩(0, 1)` steps, a
boundary `b_k ≥ g_j ≥ 1` for `4^j ≤ k ≤ 4^{j+1}`, and `T < 4^J`, the fall
`D = max_{1 ≤ k ≤ T} (-S_k / k - b_k / √k)` satisfies
`E D_+ ≤ (3/4) ∑_{j < J} 2^{-j} e^{-(3/8) g_j²}`. -/
lemma lintegral_fall_le (hξm : ∀ i, Measurable (ξ i)) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) {b g : ℕ → ℝ} {T J : ℕ} (hT : 1 ≤ T) (hJ : T < 4 ^ J)
    (hg : ∀ j, 1 ≤ g j) (hgb : ∀ j k : ℕ, 4 ^ j ≤ k → k ≤ 4 ^ (j + 1) → g j ≤ b k) :
    ∫⁻ ω, ENNReal.ofReal (max (⨆ k : Finset.Icc 1 T,
        (-((∑ i ∈ range k, ξ i ω) / k) - b k / √((k : ℕ) : ℝ))) 0) ∂ℙ ≤
      ENNReal.ofReal (3 / 4 * ∑ j ∈ range J, (1 / 2) ^ j * exp (-(3 / 8 * g j ^ 2))) := by
  set D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T,
    (-((∑ i ∈ range k, ξ i ω) / k) - b k / √((k : ℕ) : ℝ)) with hD
  have hDm : Measurable D := (measurable_fall b T).comp (Measurable.of_eval hξm)
  have : Nonempty (Finset.Icc 1 T) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩⟩
  -- the tail of the fall
  have htail : ∀ x : ℝ, 0 ≤ x → ℙ {ω | x < D ω} ≤ ∑ j ∈ range J,
      ENNReal.ofReal (6 / 5 * exp (-(3 / 8 * g j ^ 2)) * exp (-(8 / 5 * 2 ^ j) * x)) := by
    intro x hx
    have hsub : {ω | x < D ω} ⊆ ⋃ j ∈ range J, {ω | ∃ n : ℕ, ((2 : ℝ) ^ j) ^ 2 ≤ n ∧
        (n : ℝ) ≤ (2 * 2 ^ j) ^ 2 ∧ ∑ i ∈ range n, ξ i ω ≤ -(x * n) - g j * √(n : ℝ)} := by
      intro ω hω
      obtain ⟨⟨k, hk⟩, hkD⟩ := exists_eq_ciSup_of_finite (f := fun k : Finset.Icc 1 T ↦
        (-((∑ i ∈ range k, ξ i ω) / k) - b k / √((k : ℕ) : ℝ)))
      obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.1 hk
      have hlt : x < -((∑ i ∈ range k, ξ i ω) / k) - b k / √(k : ℝ) := lt_of_lt_of_eq hω hkD.symm
      have hj1 : 4 ^ Nat.log 4 k ≤ k := Nat.pow_log_le_self 4 (by omega)
      have hj2 : k < 4 ^ (Nat.log 4 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      set j := Nat.log 4 k
      have hjJ : j < J := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hj1.trans_lt (by omega))
      have e1 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hsk : 0 < √(k : ℝ) := sqrt_pos.2 hk0
      refine Set.mem_biUnion (x := j) (Finset.mem_coe.2 (Finset.mem_range.2 hjJ)) ⟨k, ?_, ?_, ?_⟩
      · rw [e1]; exact_mod_cast hj1
      · rw [mul_pow, e1]
        have : (k : ℝ) ≤ 4 ^ (j + 1) := by exact_mod_cast hj2.le
        rw [pow_succ] at this
        linarith
      · have h1 : (∑ i ∈ range k, ξ i ω) / k < -x - b k / √(k : ℝ) := by linarith
        rw [div_lt_iff₀ hk0] at h1
        have h2 : b k / √(k : ℝ) * k = b k * √(k : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsk.ne', mul_assoc, mul_self_sqrt hk0.le]
        have h3 := mul_le_mul_of_nonneg_right (hgb j k hj1 hj2.le) hsk.le
        rw [sub_mul, h2] at h1
        linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (sum_le_sum fun j _ ↦ (measure_exists_block_le hξ hξind hx (by linarith [hg j])
        (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)))
    set s : ℝ := 2 ^ j
    have hs : 0 < s := by positivity
    have h1 : x * s ≤ x * g j * s := by
      have := mul_le_mul_of_nonneg_left (hg j) (mul_nonneg hx hs.le)
      linarith
    calc exp (-(s ^ 2 * x ^ 2 / 2 + x * g j * s + 3 / 8 * g j ^ 2))
        ≤ exp (9 / 50 + (-(3 / 8 * g j ^ 2) + -(8 / 5 * s) * x)) := by
          refine exp_le_exp.2 ?_
          nlinarith [sq_nonneg (s * x - 3 / 5)]
      _ = exp (9 / 50) * exp (-(3 / 8 * g j ^ 2)) * exp (-(8 / 5 * s) * x) := by
          rw [exp_add, exp_add, mul_assoc]
      _ ≤ _ := by gcongr; exact exp_nine_div_fifty_le
  -- the integral of each term
  have hterm : ∀ j : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (6 / 5 * exp (-(3 / 8 * g j ^ 2)) * exp (-(8 / 5 * 2 ^ j) * x)) =
        ENNReal.ofReal (3 / 4 * ((1 / 2) ^ j * exp (-(3 / 8 * g j ^ 2)))) := by
    intro j
    have ha : -(8 / 5 * (2 : ℝ) ^ j) < 0 := neg_neg_of_pos (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi ha 0).const_mul _)
      (ae_of_all _ fun x ↦ by positivity), integral_const_mul, integral_exp_mul_Ioi ha]
    congr 1
    rw [mul_zero, exp_zero, one_div, inv_pow]
    field_simp
    norm_num
  have hcake := lintegral_eq_lintegral_meas_lt ℙ (f := fun ω ↦ max (D ω) 0)
    (ae_of_all _ fun ω ↦ le_max_right _ _) (hDm.max measurable_const).aemeasurable
  refine hcake.trans_le ?_
  calc ∫⁻ x in Set.Ioi (0 : ℝ), ℙ {ω | x < max (D ω) 0}
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∑ j ∈ range J,
          ENNReal.ofReal (6 / 5 * exp (-(3 / 8 * g j ^ 2)) * exp (-(8 / 5 * 2 ^ j) * x)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hx
        refine (measure_mono fun ω hω ↦ ?_).trans (htail x hx0.le)
        exact (lt_max_iff.1 hω).resolve_right (not_lt.2 hx0.le)
    _ = ∑ j ∈ range J, ENNReal.ofReal (3 / 4 * ((1 / 2) ^ j * exp (-(3 / 8 * g j ^ 2)))) := by
        rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
        exact sum_congr rfl fun j _ ↦ hterm j
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, mul_sum]

end Fall

/-- The geometric sum of the blocks: for `w > 0`, `∑_{j < J} 2^{-j} min {1, (w √2^j)³} ≤ (9/2) w²`,
uniformly in `J`. By induction on `J`, the sum is at most `2`, and at most
`(9/2) w² - (5/2) w³` if `w ≤ 1`. -/
lemma sum_half_pow_mul_min_le (J : ℕ) {w : ℝ} (hw : 0 < w) :
    ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * min 1 ((w * √2 ^ j) ^ 3) ≤ 9 / 2 * w ^ 2 := by
  have hr2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have hr0 : 0 < √(2 : ℝ) := sqrt_pos.2 two_pos
  have hr1 : (1.414 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hr3 : √(2 : ℝ) ≤ 1.4143 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have key : ∀ (J : ℕ) (w : ℝ), 0 < w →
      ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * min 1 ((w * √2 ^ j) ^ 3) ≤ 2 ∧
        (w ≤ 1 → ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * min 1 ((w * √2 ^ j) ^ 3) ≤
          9 / 2 * w ^ 2 - 5 / 2 * w ^ 3) := by
    intro J
    induction J with
    | zero =>
      intro w hw
      simp only [range_zero, sum_empty]
      refine ⟨zero_le_two, fun h ↦ ?_⟩
      nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.2 h), sq_nonneg w]
    | succ J ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih (w * √2) (by positivity)
      have hS : ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * min 1 ((w * √2 ^ j) ^ 3) =
          1 / 2 * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j * min 1 ((w * √2 * √2 ^ j) ^ 3) +
            min 1 (w ^ 3) := by
        rw [sum_range_succ', mul_sum]
        simp only [pow_zero, one_mul, mul_one]
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ (1 / 2 : ℝ), pow_succ √2, mul_comm (√2 ^ j) √2, ← mul_assoc w]
        ring
      rw [hS]
      have hm1 := min_le_left 1 (w ^ 3)
      have hm2 := min_le_right 1 (w ^ 3)
      refine ⟨by linarith, fun hw1 ↦ ?_⟩
      have hw3 : 0 < w ^ 3 := by positivity
      rcases le_or_gt (w * √2) 1 with h | h
      · have h3 := h2 h
        have e2 : (w * √2) ^ 2 = 2 * w ^ 2 := by rw [mul_pow, hr2]; ring
        have e3 : (w * √2) ^ 3 = 2 * √2 * w ^ 3 := by
          rw [mul_pow, pow_succ √2 2, hr2]; ring
        rw [e2, e3] at h3
        have := mul_le_mul_of_nonneg_right hr1 hw3.le
        linarith
      · have hw7 : 0.707 < w := by
          by_contra! h'
          have := mul_le_mul h' hr3 hr0.le (by norm_num)
          norm_num at this
          linarith
        have h4 : 0 ≤ (1 - w) * (7 / 2 * w ^ 2 - w - 1) :=
          mul_nonneg (by linarith) (by nlinarith [sq_nonneg (w - 0.707)])
        have e4 : (1 - w) * (7 / 2 * w ^ 2 - w - 1) =
            9 / 2 * w ^ 2 - 1 - 7 / 2 * w ^ 3 := by ring
        linarith
  obtain ⟨h1, h2⟩ := key J w hw
  rcases le_or_gt w 1 with h | h
  · have := h2 h
    have : 0 < w ^ 3 := by positivity
    linarith
  · nlinarith

/-- **[INC-P009, proof of Theorem `thm:ma3`(i), Step 3]** The mean fall of the index of an optimal
arm of `MA-3` with the frozen values, `D = max_{1 ≤ k ≤ T} (-S_k / k - b_k / √k)`,
`b_k = √(2 Λ_T(k))`: `E D_+ ≤ (3/4) (2 e^{-(3/4) ℓ_T} + 36 e^{-3/8} √(K / T))`. -/
lemma lintegral_ma3_fall_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i)) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (max (⨆ k : Finset.Icc 1 T, (-((∑ i ∈ range k, ξ i ω) / k) -
        √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T k) / √((k : ℕ) : ℝ))) 0) ∂ℙ ≤
      ENNReal.ofReal (3 / 4 * (2 * exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T)) +
        36 * exp (-(3 / 8)) * √(K / T))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set ℓ := ma3Plateau (1 / 2) 0 T with hℓdef
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) (le_max_left _ _)
  -- the level of the block `j`
  set G : ℕ → ℝ := fun j ↦
    min ℓ (1 / 2 + log (1 + T / (16 * K * ((4 ^ (j + 1) : ℕ) : ℝ)))) with hG
  have hG1 : ∀ j, 1 / 2 ≤ G j := fun j ↦ le_min (by linarith) (by
    have := log_one_add_div_nonneg (kM := 16) (by norm_num) K T (4 ^ (j + 1))
    linarith)
  have hgsq : ∀ j, √(2 * G j) ^ 2 = 2 * G j := fun j ↦ sq_sqrt (by linarith [hG1 j])
  refine (lintegral_fall_le (b := fun k ↦ √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T k))
    (g := fun j ↦ √(2 * G j)) hξm hξ hξind hT
    (Nat.lt_pow_self (by norm_num) : T < 4 ^ T)
    (fun j ↦ one_le_sqrt.2 (by linarith [hG1 j])) fun j k hjk hkj ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · have h1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by norm_num)) hjk
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact (lower_le_ma3Level (by norm_num) zero_le_one (by norm_num) zero_le_one _).trans
      (ma3Level_le_of_le (by norm_num) (by norm_num) zero_le_one (by norm_num) zero_le_one hK
        h1 hkj)
  -- the sum over the blocks, with `w⁴ = 64 K / T`
  set w := √(8 * √(K / T)) with hw
  have hw0 : 0 < w := sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = 8 * √(K / T) := sq_sqrt (by positivity)
  have hw4 : w ^ 4 = 64 * (K / T) := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, mul_pow, sq_sqrt (by positivity)]; norm_num
  have hterm : ∀ j, exp (-(3 / 8 * √(2 * G j) ^ 2)) ≤
      exp (-(3 / 4 * ℓ)) + exp (-(3 / 8)) * min 1 ((w * √2 ^ j) ^ 3) := by
    intro j
    rw [hgsq, show 3 / 8 * (2 * G j) = 3 / 4 * G j by ring]
    set v := w * √2 ^ j with hv
    have hv0 : 0 < v := by positivity
    have hv4 : v ^ 4 = 64 * (K / T) * 4 ^ j := by
      rw [hv, mul_pow, hw4, ← pow_mul, mul_comm j 4, pow_mul,
        show √(2 : ℝ) ^ 4 = 4 by
          rw [show √(2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, sq_sqrt zero_le_two]; norm_num]
    have harg : T / (16 * K * ((4 ^ (j + 1) : ℕ) : ℝ)) = (v ^ 4)⁻¹ := by
      rw [hv4]; push_cast; rw [pow_succ]; field_simp; norm_num
    rcases min_choice ℓ (1 / 2 + log (1 + T / (16 * K * ((4 ^ (j + 1) : ℕ) : ℝ)))) with h | h
    · simp only [hG, h]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [hG, h, harg]
      refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
      rw [show -(3 / 4 * (1 / 2 + log (1 + (v ^ 4)⁻¹))) =
        -(3 / 8) + -(3 / 4 * log (1 + (v ^ 4)⁻¹)) by ring, exp_add]
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (exp_pos _).le
      · refine exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by norm_num) (log_nonneg ?_)))
        exact le_add_of_nonneg_right (by positivity)
      · have h1 : -(4 * log v) ≤ log (1 + (v ^ 4)⁻¹) := by
          have h2 : log (v ^ 4)⁻¹ = -(4 * log v) := by rw [log_inv, log_pow]; norm_num
          rw [← h2]
          exact log_le_log (by positivity) (by linarith)
        calc exp (-(3 / 4 * log (1 + (v ^ 4)⁻¹))) ≤ exp ((3 : ℕ) * log v) :=
              exp_le_exp.2 (by push_cast; linarith)
          _ = v ^ 3 := by rw [exp_natCast_mul, exp_log hv0]
  have hgeom : ∑ j ∈ range T, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := (summable_geometric_two).sum_le_tsum (range T) fun _ _ ↦ by positivity
    rwa [tsum_geometric_two] at this
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ j ∈ range T, (1 / 2 : ℝ) ^ j * exp (-(3 / 8 * √(2 * G j) ^ 2))
      ≤ ∑ j ∈ range T, (1 / 2 : ℝ) ^ j *
          (exp (-(3 / 4 * ℓ)) + exp (-(3 / 8)) * min 1 ((w * √2 ^ j) ^ 3)) :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (by positivity)
    _ = (∑ j ∈ range T, (1 / 2 : ℝ) ^ j) * exp (-(3 / 4 * ℓ)) + exp (-(3 / 8)) *
          ∑ j ∈ range T, (1 / 2 : ℝ) ^ j * min 1 ((w * √2 ^ j) ^ 3) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * exp (-(3 / 4 * ℓ)) + exp (-(3 / 8)) * (9 / 2 * w ^ 2) := by
        gcongr
        exact sum_half_pow_mul_min_le T hw0
    _ = _ := by rw [hw2]; ring

end Incognita.P009
