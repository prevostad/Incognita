/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004: a summed bound needs three moments

The proof of [INC-P004, Lemma `lem:three-moments`]: for `P ∈ 𝒮`, `μ < m(P)` and an i.i.d. sequence
`X` of law `P` with `E[(X_1⁻)³] = ∞`, `∑_{s ≥ 1} E w_s(X; μ) ≥ ∑_{s ≥ 1} s ℙ(X̄_s ≤ μ) = ∞`.

The proof differs from the paper's (which uses Bonferroni's inequality and the weak law of large
numbers): since the rewards are at most `1`, a single sample `X_l ≤ μ - (1 - μ) n` among the first
`n` already gives `X̄_n ≤ μ`. With `p_n = P(X ≤ μ - (1 - μ) n)`, independence gives
`ℙ(X̄_n ≤ μ) ≥ 1 - (1 - p_n)^n`, Markov's inequality gives `n p_n ≤ M` for a constant `M`, and
Bernoulli's inequality gives `1 - (1 - p)^n ≥ n p / (1 + M)`; finally `∑ n² p_n = ∞` because the
third moment of `X⁻` is infinite.

* `Incognita.P004.mul_measure_le_lintegral_devWeight`: `s ℙ(X̄_s ≤ μ) ≤ E w_s(X; μ)`;
* `Incognita.P004.tsum_sq_mul_measure_Iic_eq_top`: `∑_n n² P(X ≤ μ - c n) = ∞`;
* `Incognita.P004.one_sub_pow_le_measure_mean_le`: `1 - (1 - p_n)^n ≤ ℙ(X̄_n ≤ μ)`;
* `Incognita.P004.three_moments`: the frozen statement.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- The first inequality of [INC-P004, Lemma `lem:three-moments`], for one `s`: since
`𝒦_inf ≥ 0`, `w_s(x; μ) ≥ s 1{x̄_s ≤ μ}`, so `s ℙ(X̄_s ≤ μ) ≤ E w_s(X; μ)` (a lower integral). -/
lemma mul_measure_le_lintegral_devWeight {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) ν) (μ : ℝ) (s : ℕ) :
    (s : ℝ≥0∞) * ν {ω | (∑ l ∈ range s, X l ω) / (s : ℝ) ≤ μ} ≤
      ∫⁻ ω, devWeight μ s (fun l ↦ X l ω) ∂ν := by
  have hmeas : NullMeasurableSet {ω | (∑ l ∈ range s, X l ω) / (s : ℝ) ≤ μ} ν :=
    nullMeasurableSet_le ((Finset.aemeasurable_fun_sum _ fun l _ ↦ hX l).div_const _)
      aemeasurable_const
  rw [← lintegral_indicator_const₀ hmeas]
  refine lintegral_mono fun ω ↦ ?_
  by_cases h : (∑ l ∈ range s, X l ω) / (s : ℝ) ≤ μ
  · rw [Set.indicator_of_mem (by exact h)]
    simp only [devWeight, h, ↓reduceIte]
    refine le_of_eq_of_le (mul_one _).symm (mul_le_mul' le_rfl ?_)
    split_ifs
    · exact le_top
    · exact ENNReal.one_le_ofReal.2
        (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
  · rw [Set.indicator_of_notMem (by exact h)]
    exact bot_le

/-- `(N + 1)³ ≤ 12 (1 + ∑_{n ≤ N} n²)`. -/
lemma cube_le_twelve_mul_sum_sq (N : ℕ) :
    ((N : ℝ) + 1) ^ 3 ≤ 12 * (1 + ∑ n ∈ range (N + 1), (n : ℝ) ^ 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith [sq_nonneg (N : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- Pointwise comparison of `(x⁻)³` with the tail sum: for `c > 0`,
`(x⁻)³ ≤ 4|μ|³ + 48 c³ + 48 c³ ∑_n n² 1{x ≤ μ - c n}`. -/
lemma ofReal_negPart_pow_three_le {c : ℝ} (hc : 0 < c) (μ x : ℝ) :
    ENNReal.ofReal (max (-x) 0) ^ 3 ≤ ENNReal.ofReal (4 * |μ| ^ 3 + 48 * c ^ 3) +
      ENNReal.ofReal (48 * c ^ 3) *
        ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (Set.Iic (μ - c * n)).indicator 1 x := by
  set y := max (μ - x) 0 with hy
  set N := ⌊y / c⌋₊
  have hy0 : 0 ≤ y := le_max_right _ _
  have hS : ∑ n ∈ range (N + 1), (n : ℝ≥0∞) ^ 2 * (Set.Iic (μ - c * n)).indicator 1 x =
      ENNReal.ofReal (∑ n ∈ range (N + 1), (n : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine sum_congr rfl fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hnN : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
      have hN : (N : ℝ) ≤ y / c := Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have hcy : c * n ≤ y := by
        rw [le_div_iff₀ hc] at hN
        nlinarith
      have hxy : c * n ≤ μ - x :=
        (le_max_iff.1 hcy).resolve_right (not_le.2 (by positivity))
      have hmem : x ∈ Set.Iic (μ - c * n) := by
        simp only [Set.mem_Iic]
        linarith
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
  have hu : max (-x) 0 ≤ y + |μ| :=
    max_le (by linarith [le_max_left (μ - x) 0, neg_abs_le μ]) (by positivity)
  have hlt : y < c * (N + 1) := by
    have := Nat.lt_floor_add_one (y / c)
    rwa [div_lt_iff₀ hc, mul_comm] at this
  have hcube := cube_le_twelve_mul_sum_sq N
  set S := ∑ n ∈ range (N + 1), (n : ℝ) ^ 2
  have hS0 : 0 ≤ S := by positivity
  have hreal : max (-x) 0 ^ 3 ≤ 4 * |μ| ^ 3 + 48 * c ^ 3 + 48 * c ^ 3 * S := by
    have ha := abs_nonneg μ
    have h1 : max (-x) 0 ^ 3 ≤ (y + |μ|) ^ 3 := pow_le_pow_left₀ (le_max_right _ _) hu 3
    have h2 : (y + |μ|) ^ 3 ≤ 4 * (y ^ 3 + |μ| ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg hy0 ha) (sq_nonneg (y - |μ|))]
    have h3 : y ^ 3 ≤ (c * (N + 1)) ^ 3 := pow_le_pow_left₀ hy0 hlt.le 3
    have hc3 : 0 ≤ c ^ 3 := by positivity
    have h4 : (c * (N + 1)) ^ 3 ≤ c ^ 3 * (12 * (1 + S)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcube hc3
    nlinarith
  calc ENNReal.ofReal (max (-x) 0) ^ 3 = ENNReal.ofReal (max (-x) 0 ^ 3) :=
        (ENNReal.ofReal_pow (le_max_right _ _) 3).symm
    _ ≤ ENNReal.ofReal (4 * |μ| ^ 3 + 48 * c ^ 3 + 48 * c ^ 3 * S) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (4 * |μ| ^ 3 + 48 * c ^ 3) + ENNReal.ofReal (48 * c ^ 3) *
          ENNReal.ofReal S := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        rw [← hS]
        gcongr
        exact sum_le_tsum _

/-- The tail sum of [INC-P004, proof of Lemma `lem:three-moments`]: if `E[(X⁻)³] = ∞` under a finite
law `P`, then `∑_n n² P(X ≤ μ - c n) = ∞` for every `c > 0`. -/
lemma tsum_sq_mul_measure_Iic_eq_top {P : Measure ℝ} [IsFiniteMeasure P] {c : ℝ} (hc : 0 < c)
    (μ : ℝ) (h3 : ∫⁻ x, ENNReal.ofReal (max (-x) 0) ^ 3 ∂P = ⊤) :
    ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * P (Set.Iic (μ - c * n)) = ⊤ := by
  by_contra hne
  have hle := lintegral_mono (μ := P) (ofReal_negPart_pow_three_le hc μ)
  have hmeas : ∀ n : ℕ, Measurable fun x ↦ (n : ℝ≥0∞) ^ 2 * (Set.Iic (μ - c * n)).indicator 1 x :=
    fun n ↦ (measurable_one.indicator measurableSet_Iic).const_mul _
  rw [h3, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum fun n ↦ (hmeas n).aemeasurable] at hle
  simp_rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    lintegral_indicator_one measurableSet_Iic] at hle
  exact absurd hle (not_le.2 (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hne)⟩))

/-- Markov's inequality on the negative part of `X - μ`: for `P ∈ 𝒮` and `c > 0`,
`n P(X ≤ μ - c n) ≤ E_P[(X - μ)⁻] / c`. -/
lemma natCast_mul_measureReal_Iic_le {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) {c : ℝ}
    (hc : 0 < c) (μ : ℝ) (n : ℕ) :
    (n : ℝ) * P.real (Set.Iic (μ - c * n)) ≤ (∫ x, max (μ - x) 0 ∂P) / c := by
  have := hP.1
  have hint : Integrable (fun x ↦ max (μ - x) 0) P :=
    ((integrable_const μ).sub hP.2.2).pos_part
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ le_max_right (μ - x) 0)
    hint (c * n)
  have hsub : P.real (Set.Iic (μ - c * n)) ≤ P.real {x | c * n ≤ max (μ - x) 0} :=
    measureReal_mono fun x hx ↦
      show c * n ≤ max (μ - x) 0 from le_max_of_le_left (by linarith [Set.mem_Iic.1 hx])
  have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg hc.le h0)]

/-- One low sample suffices [INC-P004, proof of Lemma `lem:three-moments`, adapted]: for `P ∈ 𝒮`,
`μ ≤ 1` and an i.i.d. sequence `X` of law `P`, with `p = P(X ≤ μ - (1 - μ) n)`,
`ℙ(X̄_n ≤ μ) ≥ 1 - (1 - p)^n`. A sample `X_l ≤ μ - (1 - μ) n`, `l < n`, with the others at most `1`,
gives `∑_{r < n} X_r ≤ n - 1 + μ - (1 - μ) n ≤ n μ`. -/
lemma one_sub_pow_le_measure_mean_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hμ1 : μ ≤ 1)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ν)
    (hind : ProbabilityTheory.iIndepFun X ν) (n : ℕ) :
    1 - (1 - P (Set.Iic (μ - (1 - μ) * n))) ^ n ≤
      ν {ω | (∑ l ∈ range n, X l ω) / (n : ℝ) ≤ μ} := by
  have := hP.1
  set a := μ - (1 - μ) * n with ha
  set B := ⋂ l ∈ range n, X l ⁻¹' Set.Ioi a with hB
  have hBmeas : ν B = (1 - P (Set.Iic a)) ^ n := by
    rw [hB, hind.measure_inter_preimage_eq_mul (range n) (fun _ _ ↦ measurableSet_Ioi)]
    rw [prod_congr rfl fun l _ ↦ ?_, prod_const, card_range]
    rw [← prob_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
    exact (hX l).measure_eq (p := fun x ↦ x ∈ Set.Ioi a) measurableSet_Ioi
  have hle1 : ∀ᵐ ω ∂ν, ∀ l, X l ω ≤ 1 := ae_all_iff.2 fun l ↦
    ((hX l).ae_iff (p := fun x ↦ x ≤ 1) (measurableSet_setOfPred.1 measurableSet_Iic)).2 hP.2.1
  have hae : Bᶜ ≤ᵐ[ν] {ω | (∑ l ∈ range n, X l ω) / (n : ℝ) ≤ μ} := by
    filter_upwards [hle1] with ω hω hωB
    simp only [hB, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, not_forall,
      not_lt] at hωB
    obtain ⟨l, hl, hlow⟩ := hωB
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (mem_range.1 hl))
    have hsum : 1 - X l ω ≤ ∑ r ∈ range n, (1 - X r ω) :=
      single_le_sum (f := fun r ↦ 1 - X r ω) (fun r _ ↦ sub_nonneg.2 (hω r)) hl
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    change (∑ l ∈ range n, X l ω) / (n : ℝ) ≤ μ
    rw [div_le_iff₀ hn]
    nlinarith
  calc 1 - (1 - P (Set.Iic a)) ^ n = 1 - ν B := by rw [hBmeas]
    _ ≤ ν Bᶜ := by
        have h := measure_union_le (μ := ν) B Bᶜ
        rw [Set.union_compl_self, measure_univ] at h
        exact tsub_le_iff_left.2 h
    _ ≤ _ := measure_mono_ae hae

/-- Bernoulli's inequality, in the form used by [INC-P004, proof of Lemma `lem:three-moments`]:
for `p ∈ [0, 1]` and `n p ≤ M`, `n p ≤ (1 + M) (1 - (1 - p)^n)`, from
`(1 - p)^n (1 + n p) ≤ (1 - p)^n (1 + p)^n = (1 - p²)^n ≤ 1`. -/
lemma mul_le_one_add_mul_one_sub_pow {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (hM : n * p ≤ M) : n * p ≤ (1 + M) * (1 - (1 - p) ^ n) := by
  have hb : 1 + n * p ≤ (1 + p) ^ n := one_add_mul_le_pow (by linarith) n
  have hq0 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have hq1 : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hprod : (1 - p) ^ n * (1 + p) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have : (1 - p) ^ n * (1 + n * p) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hb hq0) hprod
  nlinarith

/-- One term of the divergent sum [INC-P004, proof of Lemma `lem:three-moments`]: with
`c = 1 - μ > 0`, `M = E_P[(X - μ)⁻]/c` and `n = s + 1`,
`n² P(X ≤ μ - c n) ≤ (1 + M) n ℙ(X̄_n ≤ μ)`. -/
lemma sq_mul_measure_Iic_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hμ1 : μ < 1)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ν)
    (hind : ProbabilityTheory.iIndepFun X ν) (n : ℕ) :
    (n : ℝ≥0∞) ^ 2 * P (Set.Iic (μ - (1 - μ) * n)) ≤
      ENNReal.ofReal (1 + (∫ x, max (μ - x) 0 ∂P) / (1 - μ)) *
        ((n : ℝ≥0∞) * ν {ω | (∑ l ∈ range n, X l ω) / (n : ℝ) ≤ μ}) := by
  have := hP.1
  have hc : 0 < 1 - μ := sub_pos.2 hμ1
  set M := (∫ x, max (μ - x) 0 ∂P) / (1 - μ)
  set p := P.real (Set.Iic (μ - (1 - μ) * n))
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hreal := mul_le_one_add_mul_one_sub_pow hp0 hp1 n
    (natCast_mul_measureReal_Iic_le hP hc μ n)
  have hPa : P (Set.Iic (μ - (1 - μ) * n)) = ENNReal.ofReal p := (ofReal_measureReal).symm
  have hconv : ENNReal.ofReal (1 - (1 - p) ^ n) = 1 - (1 - P (Set.Iic (μ - (1 - μ) * n))) ^ n := by
    rw [hPa, ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  have hM0 : 0 ≤ 1 + M := by
    have : 0 ≤ M := div_nonneg (integral_nonneg fun x ↦ le_max_right _ _) hc.le
    linarith
  calc (n : ℝ≥0∞) ^ 2 * P (Set.Iic (μ - (1 - μ) * n)) = ENNReal.ofReal (n * (n * p)) := by
        rw [hPa, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal (n * ((1 + M) * (1 - (1 - p) ^ n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _))
    _ = ENNReal.ofReal (1 + M) * ((n : ℝ≥0∞) * ENNReal.ofReal (1 - (1 - p) ^ n)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hM0, ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := by
        rw [hconv]
        gcongr
        exact one_sub_pow_le_measure_mean_le hP hμ1.le hX hind n

/-- [INC-P004, Lemma `lem:three-moments`] Let `P ∈ 𝒮`, `μ < m(P)`, and let `X = (X_1, X_2, …)` be
i.i.d. of law `P` with `E[(X_1⁻)³] = ∞`. Then
`∑_{s ≥ 1} E w_s(X; μ) ≥ ∑_{s ≥ 1} s ℙ(X̄_s ≤ μ) = ∞`.

The proof replaces the paper's Bonferroni and weak-law argument by a simpler one: a single sample
below `μ - (1 - μ) s` already gives `X̄_s ≤ μ`, since the rewards are at most `1`
(`Incognita.P004.sq_mul_measure_Iic_le`), and `∑ s² P(X ≤ μ - (1 - μ) s) = ∞`
(`Incognita.P004.tsum_sq_mul_measure_Iic_eq_top`). -/
theorem three_moments {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    (h3 : ∫⁻ x, ENNReal.ofReal (max (-x) 0) ^ 3 ∂P = ⊤) :
    ∑' s : ℕ, ((s + 1 : ℕ) : ENNReal) *
        ℙ {ω | (∑ l ∈ Finset.range (s + 1), X l ω) / ((s + 1 : ℕ) : ℝ) ≤ μ} ≤
      ∑' s : ℕ, ∫⁻ ω, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ X l ω) ∂ℙ ∧
    ∑' s : ℕ, ((s + 1 : ℕ) : ENNReal) *
        ℙ {ω | (∑ l ∈ Finset.range (s + 1), X l ω) / ((s + 1 : ℕ) : ℝ) ≤ μ} = ⊤ := by
  have := hP.1
  refine ⟨tsum_le_tsum fun s ↦
    mul_measure_le_lintegral_devWeight (fun n ↦ (hX n).aemeasurable) μ (s + 1), ?_⟩
  have hμ1 : μ < 1 := hμ.trans_le (integral_id_le_one hP)
  have htop := tsum_sq_mul_measure_Iic_eq_top (P := P) (sub_pos.2 hμ1) μ h3
  rw [tsum_eq_zero_add' CompleteLattice.summable] at htop
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add] at htop
  by_contra hne
  have hle := (tsum_le_tsum fun s ↦ sq_mul_measure_Iic_le hP hμ1 hX hind (s + 1)).trans_eq
    ENNReal.tsum_mul_left
  rw [htop, top_le_iff] at hle
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne hle

end Incognita.P004
