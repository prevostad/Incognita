/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmTest
public import Incognita.ForMathlib.Topology.Algebra.InfiniteSum.Tail
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # P001, `lem:K2-series`, Step 4: the remainders of the three series

Step 4 of the proof of the frozen statement `Incognita.Statements.P001.twoArm_tc_series`
[INC-P001, Lemma `lem:K2-series`]: the remainders after `J ≥ 1` terms of the three series of
`E[H ∧ S]`, `E_-` and `P_0` are at most `(4 cosh(μb)/b) c_J`, `(1/(2b))(16 c_J + 2g_J/ω_J)` and
`g_J (μ + ω_J)/(b ω_J²)`. This is the last claim of the frozen statement, from its first three
(the sums of the series, Steps 1–3 of the paper's proof, not proved yet: they need the
eigenfunction expansion of the density of Brownian motion killed at `±b`).

* The two tail sums: `sum_range_inv_tcFreq_pow_three_le` (`∑_{j ≥ J} ω_j^{-3} ≤ c_J`, by
  telescoping: `(2k + 1)^{-3} ≤ ((2k - 1)^{-2} - (2k + 1)^{-2})/4`, the paper's comparison with
  `∫_{J-1}^∞ (2x + 1)^{-3} dx`) and `sum_range_exp_tcFreq_le` (`∑_{j ≥ J} e^{-ω_j² S/2} ≤ g_J`,
  geometric series, from `ω_j² - ω_J² ≥ 2ω_J (j - J)π/b`).
* The bounds on the terms: `abs_tcClockTerm_le`, `abs_tcExitTerm_le` (with `tcRho_nonneg`,
  `tcRho_le`), `abs_tcEndTerm_le`.
* The remainders: `abs_sub_sum_tcClockTerm_le`, `abs_sub_sum_tcExitTerm_le`,
  `abs_sub_sum_tcEndTerm_le`, and `twoArm_tc_series_remainders`, the last claim of the frozen
  statement from the first three (with `μ = 2v`).
-/

@[expose] public section

open Finset Real

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

variable {b : ℝ}

/-! ### The frequencies -/

lemma tcFreq_pos (hb : 0 < b) (j : ℕ) : 0 < tcFreq b j := by
  unfold tcFreq
  positivity

/-- `ω_{j+J} = ω_J + jπ/b`. -/
lemma tcFreq_add (hb : 0 < b) (j J : ℕ) : tcFreq b (j + J) = tcFreq b J + j * π / b := by
  unfold tcFreq
  push_cast
  field_simp
  ring

lemma tcFreq_le_tcFreq (hb : 0 < b) {J j : ℕ} (h : J ≤ j) : tcFreq b J ≤ tcFreq b j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [tcFreq_add hb]
  have : 0 ≤ (i : ℝ) * π / b := by positivity
  linarith

/-- `ω_k^{-3} = (2b/π)³ (2k + 1)^{-3}`. -/
lemma one_div_tcFreq_pow_three (hb : 0 < b) (k : ℕ) :
    1 / tcFreq b k ^ 3 = (2 * b / π) ^ 3 * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
  unfold tcFreq
  field_simp

/-! ### The two tail sums -/

/-- The telescoping comparison `(x + 2)^{-3} ≤ (x^{-2} - (x + 2)^{-2})/4` for `x > 0`. -/
lemma one_div_add_two_pow_three_le {x : ℝ} (hx : 0 < x) :
    1 / (x + 2) ^ 3 ≤ 1 / 4 * (1 / x ^ 2 - 1 / (x + 2) ^ 2) := by
  have e : 1 / 4 * (1 / x ^ 2 - 1 / (x + 2) ^ 2) = (x + 1) / (x ^ 2 * (x + 2) ^ 2) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (x + 2)) (by linarith : (0 : ℝ) ≤ 3 * x + 2)]

/-- [INC-P001, proof of Lemma `lem:K2-series`, Step 4] `∑_{j ≥ J} ω_j^{-3} ≤ c_J` for `J ≥ 1`
(partial sums). -/
lemma sum_range_inv_tcFreq_pow_three_le (hb : 0 < b) {J : ℕ} (hJ : 1 ≤ J) (n : ℕ) :
    ∑ j ∈ range n, 1 / tcFreq b (j + J) ^ 3 ≤ tcRemC b J := by
  set d : ℕ → ℝ := fun i ↦ 2 * ((i : ℝ) + J) - 1 with hd
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    simp only [hd]
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    linarith
  have hterm : ∀ i, 1 / tcFreq b (i + J) ^ 3 ≤
      (2 * b / π) ^ 3 * (1 / 4 * (1 / d i ^ 2 - 1 / d (i + 1) ^ 2)) := fun i ↦ by
    rw [one_div_tcFreq_pow_three hb]
    have e1 : 2 * (((i + J : ℕ)) : ℝ) + 1 = d i + 2 := by
      simp only [hd]
      push_cast
      ring
    have e2 : d (i + 1) = d i + 2 := by
      simp only [hd]
      push_cast
      ring
    rw [e1, e2]
    gcongr
    exact one_div_add_two_pow_three_le (hd_pos i)
  calc ∑ j ∈ range n, 1 / tcFreq b (j + J) ^ 3
      ≤ ∑ i ∈ range n, (2 * b / π) ^ 3 * (1 / 4 * (1 / d i ^ 2 - 1 / d (i + 1) ^ 2)) :=
        sum_le_sum fun i _ ↦ hterm i
    _ = (2 * b / π) ^ 3 * (1 / 4 * (1 / d 0 ^ 2 - 1 / d n ^ 2)) := by
        rw [← mul_sum, ← mul_sum, sum_range_sub' (fun i ↦ 1 / d i ^ 2)]
    _ ≤ (2 * b / π) ^ 3 * (1 / 4 * (1 / d 0 ^ 2)) := by
        have : 0 ≤ 1 / d n ^ 2 := by positivity
        gcongr
        linarith
    _ = tcRemC b J := by
        simp only [tcRemC, hd]
        push_cast
        rw [zero_add]
        field_simp

/-- [INC-P001, proof of Lemma `lem:K2-series`, Step 4] `∑_{j ≥ J} e^{-ω_j² S/2} ≤ g_J` for
`S > 0` (partial sums): `e^{-ω_{J+j}² S/2} ≤ e^{-ω_J² S/2} r^j` with `r = e^{-πω_J S/b}`. -/
lemma sum_range_exp_tcFreq_le (hb : 0 < b) {S : ℝ} (hS : 0 < S) (J n : ℕ) :
    ∑ j ∈ range n, exp (-tcFreq b (j + J) ^ 2 * S / 2) ≤ tcRemG b S J := by
  set r := exp (-π * tcFreq b J * S / b) with hr
  have hωJ := tcFreq_pos hb J
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, exp_lt_one_iff]
    have : 0 < π * tcFreq b J * S / b := by positivity
    have e : -π * tcFreq b J * S / b = -(π * tcFreq b J * S / b) := by ring
    linarith
  have hterm : ∀ j : ℕ, exp (-tcFreq b (j + J) ^ 2 * S / 2) ≤
      exp (-tcFreq b J ^ 2 * S / 2) * r ^ j := fun j ↦ by
    rw [hr, ← exp_natCast_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [tcFreq_add hb]
    have hc : 0 ≤ (j : ℝ) * π / b := by positivity
    have e : -(tcFreq b J + j * π / b) ^ 2 * S / 2 = -tcFreq b J ^ 2 * S / 2 +
        j * (-π * tcFreq b J * S / b) - ((j : ℝ) * π / b) ^ 2 * S / 2 := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ ((j : ℝ) * π / b) ^ 2 * S / 2 := by positivity
    linarith
  calc ∑ j ∈ range n, exp (-tcFreq b (j + J) ^ 2 * S / 2)
      ≤ ∑ j ∈ range n, exp (-tcFreq b J ^ 2 * S / 2) * r ^ j := sum_le_sum fun j _ ↦ hterm j
    _ = exp (-tcFreq b J ^ 2 * S / 2) * ∑ j ∈ Ico 0 n, r ^ j := by
        rw [← mul_sum, range_eq_Ico]
    _ ≤ exp (-tcFreq b J ^ 2 * S / 2) * (r ^ 0 / (1 - r)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = tcRemG b S J := by
        rw [tcRemG, pow_zero, ← hr]
        ring

/-! ### The bounds on the terms -/

/-- The term `j` of the series of `E[H ∧ S]` is at most `(4 cosh(μb)/b) ω_j^{-3}`. -/
lemma abs_tcClockTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) (μ : ℝ) (j : ℕ) :
    |tcClockTerm μ b S j| ≤ 4 * cosh (μ * b) / b * (1 / tcFreq b j ^ 3) := by
  set ω := tcFreq b j
  have hω : 0 < ω := tcFreq_pos hb j
  set e := exp (-((ω ^ 2 + μ ^ 2) / 2) * S)
  have he0 : 0 < e := exp_pos _
  have he1 : e ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have : 0 ≤ (ω ^ 2 + μ ^ 2) / 2 * S := by positivity
    linarith
  have hD : ω ^ 4 ≤ (μ ^ 2 + ω ^ 2) ^ 2 := by nlinarith [sq_nonneg μ, sq_nonneg ω]
  have hc : 0 < 2 * cosh (μ * b) / b := by positivity
  have hinner : |(-1) ^ j * 2 * ω * (1 - e) / (μ ^ 2 + ω ^ 2) ^ 2| ≤ 2 / ω ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_two, abs_of_pos hω, abs_of_nonneg (by linarith : 0 ≤ 1 - e),
      abs_of_pos (by positivity : 0 < (μ ^ 2 + ω ^ 2) ^ 2)]
    calc 2 * ω * (1 - e) / (μ ^ 2 + ω ^ 2) ^ 2 ≤ 2 * ω * 1 / ω ^ 4 := by
          gcongr
          linarith
      _ = 2 / ω ^ 3 := by
          field_simp
  calc |tcClockTerm μ b S j|
      = 2 * cosh (μ * b) / b * |(-1) ^ j * 2 * ω * (1 - e) / (μ ^ 2 + ω ^ 2) ^ 2| := by
        rw [tcClockTerm, abs_mul, abs_of_pos hc]
    _ ≤ 2 * cosh (μ * b) / b * (2 / ω ^ 3) := by gcongr
    _ = 4 * cosh (μ * b) / b * (1 / ω ^ 3) := by ring

/-- `ϱ(a) ≥ 0` for `a > 0`. -/
lemma tcRho_nonneg (S : ℝ) {a : ℝ} (ha : 0 < a) : 0 ≤ tcRho S a := by
  have h1 : exp (-a * S) * (1 + a * S) ≤ 1 := by
    have := add_one_le_exp (a * S)
    calc exp (-a * S) * (1 + a * S) ≤ exp (-a * S) * exp (a * S) := by
          gcongr
          linarith
      _ = 1 := by rw [← exp_add]; simp
  unfold tcRho
  have : 0 ≤ 4 * (1 - exp (-a * S) * (1 + a * S)) / a ^ 2 := by
    apply div_nonneg _ (sq_nonneg a)
    linarith
  have : 0 ≤ exp (-a * S) / a := by positivity
  linarith

/-- `ϱ(a) ≤ 2e^{-ω² S/2}/ω² + 16/ω⁴` for `a ≥ ω²/2 > 0`, `S ≥ 0`. -/
lemma tcRho_le {S a ω : ℝ} (hS : 0 ≤ S) (hω : 0 < ω) (ha : ω ^ 2 / 2 ≤ a) :
    tcRho S a ≤ 2 * exp (-ω ^ 2 * S / 2) / ω ^ 2 + 16 / ω ^ 4 := by
  have hω2 : 0 < ω ^ 2 / 2 := by positivity
  have ha0 : 0 < a := hω2.trans_le ha
  have hexp : exp (-a * S) ≤ exp (-ω ^ 2 * S / 2) := by
    refine exp_le_exp.2 ?_
    have : ω ^ 2 / 2 * S ≤ a * S := mul_le_mul_of_nonneg_right ha hS
    linarith
  have h1 : exp (-a * S) / a ≤ 2 * exp (-ω ^ 2 * S / 2) / ω ^ 2 := by
    calc exp (-a * S) / a ≤ exp (-ω ^ 2 * S / 2) / (ω ^ 2 / 2) := by gcongr
      _ = 2 * exp (-ω ^ 2 * S / 2) / ω ^ 2 := by field_simp
  have h2 : 4 * (1 - exp (-a * S) * (1 + a * S)) / a ^ 2 ≤ 16 / ω ^ 4 := by
    have : 0 ≤ exp (-a * S) * (1 + a * S) := by
      have : 0 ≤ a * S := mul_nonneg ha0.le hS
      positivity
    calc 4 * (1 - exp (-a * S) * (1 + a * S)) / a ^ 2 ≤ 4 * 1 / (ω ^ 2 / 2) ^ 2 := by
          gcongr
          linarith
      _ = 16 / ω ^ 4 := by field_simp; ring
  unfold tcRho
  linarith

/-- The term `j` of the series of `E_-` is at most `(1/(2b))(16 ω_j^{-3} + 2e^{-ω_j² S/2}/ω_j)`
for `μ ≥ 0`. -/
lemma abs_tcExitTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) :
    |tcExitTerm μ b S j| ≤
      1 / (2 * b) *
        (16 * (1 / tcFreq b j ^ 3) + 2 * (exp (-tcFreq b j ^ 2 * S / 2) / tcFreq b j)) := by
  set ω := tcFreq b j
  have hω : 0 < ω := tcFreq_pos hb j
  set a := (ω ^ 2 + μ ^ 2) / 2
  have ha : ω ^ 2 / 2 ≤ a := by have := sq_nonneg μ; simp only [a]; linarith
  have ha0 : 0 < a := (by positivity : 0 < ω ^ 2 / 2).trans_le ha
  have hρ0 := tcRho_nonneg S ha0
  have hρ := tcRho_le hS hω ha
  have hm : exp (-μ * b) ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have : 0 ≤ μ * b := mul_nonneg hμ hb.le
    linarith
  have hb2 : 0 < 2 * b := by positivity
  calc |tcExitTerm μ b S j| = exp (-μ * b) / (2 * b) * (ω * tcRho S a) := by
        rw [tcExitTerm, abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, abs_of_pos hω, abs_of_nonneg hρ0]
    _ ≤ 1 / (2 * b) * (ω * (2 * exp (-ω ^ 2 * S / 2) / ω ^ 2 + 16 / ω ^ 4)) := by
        gcongr
    _ = 1 / (2 * b) * (16 * (1 / ω ^ 3) + 2 * (exp (-ω ^ 2 * S / 2) / ω)) := by
        field_simp
        ring

/-- The term `j ≥ J` of the series of `P_0` is at most `(1/b) e^{-ω_j² S/2} (μ + ω_J)/ω_J²` for
`μ ≥ 0`: `(μ + ω)/ω²` decreases in `ω`. -/
lemma abs_tcEndTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) {μ : ℝ} (hμ : 0 ≤ μ) {J j : ℕ}
    (hj : J ≤ j) :
    |tcEndTerm μ b S j| ≤
      1 / b * (exp (-tcFreq b j ^ 2 * S / 2) * ((μ + tcFreq b J) / tcFreq b J ^ 2)) := by
  set ω := tcFreq b j
  set ωJ := tcFreq b J
  have hω : 0 < ω := tcFreq_pos hb j
  have hωJ : 0 < ωJ := tcFreq_pos hb J
  have hJj : ωJ ≤ ω := tcFreq_le_tcFreq hb hj
  have hm : exp (-μ * b) ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have : 0 ≤ μ * b := mul_nonneg hμ hb.le
    linarith
  have hm2 : exp (-μ ^ 2 * S / 2) ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have : 0 ≤ μ ^ 2 * S := by positivity
    linarith
  have hnum : |μ + (-1) ^ j * ω * exp (-μ * b)| ≤ μ + ω := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hμ, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hω, abs_of_pos (exp_pos _)]
    have : ω * exp (-μ * b) ≤ ω * 1 := by gcongr
    linarith
  have hdec : (μ + ω) / (μ ^ 2 + ω ^ 2) ≤ (μ + ωJ) / ωJ ^ 2 := by
    calc (μ + ω) / (μ ^ 2 + ω ^ 2) ≤ (μ + ω) / ω ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg μ])
      _ = μ / ω ^ 2 + 1 / ω := by field_simp
      _ ≤ μ / ωJ ^ 2 + 1 / ωJ := by gcongr
      _ = (μ + ωJ) / ωJ ^ 2 := by field_simp
  have hE := exp_pos (-ω ^ 2 * S / 2)
  calc |tcEndTerm μ b S j|
      = exp (-μ ^ 2 * S / 2) / b * (exp (-ω ^ 2 * S / 2) *
          (|μ + (-1) ^ j * ω * exp (-μ * b)| / (μ ^ 2 + ω ^ 2))) := by
        rw [tcEndTerm, abs_mul, abs_of_pos (by positivity : 0 < exp (-μ ^ 2 * S / 2) / b)]
        congr 1
        rw [abs_div, abs_mul, abs_of_pos hE, abs_of_pos (by positivity : 0 < μ ^ 2 + ω ^ 2)]
        ring
    _ ≤ 1 / b * (exp (-ω ^ 2 * S / 2) * ((μ + ω) / (μ ^ 2 + ω ^ 2))) := by
        gcongr
    _ ≤ 1 / b * (exp (-ω ^ 2 * S / 2) * ((μ + ωJ) / ωJ ^ 2)) := by
        gcongr

/-! ### The remainders -/

/-- [INC-P001, Lemma `lem:K2-series`, remainder of `E[H ∧ S]`] If `∑_j tcClockTerm μ b S j = x`,
the remainder after `J ≥ 1` terms is at most `(4 cosh(μb)/b) c_J`. -/
lemma abs_sub_sum_tcClockTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) {μ x : ℝ}
    (hx : HasSum (tcClockTerm μ b S) x) {J : ℕ} (hJ : 1 ≤ J) :
    |x - ∑ j ∈ range J, tcClockTerm μ b S j| ≤ 4 * cosh (μ * b) / b * tcRemC b J := by
  refine abs_sub_sum_range_le_of_hasSum hx J (fun j _ ↦ abs_tcClockTerm_le hb hS μ j) fun n ↦ ?_
  rw [← mul_sum]
  have : 0 ≤ 4 * cosh (μ * b) / b := by positivity
  gcongr
  exact sum_range_inv_tcFreq_pow_three_le hb hJ n

/-- [INC-P001, Lemma `lem:K2-series`, remainder of `E_-`] If
`1/(1 + e^{2μb}) + ∑_j tcExitTerm μ b S j = x` and `μ ≥ 0`, the remainder after `J ≥ 1` terms is
at most `(1/(2b))(16 c_J + 2g_J/ω_J)`. -/
lemma abs_sub_sum_tcExitTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 < S) {μ x : ℝ} (hμ : 0 ≤ μ)
    (hx : HasSum (tcExitTerm μ b S) (x - 1 / (1 + exp (2 * μ * b)))) {J : ℕ} (hJ : 1 ≤ J) :
    |x - (1 / (1 + exp (2 * μ * b)) + ∑ j ∈ range J, tcExitTerm μ b S j)| ≤
      1 / (2 * b) * (16 * tcRemC b J + 2 * tcRemG b S J / tcFreq b J) := by
  rw [← sub_sub]
  refine abs_sub_sum_range_le_of_hasSum hx J (fun j _ ↦ abs_tcExitTerm_le hb hS.le hμ j)
    fun n ↦ ?_
  have hωJ := tcFreq_pos hb J
  rw [← mul_sum]
  have : 0 ≤ 1 / (2 * b) := by positivity
  gcongr
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_div_assoc]
  gcongr
  · exact sum_range_inv_tcFreq_pow_three_le hb hJ n
  · calc ∑ i ∈ range n, exp (-tcFreq b (i + J) ^ 2 * S / 2) / tcFreq b (i + J)
        ≤ ∑ i ∈ range n, exp (-tcFreq b (i + J) ^ 2 * S / 2) / tcFreq b J := by
          gcongr with i
          exact tcFreq_le_tcFreq hb (Nat.le_add_left J i)
      _ = (∑ i ∈ range n, exp (-tcFreq b (i + J) ^ 2 * S / 2)) / tcFreq b J := by
          rw [sum_div]
      _ ≤ tcRemG b S J / tcFreq b J := by
          gcongr
          exact sum_range_exp_tcFreq_le hb hS J n

/-- [INC-P001, Lemma `lem:K2-series`, remainder of `P_0`] If `∑_j tcEndTerm μ b S j = x` and
`μ ≥ 0`, the remainder after `J` terms is at most `g_J (μ + ω_J)/(b ω_J²)`. -/
lemma abs_sub_sum_tcEndTerm_le (hb : 0 < b) {S : ℝ} (hS : 0 < S) {μ x : ℝ} (hμ : 0 ≤ μ)
    (hx : HasSum (tcEndTerm μ b S) x) (J : ℕ) :
    |x - ∑ j ∈ range J, tcEndTerm μ b S j| ≤
      tcRemG b S J * (μ + tcFreq b J) / (b * tcFreq b J ^ 2) := by
  refine abs_sub_sum_range_le_of_hasSum hx J (fun j hj ↦ abs_tcEndTerm_le hb hS.le hμ hj)
    fun n ↦ ?_
  have hωJ := tcFreq_pos hb J
  have hc : 0 ≤ (μ + tcFreq b J) / tcFreq b J ^ 2 := by positivity
  calc ∑ i ∈ range n, 1 / b * (exp (-tcFreq b (i + J) ^ 2 * S / 2) *
        ((μ + tcFreq b J) / tcFreq b J ^ 2))
      = 1 / b * ((μ + tcFreq b J) / tcFreq b J ^ 2) *
          ∑ i ∈ range n, exp (-tcFreq b (i + J) ^ 2 * S / 2) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ 1 / b * ((μ + tcFreq b J) / tcFreq b J ^ 2) * tcRemG b S J := by
        gcongr
        exact sum_range_exp_tcFreq_le hb hS J n
    _ = tcRemG b S J * (μ + tcFreq b J) / (b * tcFreq b J ^ 2) := by
        field_simp

/-- [INC-P001, Lemma `lem:K2-series`, last claim, from the first three] Let `b > 0`, `S > 0`,
`v ≥ 0`. If the three series sum to `x_C`, `x_E - 1/(1 + e^{2μb})` and `x_P` (`μ = 2v`), their
remainders after `J ≥ 1` terms are at most `(4 cosh(μb)/b) c_J`, `(1/(2b))(16 c_J + 2g_J/ω_J)`
and `g_J (μ + ω_J)/(b ω_J²)`. With `x_C = E[H ∧ S]`, `x_E = E_-` and `x_P = P_0` (the first three
claims of the frozen statement `Incognita.Statements.P001.twoArm_tc_series`, not proved yet),
this is its last claim, in its form. -/
theorem twoArm_tc_series_remainders (hb : 0 < b) {S : ℝ} (hS : 0 < S) {v : ℝ} (hv : 0 ≤ v)
    {xC xE xP : ℝ} (hC : HasSum (tcClockTerm (2 * v) b S) xC)
    (hE : HasSum (tcExitTerm (2 * v) b S) (xE - 1 / (1 + exp (2 * (2 * v) * b))))
    (hP : HasSum (tcEndTerm (2 * v) b S) xP) (J : ℕ) (hJ : 1 ≤ J) :
    |xC - ∑ j ∈ range J, tcClockTerm (2 * v) b S j| ≤ 4 * cosh (2 * v * b) / b * tcRemC b J ∧
    |xE - (1 / (1 + exp (2 * (2 * v) * b)) + ∑ j ∈ range J, tcExitTerm (2 * v) b S j)| ≤
      1 / (2 * b) * (16 * tcRemC b J + 2 * tcRemG b S J / tcFreq b J) ∧
    |xP - ∑ j ∈ range J, tcEndTerm (2 * v) b S j| ≤
      tcRemG b S J * (2 * v + tcFreq b J) / (b * tcFreq b J ^ 2) := by
  have hμ : 0 ≤ 2 * v := by linarith
  exact ⟨abs_sub_sum_tcClockTerm_le hb hS.le hC hJ, abs_sub_sum_tcExitTerm_le hb hS hμ hE hJ,
    abs_sub_sum_tcEndTerm_le hb hS hμ hP J⟩

end Incognita.P001
