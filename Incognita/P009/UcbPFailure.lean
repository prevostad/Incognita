/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Sums
public import Incognita.P009.Crossing
public import Incognita.P009.ElementarySums
public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:2b-pf`: the failure term of `UCB-P`

The level of `UCB-P` at the count `n` is `Λ_n = min {L, ℓ_C + c₀ L / n}`, with `L = log T` and
`ℓ_C = L - (3/2 + p) log L - κ`; `b_n = √(2 Λ_n)`, `b_C = √(2 ℓ_C)`.

* `measureReal_exists_crossing_le_sum`: the union bound for the crossings of a boundary
  `-γ n - b_n √n`, `n ≤ T`, that depends on the count;
* `sum_Ico_rpow_mul_exp_neg_sqrt_le`: `∑_{2 ≤ k ≤ N} k^q e^{-c √k} ≤ 2^q · 2 Γ(2q + 2) / c^{2q + 2}`
  for every `q ≥ 0`;
* `mul_exp_neg_ucbpLevel_le`: `T e^{-Λ_k}` is at most `1`, plus `M k^{p/2}` for `k ≥ 2`;
* `ucbp_failure_cost`: the sum of the Gaussian tails, times `(Δ² / 2) T`;
* `ucbP_failure_term`: the frozen statement of [INC-P009, Lemma `lem:2b-pf`].
-/

@[expose] public section

open MeasureTheory Real Set Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf cdf_nonneg HasLaw iIndepFun)

namespace Incognita.P009

/-- **The union bound** [INC-P009, proof of Lemma `lem:2b-pf`, Step 1]: for a walk with `𝒩(0, 1)`
steps and a boundary `b_n` that depends on the count,
`P(∃ n ∈ [1, T], S_n ≤ -γ n - b_n √n) ≤ ∑_{k = 1}^T Φ̄(b_k + γ √k)`. -/
lemma measureReal_exists_crossing_le_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hξind : iIndepFun ξ P) (b : ℕ → ℝ) (γ : ℝ) (T : ℕ) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
        ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b n * √(n : ℝ)} ≤
      ∑ j ∈ Finset.range T, cdf (gaussianReal 0 1) (-(b (j + 1) + γ * √((j : ℝ) + 1))) := by
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b n * √(n : ℝ)} ⊆
      ⋃ j ∈ Finset.range T, {ω | ∑ i ∈ Finset.range (j + 1), ξ i ω ≤
        -γ * ((j + 1 : ℕ) : ℝ) - b (j + 1) * √((j + 1 : ℕ) : ℝ)} := by
    rintro ω ⟨n, hn, hnT, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [measureReal_sum_range_le hξind hξ (Nat.succ_ne_zero j)]
  congr 1
  push_cast
  have hs : 0 < √((j : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hs2 : ((j : ℝ) + 1) = √((j : ℝ) + 1) ^ 2 := (sq_sqrt (by positivity)).symm
  rw [div_eq_iff hs.ne']
  linear_combination (-γ) * hs2

/-- [INC-P009, proof of Lemma `lem:2b-pf`, Step 3] For `c > 0` and `q ≥ 0`,
`∑_{k = 2}^N k^q e^{-c √k} ≤ 2^q · 2 Γ(2q + 2) / c^{2q + 2}`: for `j = k - 1 ≥ 1`,
`k^q ≤ 2^q x^q` and `e^{-c √k} ≤ e^{-c √x}` on `[j, j + 1]`. -/
lemma sum_Ico_rpow_mul_exp_neg_sqrt_le {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (N : ℕ) :
    ∑ j ∈ Finset.Ico 1 N, ((j : ℝ) + 1) ^ q * exp (-(c * √((j : ℝ) + 1))) ≤
      2 ^ q * (2 * Gamma (2 * q + 2) / c ^ (2 * q + 2)) := by
  set g : ℝ → ℝ := fun x ↦ x ^ q * exp (-c * x ^ (1 / 2 : ℝ)) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) hc
  have hgnn : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx ↦ mul_nonneg (rpow_nonneg hx q) (exp_pos _).le
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb ↦ by
    refine intervalIntegrable_iff.mpr (hgi.mono_set fun x hx ↦ ?_)
    rw [uIoc, mem_Ioc] at hx
    exact lt_of_le_of_lt (le_min ha hb) hx.1
  have hterm : ∀ j ∈ Finset.Ico 1 N, ((j : ℝ) + 1) ^ q * exp (-(c * √((j : ℝ) + 1))) ≤
      2 ^ q * ∫ x in (j : ℝ)..(j + 1 : ℕ), g x := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [← intervalIntegral.integral_const_mul, Nat.cast_add, Nat.cast_one]
    calc ((j : ℝ) + 1) ^ q * exp (-(c * √((j : ℝ) + 1)))
        = ∫ _ in (j : ℝ)..j + 1, ((j : ℝ) + 1) ^ q * exp (-(c * √((j : ℝ) + 1))) := by simp
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (by linarith) (by simp)
          ((hii _ _ (by linarith) (by linarith)).const_mul _) fun x hx ↦ ?_
        have hx0 : 0 ≤ x := by linarith [hx.1]
        rw [← mul_assoc, ← mul_rpow zero_le_two hx0, ← sqrt_eq_rpow, neg_mul]
        have h1 : (j : ℝ) + 1 ≤ 2 * x := by linarith [hx.1]
        have h2 : √x ≤ √((j : ℝ) + 1) := sqrt_le_sqrt hx.2
        gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← integral_rpow_mul_exp_neg_mul_sqrt hc (by linarith : -1 < q)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.lt_or_ge N 1 with hN | hN
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hgnn x (le_of_lt hx)
  rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ ↦ (n : ℝ)) hN
    fun k _ ↦ hii _ _ (Nat.cast_nonneg k) (Nat.cast_nonneg _),
    intervalIntegral.integral_of_le (by exact_mod_cast hN)]
  refine setIntegral_mono_set hgi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hgnn x (le_of_lt hx))
    (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc ((1 : ℕ) : ℝ) N) ↦ ?_)
  exact lt_trans (by norm_num) hx.1

/-- [INC-P009, proof of Lemma `lem:2b-pf`, Step 2] The two regimes of counts: with `L = log T` and
`ℓ_C = L - (3/2 + p) log L - κ`, if `L - ℓ_C ≤ c₀ L`, then `T e^{-Λ_k}` is at most `1`, plus, for
`k ≥ 2`, `e^κ L^{3/2 + p} (p / (2 e c₀ L))^{p/2} k^{p/2}` (`k = j + 1`). -/
lemma mul_exp_neg_ucbpLevel_le {p κ c₀ : ℝ} (hp : 0 ≤ p) (hc₀ : 0 < c₀) {T : ℕ}
    (hL : 0 < log T) (h : log T - (log T - (3 / 2 + p) * log (log T) - κ) ≤ c₀ * log T) (j : ℕ) :
    T * exp (-ucbpLevel p κ c₀ T (j + 1)) ≤
      1 + if 1 ≤ j then exp κ * log T ^ (3 / 2 + p) *
        (p / 2 / (c₀ * log T * exp 1)) ^ (p / 2) * ((j : ℝ) + 1) ^ (p / 2) else 0 := by
  have hT : (0 : ℝ) < T := by
    rcases (Nat.cast_nonneg (α := ℝ) T).eq_or_lt with h0 | h0
    · rw [← h0, log_zero] at hL; exact absurd hL (lt_irrefl _)
    · exact h0
  have hone : T * exp (-log T) = 1 := by rw [exp_neg, exp_log hT, mul_inv_cancel₀ hT.ne']
  set L := log (T : ℝ) with hLdef
  have hrest : (0 : ℝ) ≤ if 1 ≤ j then exp κ * L ^ (3 / 2 + p) *
      (p / 2 / (c₀ * L * exp 1)) ^ (p / 2) * ((j : ℝ) + 1) ^ (p / 2) else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  rw [ucbpLevel, ← hLdef]
  rcases le_total L (L - (3 / 2 + p) * log L - κ + c₀ * L / (j + 1 : ℕ)) with h1 | h1
  · rw [min_eq_left h1, hone]; linarith
  rw [min_eq_right h1]
  split_ifs with hj
  · have hexp : T * exp (-(L - (3 / 2 + p) * log L - κ + c₀ * L / (j + 1 : ℕ))) =
        exp κ * L ^ (3 / 2 + p) * exp (-(c₀ * L / (j + 1 : ℕ))) := by
      rw [show -(L - (3 / 2 + p) * log L - κ + c₀ * L / (j + 1 : ℕ)) =
        -L + (κ + log L * (3 / 2 + p) + -(c₀ * L / (j + 1 : ℕ))) by ring, exp_add, ← mul_assoc,
        hone, one_mul, exp_add, exp_add, rpow_def_of_pos hL]
    have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    -- `v^q e^{-v} ≤ (q / e)^q` at `v = c₀ L / k`
    have hmax : exp (-(c₀ * L / (j + 1 : ℕ))) ≤
        (p / 2 / (c₀ * L * exp 1)) ^ (p / 2) * ((j : ℝ) + 1) ^ (p / 2) := by
      push_cast
      rcases hp.eq_or_lt with rfl | hp
      · simpa using (by positivity : 0 ≤ c₀ * L / ((j : ℝ) + 1))
      have h2 := BatchedBandits.rpow_mul_exp_neg_mul_le (s := ((j : ℝ) + 1)⁻¹) (by positivity)
        (mul_pos hc₀ hL) (half_pos hp)
      rw [inv_rpow hk.le, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv] at h2
      exact h2.trans_eq (mul_comm _ _)
    rw [hexp, mul_assoc (exp κ * L ^ (3 / 2 + p))]
    have := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ exp κ * L ^ (3 / 2 + p))
    linarith
  · -- the count `1` has the level `log T`
    obtain rfl : j = 0 := by omega
    have : L ≤ L - (3 / 2 + p) * log L - κ + c₀ * L / (0 + 1 : ℕ) := by
      simp only [zero_add, Nat.cast_one, div_one]; linarith
    rw [← le_antisymm this h1, hone, add_zero]

/-- [INC-P009, proof of Lemma `lem:2b-pf`] **The failure cost of `UCB-P`**: with `L = log T`,
`ℓ_C ≥ L / 2`, `n_r = c₀ L / (L - ℓ_C) ≥ 2` and `b_k = √(2 Λ_k)`,
`(Δ² / 2) T ∑_{k = 1}^T Φ̄(b_k + (Δ / 2) √k) ≤ 4 / (√(2π) b_C³) + B_F Δ^{-p}`. -/
lemma ucbp_failure_cost {p κ c₀ : ℝ} (hp : 0 ≤ p) (hc₀ : 0 < c₀) {T : ℕ} (hT : 3 ≤ T) :
    let L := log T
    let ℓC := L - (3 / 2 + p) * log L - κ
    let BF := exp κ * (p / (2 * exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) *
      Gamma (p + 2) * 2 ^ (p + 2) / √(2 * π)
    L / 2 ≤ ℓC → 2 ≤ c₀ * L / (L - ℓC) → ∀ Δ : ℝ, 0 < Δ →
      Δ ^ 2 / 2 * T * ∑ j ∈ Finset.range T, cdf (gaussianReal 0 1)
          (-(√(2 * ucbpLevel p κ c₀ T (j + 1)) + Δ / 2 * √((j : ℝ) + 1))) ≤
        4 / (√(2 * π) * √(2 * ℓC) ^ 3) + BF * Δ ^ (-p) := by
  intro L ℓC BF h1 h2 Δ hΔ
  have hL : 0 < L := log_pos (by exact_mod_cast (by omega : 1 < T))
  have hℓ : 0 < ℓC := by linarith
  -- `n_r ≥ 2` gives `0 < L - ℓ_C ≤ c₀ L`
  have hD : 0 < L - ℓC := by
    by_contra h
    linarith [div_nonpos_of_nonneg_of_nonpos (mul_pos hc₀ hL).le (not_lt.1 h)]
  have hD' : L - ℓC ≤ c₀ * L := by
    rw [le_div_iff₀ hD] at h2; linarith
  set b := √(2 * ℓC) with hbdef
  have hb : 0 < b := sqrt_pos.2 (by linarith)
  have hb2 : b ^ 2 = 2 * ℓC := sq_sqrt (by linarith)
  set ξ := b * (Δ / 2) with hξdef
  have hξ : 0 < ξ := by positivity
  have hπ : 0 < √(2 * π) := by positivity
  set M := exp κ * L ^ (3 / 2 + p) * (p / 2 / (c₀ * L * exp 1)) ^ (p / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  -- Step 1: each tail, with the exponent at the constant level
  have hterm : ∀ j ∈ Finset.range T, T * cdf (gaussianReal 0 1)
      (-(√(2 * ucbpLevel p κ c₀ T (j + 1)) + Δ / 2 * √((j : ℝ) + 1))) ≤
      (√(2 * π) * b)⁻¹ * ((1 + if 1 ≤ j then M * ((j : ℝ) + 1) ^ (p / 2) else 0) *
        exp (-(ξ * √((j : ℝ) + 1)))) := by
    intro j _
    have hlev : ℓC ≤ ucbpLevel p κ c₀ T (j + 1) :=
      le_min (by linarith) (by
        have : 0 ≤ c₀ * L / (j + 1 : ℕ) := by positivity
        simp only [ℓC, L] at this ⊢
        linarith)
    have hle := mul_exp_neg_ucbpLevel_le (κ := κ) hp hc₀ hL hD' j
    set v := ucbpLevel p κ c₀ T (j + 1)
    have hbv : b ≤ √(2 * v) := sqrt_le_sqrt (by linarith)
    have hv : 0 < √(2 * v) := hb.trans_le hbv
    have hφ : gaussianPDFReal 0 1 √(2 * v) = (√(2 * π))⁻¹ * exp (-v) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, sq_sqrt (by linarith),
        mul_div_cancel_left₀ _ two_ne_zero]
    have hu : 0 ≤ Δ / 2 * √((j : ℝ) + 1) := by positivity
    calc _ ≤ T * (gaussianPDFReal 0 1 √(2 * v) / √(2 * v) *
          exp (-(√(2 * v) * (Δ / 2 * √((j : ℝ) + 1))))) := by
          gcongr; exact cdf_neg_add_le hv hu
      _ ≤ T * ((√(2 * π))⁻¹ * exp (-v) / b * exp (-(b * (Δ / 2 * √((j : ℝ) + 1))))) := by
          rw [hφ]; gcongr
      _ = (√(2 * π) * b)⁻¹ * (T * exp (-v) * exp (-(ξ * √((j : ℝ) + 1)))) := by
          rw [hξdef, mul_assoc b, mul_inv]; ring
      _ ≤ _ := by gcongr
  -- Step 3: the two sums
  have hsum1 := sum_range_exp_neg_mul_sqrt_le hξ T
  have hsum2 := sum_Ico_rpow_mul_exp_neg_sqrt_le hξ (by positivity : 0 ≤ p / 2) T
  rw [show 2 * (p / 2) + 2 = p + 2 by ring] at hsum2
  have hsplit : ∑ j ∈ Finset.range T, (1 + if 1 ≤ j then M * ((j : ℝ) + 1) ^ (p / 2) else 0) *
      exp (-(ξ * √((j : ℝ) + 1))) = ∑ j ∈ Finset.range T, exp (-(ξ * √((j : ℝ) + 1))) +
        M * ∑ j ∈ Finset.Ico 1 T, ((j : ℝ) + 1) ^ (p / 2) * exp (-(ξ * √((j : ℝ) + 1))) := by
    have hfil : Finset.Ico 1 T = (Finset.range T).filter (1 ≤ ·) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have htot : T * ∑ j ∈ Finset.range T, cdf (gaussianReal 0 1)
      (-(√(2 * ucbpLevel p κ c₀ T (j + 1)) + Δ / 2 * √((j : ℝ) + 1))) ≤
      (√(2 * π) * b)⁻¹ * (exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2) +
        M * (2 ^ (p / 2) * (2 * Gamma (p + 2) / ξ ^ (p + 2)))) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, hsplit]
    gcongr
  -- the counts at the level `log T`
  have hfirst : Δ ^ 2 / 2 * ((√(2 * π) * b)⁻¹ * (exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2))) ≤
      4 / (√(2 * π) * b ^ 3) := by
    have h3 : (1 + ξ + ξ ^ 2 / 2) * exp (-ξ) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact quadratic_le_exp_of_nonneg hξ.le
    calc _ = 4 / (√(2 * π) * b ^ 3) * ((1 + ξ + ξ ^ 2 / 2) * exp (-ξ)) := by
          rw [hξdef]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h3
  -- the counts beyond, which the class pays
  have hsecond : Δ ^ 2 / 2 * ((√(2 * π) * b)⁻¹ *
      (M * (2 ^ (p / 2) * (2 * Gamma (p + 2) / ξ ^ (p + 2))))) ≤ BF * Δ ^ (-p) := by
    have hΓ : 0 < Gamma (p + 2) := Gamma_pos_of_pos (by linarith)
    have hMeq : M = exp κ * (p / (2 * exp 1 * c₀)) ^ (p / 2) * L ^ ((p + 3) / 2) := by
      have e1 : p / 2 / (c₀ * L * exp 1) = p / (2 * exp 1 * c₀) / L := by field_simp
      have e2 : L ^ (3 / 2 + p) = L ^ ((p + 3) / 2) * L ^ (p / 2) := by
        rw [← rpow_add hL]; congr 1; ring
      rw [hM, e1, div_rpow (by positivity) hL.le, e2]
      field_simp
    have hLb : L ^ ((p + 3) / 2) ≤ b ^ p * b ^ 3 := by
      calc L ^ ((p + 3) / 2) ≤ (b ^ 2) ^ ((p + 3) / 2) := by
            gcongr; rw [hb2]; linarith
        _ = b ^ p * b ^ 3 := by
            rw [← rpow_natCast b 2, ← rpow_mul hb.le, ← rpow_natCast b 3, ← rpow_add hb]
            congr 1; push_cast; ring
    have hξp : ξ ^ (p + 2) = b ^ p * b ^ 2 * (Δ ^ p * Δ ^ 2) / 2 ^ (p + 2) := by
      rw [hξdef, mul_rpow hb.le (by positivity), div_rpow hΔ.le zero_le_two, rpow_add hb,
        rpow_add hΔ, rpow_two, rpow_two]
      ring
    have hbp : 0 < b ^ p := rpow_pos_of_pos hb p
    have hΔp : 0 < Δ ^ p := rpow_pos_of_pos hΔ p
    calc _ = BF * Δ ^ (-p) * (L ^ ((p + 3) / 2) / (b ^ p * b ^ 3)) := by
          rw [hMeq, hξp, rpow_neg hΔ.le]
          simp only [BF]
          field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hLb)
  have h4 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ Δ ^ 2 / 2)
  rw [mul_add, mul_add] at h4
  rw [mul_assoc]
  linarith

/-- [INC-P009, Lemma `lem:2b-pf`] The failure term of `UCB-P`: if `ℓ_C ≥ log T / 2` and
`n_r = c₀ log T / (log T - ℓ_C) ≥ 2`, then for every `Δ > 0`
`(Δ²/2) T P(D' > Δ/2) ≤ 4 / (√(2π) b_C³) + B_F Δ^{-p}`, where `D'` is the fall of the index of an
optimal arm below its mean. From the union bound and `ucbp_failure_cost`; `κ ≥ 2` is not used. -/
@[nolint unusedArguments]
theorem ucbP_failure_term {p κ c₀ : ℝ} (hp : 0 ≤ p) (_hκ : 2 ≤ κ)
    (hc₀ : 0 < c₀) {T : ℕ} (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let L := Real.log T
    let ℓC := L - (3 / 2 + p) * Real.log L - κ
    let bC := √(2 * ℓC)
    let b : ℕ → ℝ := fun n ↦ √(2 * Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let D' : Ω → ℝ := fun ω ↦ ⨆ i : Fin T,
      (-(S (i + 1) ω / ((i : ℕ) + 1 : ℝ)) - b (i + 1) / √((i : ℕ) + 1 : ℝ))
    let BF := Real.exp κ * (p / (2 * Real.exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) *
      Real.Gamma (p + 2) * 2 ^ (p + 2) / √(2 * Real.pi)
    L / 2 ≤ ℓC → 2 ≤ c₀ * L / (L - ℓC) → ∀ Δ : ℝ, 0 < Δ →
      ENNReal.ofReal (Δ ^ 2 / 2 * T) * ℙ {ω | Δ / 2 < D' ω} ≤
        ENNReal.ofReal (4 / (√(2 * Real.pi) * bC ^ 3) + BF * Δ ^ (-p)) := by
  intro L ℓC bC b S D' BF h1 h2 Δ hΔ
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hsub : {ω | Δ / 2 < D' ω} ⊆ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      ∑ i ∈ Finset.range n, ξ i ω ≤ -(Δ / 2) * n - b n * √(n : ℝ)} := by
    intro ω hω
    have hω' : Δ / 2 < D' ω := hω
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hω'
    refine ⟨i + 1, by omega, by omega, ?_⟩
    have hk : (0 : ℝ) < (i : ℕ) + 1 := by positivity
    have hs : 0 < √((i : ℕ) + 1 : ℝ) := sqrt_pos.2 hk
    have hs2 : √((i : ℕ) + 1 : ℝ) * √((i : ℕ) + 1 : ℝ) = (i : ℕ) + 1 := mul_self_sqrt hk.le
    have e1 : b (i + 1) / √((i : ℕ) + 1 : ℝ) = b (i + 1) * √((i : ℕ) + 1 : ℝ) / ((i : ℕ) + 1) := by
      rw [div_eq_div_iff hs.ne' hk.ne', mul_assoc, hs2]
    rw [e1, ← neg_div, ← sub_div, lt_div_iff₀ hk] at hi
    push_cast
    simp only [S] at hi
    linarith
  have hle := (measureReal_mono hsub (measure_ne_top ℙ _)).trans
    (measureReal_exists_crossing_le_sum hξ hξind b (Δ / 2) T)
  rw [← ofReal_measureReal (measure_ne_top ℙ _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hle (by positivity)).trans
    (ucbp_failure_cost hp hc₀ hT h1 h2 Δ hΔ))

end Incognita.P009
