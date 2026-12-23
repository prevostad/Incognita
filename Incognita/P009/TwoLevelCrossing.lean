/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.CrossingProofs
public import Incognita.P009.GaussMixture

/-! # P009, `thm:hk-upper`(ii), Step 4: crossings of `β √n + d n` at large counts

The failures of `UCB-2L` at the counts above the drop of its level [INC-P009, proof of Theorem
`thm:hk-upper`(ii), Step 4], for a walk `S` with `𝒩(0, 1)` steps, `β > 0`, `ℓ = β² / 2`:

* `measureReal_block_crossing_le` (Step 4a, `eq:2a-block`): on a block `(N, 2N]`,
  `P(∃ k, S_k ≤ -d k - β √k) ≤ e √(2u + 1) e^{-u}` with `u = (β + d √N)² / 2`, by the Gaussian
  mixture martingale `gauss_mixture_martingale` with `ϱ = N / u`;
* `measureReal_large_crossing_zero_le` (Step 4c, `d = 0`): over the dyadic blocks of `(N, T]`, at
  most `(log₂ T + 1) e √(2ℓ + 1) e^{-ℓ}`;
* `measureReal_large_crossing_le` (Step 4b, `d > 0`): at most `16 e √(2ℓ + 1) e^{-ℓ} / (β² d² N)`.
  The paper compares the sum over the blocks with an integral; here `(1 + v) e^{-v} ≤ 8 / v²` makes
  it a geometric series.
-/

@[expose] public section

open MeasureTheory Real

open ProbabilityTheory (gaussianReal HasLaw iIndepFun)

namespace Incognita.P009

/-- `√(2 (ℓ + v) + 1) e^{-(ℓ + v)} ≤ √(2ℓ + 1) e^{-ℓ} · (1 + v) e^{-v}` for `ℓ, v ≥ 0`. -/
lemma sqrt_mul_exp_neg_add_le {ℓ v : ℝ} (hℓ : 0 ≤ ℓ) (hv : 0 ≤ v) :
    √(2 * (ℓ + v) + 1) * exp (-(ℓ + v)) ≤ √(2 * ℓ + 1) * exp (-ℓ) * ((1 + v) * exp (-v)) := by
  have h : √(2 * (ℓ + v) + 1) ≤ √(2 * ℓ + 1) * (1 + v) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hℓ hv, mul_nonneg hℓ (sq_nonneg v), sq_nonneg v]
  rw [neg_add, exp_add]
  calc _ ≤ √(2 * ℓ + 1) * (1 + v) * (exp (-ℓ) * exp (-v)) := by gcongr
    _ = _ := by ring

/-- `(1 + v) e^{-v} ≤ 8 / v²` for `v > 0`. -/
lemma one_add_mul_exp_neg_le {v : ℝ} (hv : 0 < v) : (1 + v) * exp (-v) ≤ 8 / v ^ 2 := by
  have h2 := pow_div_factorial_le_exp v hv.le 2
  have h3 := pow_div_factorial_le_exp v hv.le 3
  norm_num [Nat.factorial] at h2 h3
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos v) (by positivity)]
  nlinarith

section Walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 4a, (`eq:2a-block`)] On a block `(N, 2N]`:
`P(∃ k ∈ (N, 2N], S_k ≤ -d k - β √k) ≤ e √(2u + 1) e^{-u}`, `u = (β + d √N)² / 2`. -/
lemma measureReal_block_crossing_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {β d N u : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) (hN : 0 < N) (hu : u = (β + d * √N) ^ 2 / 2) :
    P.real {ω | ∃ k : ℕ, N < k ∧ k ≤ 2 * N ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -d * k - β * √(k : ℝ)} ≤
        exp 1 * (√(2 * u + 1) * exp (-u)) := by
  have hu0 : 0 < u := by rw [hu]; positivity
  set y := u - 1 - log (√(2 * u + 1)) with hy
  have hs0 : 0 < √(2 * u + 1) := sqrt_pos.2 (by positivity)
  have hey : exp (-y) = exp 1 * (√(2 * u + 1) * exp (-u)) := by
    rw [hy, show -(u - 1 - log √(2 * u + 1)) = 1 + (log √(2 * u + 1) + -u) by ring, exp_add,
      exp_add, exp_log hs0]
  rw [← hey]
  rcases le_or_gt y 0 with hy0 | hy0
  · exact measureReal_le_one.trans (one_le_exp (by linarith))
  set ϱ := N / u with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hϱu : ϱ * u = N := by rw [hϱdef]; field_simp
  have hM := (gauss_mixture_martingale hξm hξ hξind hϱ).2.2.2 y hy0.le
  refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ((measure_mono ?_).trans hM)
  rintro ω ⟨k, hNk, hkN, hS⟩
  refine ⟨k, ?_⟩
  dsimp only
  set S := ∑ i ∈ Finset.range k, ξ i ω
  have hk0 : (0 : ℝ) < k := hN.trans hNk
  have hsk2 : √(k : ℝ) ^ 2 = k := sq_sqrt hk0.le
  -- `S² ≥ 2 k u`
  have h1 : 2 * k * u ≤ S ^ 2 := by
    have h2 : (β + d * √N) ^ 2 ≤ (β + d * √(k : ℝ)) ^ 2 := by gcongr
    have h3 : √(k : ℝ) * (β + d * √(k : ℝ)) ≤ -S := by
      have : √(k : ℝ) * (β + d * √(k : ℝ)) = β * √(k : ℝ) + d * k := by
        linear_combination d * hsk2
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, hsk2, neg_sq] at h4
    calc 2 * k * u = k * (β + d * √N) ^ 2 := by rw [hu]; ring
      _ ≤ k * (β + d * √(k : ℝ)) ^ 2 := by gcongr
      _ ≤ _ := h4
  -- the exponent
  have h5 : u - 1 ≤ S ^ 2 / (2 * (k + ϱ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hϱ hu0]
  -- the factor
  have h6 : (√(2 * u + 1))⁻¹ ≤ √(ϱ / (k + ϱ)) := by
    rw [← sqrt_inv]
    refine sqrt_le_sqrt ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc exp y = (√(2 * u + 1))⁻¹ * exp (u - 1) := by
        rw [hy, exp_sub (u - 1), exp_log hs0]; ring
    _ ≤ _ := by gcongr

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 4] The union over the dyadic blocks: for
`N ≥ 1`, the crossings at the counts of `(N, T]` have probability at most
`∑_{j ≤ log₂ T} e √(2ℓ + 1) e^{-ℓ} (1 + v_j) e^{-v_j}`, `ℓ = β² / 2`,
`v_j = β d √(2^j N) + d² 2^j N / 2`. -/
lemma measureReal_large_crossing_le_sum (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {β d ℓ : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) (hℓ : β ^ 2 = 2 * ℓ) {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    P.real {ω | ∃ k : ℕ, N < k ∧ k ≤ T ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -d * k - β * √(k : ℝ)} ≤
        ∑ j ∈ Finset.range (Nat.log 2 T + 1), exp 1 * (√(2 * ℓ + 1) * exp (-ℓ) *
          ((1 + (β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2)) *
            exp (-(β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2)))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hℓ0 : 0 ≤ ℓ := by nlinarith [sq_nonneg β]
  let E : ℕ → Set Ω := fun j ↦ {ω | ∃ k : ℕ, 2 ^ j * (N : ℝ) < k ∧ k ≤ 2 * (2 ^ j * (N : ℝ)) ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -d * k - β * √(k : ℝ)}
  have hsub : {ω | ∃ k : ℕ, N < k ∧ k ≤ T ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -d * k - β * √(k : ℝ)} ⊆
        ⋃ j ∈ Finset.range (Nat.log 2 T + 1), E j := by
    rintro ω ⟨k, hNk, hkT, hS⟩
    classical
    have hlast : k ≤ 2 ^ (Nat.log 2 T + 1) * N :=
      (hkT.trans (Nat.lt_pow_succ_log_self one_lt_two T).le).trans (Nat.le_mul_of_pos_right _ hN)
    have hex : ∃ m, k ≤ 2 ^ m * N := ⟨_, hlast⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
      have := Nat.find_spec hex
      rw [h0] at this
      omega
    have h1 : k ≤ 2 ^ (j + 1) * N := hj ▸ Nat.find_spec hex
    have h2 : 2 ^ j * N < k := not_le.1 (Nat.find_min hex (by omega))
    have h3 : j + 1 ≤ Nat.log 2 T + 1 := hj ▸ Nat.find_min' hex hlast
    refine Set.mem_biUnion (x := j) (Finset.mem_range.2 (by omega))
      ⟨k, by exact_mod_cast h2, ?_, hS⟩
    have h1' : (k : ℝ) ≤ 2 ^ (j + 1) * N := by exact_mod_cast h1
    exact h1'.trans_eq (by ring)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have hM : (0 : ℝ) < 2 ^ j * N := by positivity
  refine (measureReal_block_crossing_le hξm hξ hξind hβ hd hM rfl).trans ?_
  have hu : (β + d * √(2 ^ j * (N : ℝ))) ^ 2 / 2 =
      ℓ + (β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2) := by
    linear_combination (1 / 2) * hℓ + (d ^ 2 / 2) * sq_sqrt hM.le
  rw [hu]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_add_le hℓ0 (by positivity)) (exp_pos 1).le

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 4c] The case `d = 0`:
`P(∃ k ∈ (N, T], S_k ≤ -β √k) ≤ (log₂ T + 1) e √(2ℓ + 1) e^{-ℓ}`, `ℓ = β² / 2`. -/
lemma measureReal_large_crossing_zero_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {β ℓ : ℝ}
    (hβ : 0 < β) (hℓ : β ^ 2 = 2 * ℓ) {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    P.real {ω | ∃ k : ℕ, N < k ∧ k ≤ T ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -0 * k - β * √(k : ℝ)} ≤
        (Nat.log 2 T + 1) * (exp 1 * (√(2 * ℓ + 1) * exp (-ℓ))) := by
  refine (measureReal_large_crossing_le_sum hξm hξ hξind hβ le_rfl hℓ hN T).trans_eq ?_
  simp

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 4b] The case `d > 0`:
`P(∃ k ∈ (N, T], S_k ≤ -d k - β √k) ≤ 16 e √(2ℓ + 1) e^{-ℓ} / (β² d² N)`, `ℓ = β² / 2`. -/
lemma measureReal_large_crossing_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {β d ℓ : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (hℓ : β ^ 2 = 2 * ℓ) {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    P.real {ω | ∃ k : ℕ, N < k ∧ k ≤ T ∧
      ∑ i ∈ Finset.range k, ξ i ω ≤ -d * k - β * √(k : ℝ)} ≤
        16 * exp 1 * (√(2 * ℓ + 1) * exp (-ℓ)) / (β ^ 2 * d ^ 2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set C := exp 1 * (√(2 * ℓ + 1) * exp (-ℓ)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hterm : ∀ j : ℕ, exp 1 * (√(2 * ℓ + 1) * exp (-ℓ) *
      ((1 + (β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2)) *
        exp (-(β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2)))) ≤
      C * (8 / (β ^ 2 * d ^ 2 * N)) * (1 / 2) ^ j := by
    intro j
    set v := β * d * √(2 ^ j * N) + d ^ 2 * (2 ^ j * N) / 2 with hv
    have hs : 0 < √(2 ^ j * (N : ℝ)) := sqrt_pos.2 (by positivity)
    have hv0 : 0 < β * d * √(2 ^ j * (N : ℝ)) := by positivity
    have hv1 : β * d * √(2 ^ j * (N : ℝ)) ≤ v := le_add_of_nonneg_right (by positivity)
    have h2 : (β * d * √(2 ^ j * (N : ℝ))) ^ 2 = β ^ 2 * d ^ 2 * N * 2 ^ j := by
      rw [mul_pow, sq_sqrt (by positivity)]; ring
    have h3 : (1 + v) * exp (-v) ≤ 8 / (β ^ 2 * d ^ 2 * N * 2 ^ j) := by
      refine (one_add_mul_exp_neg_le (hv0.trans_le hv1)).trans ?_
      rw [← h2]
      gcongr
    calc _ = C * ((1 + v) * exp (-v)) := by rw [hC]; ring
      _ ≤ C * (8 / (β ^ 2 * d ^ 2 * N * 2 ^ j)) := by gcongr
      _ = _ := by rw [one_div, inv_pow]; field_simp
  refine (measureReal_large_crossing_le_sum hξm hξ hξind hβ hd.le hℓ hN T).trans
    ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  rw [← Finset.mul_sum]
  calc _ ≤ C * (8 / (β ^ 2 * d ^ 2 * N)) * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = _ := by rw [hC]; ring

end Walk

end Incognita.P009
