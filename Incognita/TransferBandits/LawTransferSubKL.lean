/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftDeviation

/-! # The KL-UCB term of the suboptimal arm

[INC-P002, lem:sub-kl] (paper `P002-transfer-drift-between-laws`): for independent draws of a law
`P` carried by `S`, with vector `p`, a level `ℓ` and `0 < x < K_S(p, ℓ)` (the paper's
`x = K_ε - ξ`), there is `ϱ > 0` such that, for every horizon `T` and budget `u ≥ 0`, the expected
number of sizes `m < T` with `m K_S(p̂_m, ℓ) ≤ u` (the paper's `E B^0_T` for `u = δ_T`, see
`sum_measure_action_eq_and_lt_statIndex_le_vecKs`) is at most
`u / x + 1 + ∑_m (m + 1)^|S| exp (-m ϱ² / 2)`, and the last sum is finite.

## Main statements

* `tsum_add_one_pow_mul_exp_neg_ne_top`: `∑_m (m + 1)^k e^{-m c} < ∞` for `c > 0` (the constants
  `C₂`, `C₃` of the paper).
* `exists_sum_measure_mul_vecKs_le`: [INC-P002, lem:sub-kl].

## Implementation notes

The paper's deviation probability `P(TV(p̂_m, p) ≥ ϱ) ≤ (m + 1)^|S| e^{-m κ_p(ϱ)}` (lem:types (c),
not proved) is replaced by the method of types with Pinsker's bound: `∑_y |r(y) - p(y)| ≥ ϱ` gives
`KL(r, p) ≥ ϱ² / 2` (`ofReal_sq_sum_abs_sub_div_two_le_vecKL`), so the rate is `ϱ² / 2` and the
neighbourhood of `p` is an `ℓ¹` ball. The neighbourhood on which `K_S(·, ℓ) > x` comes from the
lower semicontinuity of `K_S` in the law (`eventually_lt_vecKs`, lem:lsc). The bound
`u / x + 1` counts the sizes `m` with `m x ≤ u`, including `m = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-- The constants of the concentration bounds are finite: `∑_m (m + 1)^k e^{-m c} < ∞` for
`c > 0`. -/
lemma tsum_add_one_pow_mul_exp_neg_ne_top (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(m * c))) ≠ ∞ := by
  have hsum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * Real.exp (-(m * c)) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hc)
    refine (h.mul_left (Real.exp c)).congr fun m ↦ ?_
    push_cast
    rw [show -c * ((m : ℝ) + 1) = -(m * c) + -c by ring, Real.exp_add, Real.exp_neg c]
    field_simp
  have heq (m : ℕ) : ((m : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(m * c))) =
      ENNReal.ofReal (((m : ℝ) + 1) ^ k * Real.exp (-(m * c))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

variable {S : Finset ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The KL-UCB term** [INC-P002, lem:sub-kl]. For independent draws `X j` of a law `P` carried by
`S`, `p = lawVec S P`, a level `ℓ` and a real `x > 0` with `x < K_S(p, ℓ)` (the paper's
`x = K_ε - ξ`), there is `ϱ > 0` such that for every horizon `T` and every budget `u ≥ 0`, the
expected number of sizes `m < T` with `m K_S(p̂_m, ℓ) ≤ u` is at most
`u / x + 1 + ∑_m (m + 1)^|S| exp (-m ϱ² / 2)`, where `p̂_m` is the empirical vector of the first
`m` draws (the sum is finite, `tsum_add_one_pow_mul_exp_neg_ne_top`). -/
lemma exists_sum_measure_mul_vecKs_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {ℓ x : ℝ} (hx : 0 < x)
    (hxK : ENNReal.ofReal x < vecKs S (lawVec S P) ℓ) :
    ∃ ϱ > 0, ∀ (T : ℕ) {u : ℝ}, 0 ≤ u →
      ∑ m ∈ range T, μ {ω | (m : ℝ≥0∞) * vecKs S (empVec (fun y : S ↦
          ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) ℓ ≤ ENNReal.ofReal u} ≤
        ENNReal.ofReal (u / x) + 1 +
          ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
  classical
  set p := lawVec S P with hp_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs hP
  -- an `ℓ¹` ball around `p` on which `K_S(·, ℓ) > x` (lower semicontinuity, lem:lsc)
  obtain ⟨ϱ, hϱ, hball⟩ : ∃ ϱ > 0, ∀ r ∈ probVecs S, ∑ y, |r y - p y| < ϱ →
      ENNReal.ofReal x < vecKs S r ℓ := by
    have h := eventually_lt_vecKs hp hxK
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ϱ, hϱ, h⟩ := h
    refine ⟨ϱ, hϱ, fun r hr hsum ↦ h ?_ hr⟩
    refine lt_of_le_of_lt ((dist_pi_le_iff (sum_nonneg fun _ _ ↦ abs_nonneg _)).2
      fun y ↦ ?_) hsum
    rw [Real.dist_eq]
    exact single_le_sum (f := fun y ↦ |r y - p y|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)
  refine ⟨ϱ, hϱ, fun T u hu ↦ ?_⟩
  -- one size: probability at most `1` if `m x ≤ u`, the deviation bound otherwise
  have hm (m : ℕ) : μ {ω | (m : ℝ≥0∞) * vecKs S (empVec (fun y : S ↦
        ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) ℓ ≤ ENNReal.ofReal u} ≤
      (if (m : ℝ) * x ≤ u then 1 else 0) +
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
    by_cases hmx : (m : ℝ) * x ≤ u
    · simp only [hmx, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hmx, ite_false, zero_add]
    push Not at hmx
    refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_empVec_mem_le hP hX hlaw hind m
      (A := {r | r ∈ probVecs S → ϱ ≤ ∑ y, |r y - p y|}) (K := ϱ ^ 2 / 2) fun r hrA hr ↦ ?_)
    · -- on the event, the empirical vector is outside the ball
      intro hr
      by_contra hlt
      push Not at hlt
      have hK := hball _ hr hlt
      have hm0 : (m : ℝ≥0∞) ≠ 0 := by
        have : (0 : ℝ) < m := by
          by_contra h0
          push Not at h0
          nlinarith
        exact_mod_cast this.ne'
      rw [Set.mem_ofPred_eq] at hω
      refine (not_le.2 ?_) hω
      calc ENNReal.ofReal u < ENNReal.ofReal (m * x) :=
            (ENNReal.ofReal_lt_ofReal_iff (hu.trans_lt hmx)).2 hmx
        _ = m * ENNReal.ofReal x := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ < _ := by
            rw [mul_comm, mul_comm (m : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_left hm0 (ENNReal.natCast_ne_top m) hK
    · -- Pinsker: far from `p` in `ℓ¹` gives a divergence at least `ϱ² / 2`
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hp)
      have := pow_le_pow_left₀ hϱ.le (hrA hr) 2
      linarith
  -- the sizes with `m x ≤ u` are at most `u / x + 1`
  have hcount : (#((range T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞) ≤
      ENNReal.ofReal (u / x) + 1 := by
    have hsub : (range T).filter (fun m : ℕ ↦ (m : ℝ) * x ≤ u) ⊆ range (⌊u / x⌋₊ + 1) := by
      intro m hmem
      rw [mem_range, Nat.lt_add_one_iff]
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hx]
      exact (mem_filter.1 hmem).2
    calc (#((range T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞)
    _ ≤ ((⌊u / x⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    _ = ENNReal.ofReal (⌊u / x⌋₊ : ℝ) + 1 := by
      rw [ENNReal.ofReal_natCast]
      push_cast
      rfl
    _ ≤ ENNReal.ofReal (u / x) + 1 := by
      gcongr
      exact Nat.floor_le (div_nonneg hu hx.le)
  calc ∑ m ∈ range T, μ {ω | (m : ℝ≥0∞) * vecKs S (empVec (fun y : S ↦
          ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) ℓ ≤ ENNReal.ofReal u}
  _ ≤ ∑ m ∈ range T, ((if (m : ℝ) * x ≤ u then 1 else 0) +
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2))))) :=
    sum_le_sum fun m _ ↦ hm m
  _ = (#((range T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞) + ∑ m ∈ range T,
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_one]
  _ ≤ _ := add_le_add hcount (_root_.sum_le_tsum _)

end Incognita.TransferBandits
