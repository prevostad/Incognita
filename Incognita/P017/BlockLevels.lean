/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.SimulatedDecisions
public import Incognita.P001.Staircase
public import Incognita.P017.RequestPath
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P017, `lem:run`: the sizes of the blocks

The deterministic part of the proof of [INC-P017, Lemma `lem:run`]: the levels `M_i` and the sizes
`B_i` of the blocks of a run, and the requests at these levels along one clock.

## Main statements

* `blockLevel_succ_le`: `M_{i+1} ≤ (1 + δ) M_i + b`.
* `blockLength_blockSize_le`: a block of size `B_i` has at most `(1 + 3δ) B_i` rounds.
* `exists_sum_rpow_blockSize_le`: the sum of the `B_i^{-1/8}` is at most `C b^{-1/8}`.
* `sum_level_sub_le` [INC-P017, (`eq:blocklevels`)]: the blocks of the arm `k` that begin before the
  round `T` have at most the total size `(1 + δ) τ_k(T) + b`.
* `earlyPulls_le` [INC-P017, (`eq:blockpulls`)]: the pulls that count are in these blocks.
-/

@[expose] public section

open Finset Learning

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {δ : ℝ} {b : ℕ}

/-- The levels of the blocks are nondecreasing. -/
lemma monotone_blockLevel (δ : ℝ) (b : ℕ) : Monotone (blockLevel δ b) :=
  monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | i
    · exact Nat.zero_le _
    · exact Nat.le_add_right _ _

/-- `M_{i+1} = M_i + B_i`. -/
lemma cast_blockSize (δ : ℝ) (b i : ℕ) :
    (blockSize δ b i : ℝ) = blockLevel δ b (i + 1) - blockLevel δ b i := by
  rw [blockSize, Nat.cast_sub (monotone_blockLevel δ b i.le_succ)]

/-- The next level is at most `(1 + δ)` times the level, plus the size of the first block
[INC-P017, proof of Lemma `lem:run`, Step 2]. -/
lemma blockLevel_succ_le (hδ : 0 < δ) (hb : 1 ≤ b) (i : ℕ) :
    (blockLevel δ b (i + 1) : ℝ) ≤ (1 + δ) * blockLevel δ b i + b := by
  rcases i with _ | i
  · simp [blockLevel]
  · have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * (blockLevel δ b (i + 1) : ℝ))).le
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [blockLevel]
    push_cast
    linarith

/-- The levels grow geometrically. -/
lemma pow_mul_le_blockLevel (hδ : 0 < δ) (b i : ℕ) :
    (1 + δ) ^ i * b ≤ (blockLevel δ b (i + 1) : ℝ) := by
  induction i with
  | zero => simp [blockLevel]
  | succ i ih =>
    have h := Nat.le_ceil (δ * (blockLevel δ b (i + 1) : ℝ))
    rw [blockLevel, pow_succ]
    push_cast
    nlinarith

/-- The sizes grow geometrically: `B_{i+1} ≥ δ (1 + δ)^i b`. -/
lemma pow_mul_le_blockSize (hδ : 0 < δ) (b i : ℕ) :
    δ * (1 + δ) ^ i * b ≤ (blockSize δ b (i + 1) : ℝ) := by
  rw [blockSize_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_mul_le_blockLevel hδ b i) hδ.le).trans (Nat.le_ceil _)

/-- All the blocks have sizes at least `2 / δ`. -/
lemma two_div_le_blockSize (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hb : 2 / δ ^ 2 ≤ b) (i : ℕ) :
    2 / δ ≤ (blockSize δ b i : ℝ) := by
  have hδ0 := hδ.1
  have h2 : 2 / δ ≤ δ * b := by
    calc 2 / δ = δ * (2 / δ ^ 2) := by field_simp
      _ ≤ δ * b := by gcongr
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  rcases i with _ | i
  · rw [blockSize_zero]
    nlinarith [hδ.2]
  · refine h2.trans (le_trans ?_ (pow_mul_le_blockSize hδ0 b i))
    have : 1 ≤ (1 + δ) ^ i := one_le_pow₀ (by linarith)
    calc δ * b = δ * 1 * b := by ring
      _ ≤ δ * (1 + δ) ^ i * b := by gcongr

/-- A block of size at least `2 / δ` has at least one round. -/
lemma one_le_blockSize (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hb : 2 / δ ^ 2 ≤ b) (i : ℕ) :
    1 ≤ blockSize δ b i := by
  have h := two_div_le_blockSize hδ hb i
  have h' : 1 < 2 / δ := by
    rw [lt_div_iff₀ hδ.1]
    linarith [hδ.2]
  exact_mod_cast (h'.trans_le h).le

/-- A block of size `B_i` has at most `(1 + 3δ) B_i` rounds [INC-P017, proof of Lemma
`lem:run`]. -/
lemma blockLength_blockSize_le (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hb : 2 / δ ^ 2 ≤ b) (i : ℕ) :
    (blockLength δ (blockSize δ b i) : ℝ) ≤ (1 + 3 * δ) * blockSize δ b i := by
  have hδ0 := hδ.1
  have h := (div_le_iff₀ hδ0).1 (two_div_le_blockSize hδ hb i)
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * (blockSize δ b i : ℝ))).le
  rw [blockLength]
  push_cast
  linarith

/-- **The sum of the errors of the blocks of an arm** [INC-P017, proof of Lemma `lem:run`, Step 1]:
since the sizes grow geometrically, the sum of the `B_i^{-1/8}` is at most a constant times
`b^{-1/8}`. -/
lemma exists_sum_rpow_blockSize_le (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 1 ≤ b → ∀ n : ℕ,
      ∑ i ∈ range n, (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ) ≤ C * (b : ℝ) ^ (-(1 / 8) : ℝ) := by
  set q : ℝ := (1 + δ) ^ (-(1 / 8) : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hD : 0 < δ ^ (-(1 / 8) : ℝ) := by positivity
  refine ⟨1 + δ ^ (-(1 / 8) : ℝ) * (1 - q)⁻¹, by have := sub_pos.2 hq1; positivity,
    fun b hb n ↦ ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hterm : ∀ i, (blockSize δ b (i + 1) : ℝ) ^ (-(1 / 8) : ℝ) ≤
      δ ^ (-(1 / 8) : ℝ) * (b : ℝ) ^ (-(1 / 8) : ℝ) * q ^ i := fun i ↦ by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (pow_mul_le_blockSize hδ b i)
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hb0.le, Real.mul_rpow hδ.le (by positivity), hq,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm (i : ℝ)]
    ring
  have hgeom : ∑ i ∈ range n, q ^ i ≤ (1 - q)⁻¹ :=
    (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one hq0.le hq1)).trans_eq (tsum_geometric_of_lt_one hq0.le hq1)
  calc ∑ i ∈ range n, (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ)
      ≤ ∑ i ∈ range (n + 1), (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) fun _ _ _ ↦ by positivity
    _ = ∑ i ∈ range n, (blockSize δ b (i + 1) : ℝ) ^ (-(1 / 8) : ℝ) +
          (b : ℝ) ^ (-(1 / 8) : ℝ) := by rw [sum_range_succ', blockSize_zero]
    _ ≤ δ ^ (-(1 / 8) : ℝ) * (b : ℝ) ^ (-(1 / 8) : ℝ) * (1 - q)⁻¹ +
          (b : ℝ) ^ (-(1 / 8) : ℝ) := by
        gcongr
        refine (sum_le_sum fun i _ ↦ hterm i).trans ?_
        rw [← mul_sum]
        gcongr
    _ = _ := by ring

section Clock

variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] {τ : C(ℝ≥0, α → ℝ)}

omit [LinearOrder α] [Nonempty α] in
/-- The time of the request `n` is at most the number of rounds of the first `n` blocks. -/
lemma requestTime_le_sum_blockLength (hτ : τ ∈ halfLineAllocations α) (c : α → ℕ) :
    (requestTime (blockLevel δ b) c τ : ℝ) ≤
      (∑ k, ∑ l ∈ range (c k), blockLength δ (blockSize δ b l) : ℕ) := by
  refine (requestTime_le_sum hτ _ c).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_blockSize]
  exact_mod_cast sum_le_sum fun l _ ↦ Nat.le_add_right _ _

/-- **The levels and the clocks** [INC-P017, (`eq:blocklevels`)]: the blocks of the arm `k` that
begin before the round `T` have at most the total size `(1 + δ) τ_k(T) + b`. -/
lemma sum_level_sub_le (hδ : 0 < δ) (hb : 1 ≤ b) (hτ : τ ∈ halfLineAllocations α) (T : ℕ) (k : α)
    (N : ℕ) :
    ∑ n ∈ range N, (if ∑ j, ∑ l ∈ range (requestCounts (blockLevel δ b) τ n j),
        blockLength δ (blockSize δ b l) < T then
      (blockLevel δ b (requestCounts (blockLevel δ b) τ (n + 1) k) : ℝ) -
        blockLevel δ b (requestCounts (blockLevel δ b) τ n k) else 0) ≤
      (1 + δ) * τ (T : ℝ≥0) k + b := by
  set M := blockLevel δ b
  have hM : Monotone M := monotone_blockLevel δ b
  -- the sum of the increments telescopes
  have hsum : ∀ N, ∑ n ∈ range N, (if ∑ j, ∑ l ∈ range (requestCounts M τ n j),
      blockLength δ (blockSize δ b l) < T then
        (M (requestCounts M τ (n + 1) k) : ℝ) - M (requestCounts M τ n k) else 0) ≤
      M (requestCounts M τ N k) := fun N ↦ by
    have h : ∀ n, (if ∑ j, ∑ l ∈ range (requestCounts M τ n j),
        blockLength δ (blockSize δ b l) < T then
          (M (requestCounts M τ (n + 1) k) : ℝ) - M (requestCounts M τ n k) else 0) ≤
        (M (requestCounts M τ (n + 1) k) : ℝ) - M (requestCounts M τ n k) := fun n ↦ by
      have : (M (requestCounts M τ n k) : ℝ) ≤ M (requestCounts M τ (n + 1) k) :=
        Nat.cast_le.2 (hM (requestCounts_mono M τ n.le_succ k))
      split_ifs
      · exact le_rfl
      · linarith
    refine (sum_le_sum fun n _ ↦ h n).trans ?_
    rw [sum_range_sub fun n ↦ (M (requestCounts M τ n k) : ℝ)]
    exact sub_le_self _ (Nat.cast_nonneg _)
  induction N with
  | zero =>
    have := clock_nonneg hτ (T : ℝ≥0) k
    rw [range_zero, sum_empty]
    positivity
  | succ N ih =>
    by_cases hN : ∑ j, ∑ l ∈ range (requestCounts M τ N j), blockLength δ (blockSize δ b l) < T
    · refine (hsum (N + 1)).trans ?_
      have hθ : requestTime M (requestCounts M τ N) τ ≤ (T : ℝ≥0) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact (requestTime_le_sum_blockLength hτ _).trans (Nat.cast_le.2 hN.le)
      have hclk := clock_nonneg hτ (T : ℝ≥0) k
      rcases h : requestCounts M τ (N + 1) k with _ | i
      · simp only [M, blockLevel, Nat.cast_zero]
        positivity
      · refine (blockLevel_succ_le hδ hb i).trans ?_
        gcongr
        exact (level_le_clock_requestTime hτ hM h).trans (hτ.1 k hθ)
    · rw [sum_range_succ, ite_eq_right hN, add_zero]
      exact ih

end Clock

section Pulls

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The round at which the block `i` begins is a function of the numbers of the past blocks of the
arms. -/
lemma runStart_hist_eq (δ : ℝ) (b : ℕ) {T : ℕ} (ω : ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) (i : Fin T) :
    runStart δ b (IT.hist T ω) i =
      ∑ j, ∑ l ∈ range (pullCount IT.action j i ω), blockLength δ (blockSize δ b l) := by
  have h1 : ∀ j : Fin T, runSize δ b (IT.hist T ω) j =
      blockSize δ b (pullCount IT.action (IT.action j ω) j ω) := fun j ↦ by
    rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
    rfl
  have h2 := Incognita.P001.sum_range_lengths_eq (IT.action (𝓞 := Unit) (𝓨 := (ℕ → ℝ) × ℝ)) ω
    (fun _ j ↦ ∑ l ∈ range j, (blockLength δ (blockSize δ b l) : ℝ)) (by simp) i
  simp only [sum_range_succ, add_sub_cancel_left] at h2
  have h3 := Incognita.P001.sum_filter_lt_eq_sum_range (T := T) (n := i)
    (ℓ := fun j ↦ (blockLength δ (runSize δ b (IT.hist T ω) j) : ℝ))
    (L := fun r ↦ (blockLength δ (blockSize δ b (pullCount IT.action (IT.action r ω) r ω)) : ℝ))
    (fun j ↦ by rw [h1]) i.isLt.le
  have h4 := h3.trans h2
  exact_mod_cast h4

/-- **The pulls of an arm before the first outlier** [INC-P017, (`eq:blockpulls`)]: only the blocks
that begin before the round `T` count, and a block of size `B` has at most `(1 + 3δ) B` rounds. -/
lemma earlyPulls_le {σbar δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {b : ℕ} (hb : 2 / δ ^ 2 ≤ b)
    (μ : α → ℝ) (k : α) (T : ℕ) (ω : ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) :
    (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞) ≤ ENNReal.ofReal (1 + 3 * δ) *
      ∑ n ∈ range T, {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i, ¬ IsOutlier (μ (H i).action)
        (runSize δ b H i) (runVirtual σbar δ b H i)}.indicator (fun H ↦
          if IT.action n ω = k ∧ ∑ j, ∑ l ∈ range (pullCount' n H j),
            blockLength δ (blockSize δ b l) < T
          then (blockSize δ b (pullCount' n H (IT.action n ω)) : ℝ≥0∞) else 0) (IT.hist n ω) := by
  classical
  rw [← Fin.sum_univ_eq_sum_range, mul_sum, earlyPulls, Nat.cast_sum]
  refine sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · have hmem : IT.hist (i : ℕ) ω ∈ {H : Hist Unit α ((ℕ → ℝ) × ℝ) i | ∀ j,
        ¬ IsOutlier (μ (H j).action) (runSize δ b H j) (runVirtual σbar δ b H j)} := fun j ↦
      hi.2 (Fin.castLE i.isLt.le j) j.isLt
    have hcnt : ∀ j, pullCount' i (IT.hist (i : ℕ) ω) j = pullCount IT.action j i ω := fun j ↦ by
      rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
      rfl
    have hsize : runSize δ b (IT.hist T ω) i =
        blockSize δ b (pullCount' i (IT.hist (i : ℕ) ω) (IT.action i ω)) := rfl
    rw [Set.indicator_of_mem hmem, runStart_hist_eq, hsize]
    simp only [hcnt]
    have hk : IT.action (i : ℕ) ω = k := hi.1
    split_ifs with hT
    · have hlen := blockLength_blockSize_le hδ hb (pullCount IT.action (IT.action (i : ℕ) ω) i ω)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        linarith [hδ.1])]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlen)
      exact_mod_cast (by omega : _ ≤ blockLength δ (blockSize δ b
        (pullCount IT.action (IT.action (i : ℕ) ω) i ω)))
    · have hT' : T ≤ ∑ j, ∑ l ∈ range (pullCount IT.action j i ω),
          blockLength δ (blockSize δ b l) := not_lt.1 fun h ↦ hT ⟨hk, h⟩
      rw [Nat.min_eq_right hT', Nat.min_eq_right (hT'.trans (Nat.le_add_right _ _)), Nat.sub_self,
        Nat.cast_zero]
      exact zero_le
  · rw [Nat.cast_zero]
    exact zero_le

end Pulls

end Incognita.P017
