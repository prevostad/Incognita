/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P019.DuelParams

/-! # P019, for `lem:plan`: the samples used to estimate the mean costs

Draft (not reviewed, namespace `Incognita.Exploration.P019`), without `sorry`. Its only use is the
proof of [INC-P019, Lemma `lem:plan`], with which it moves to `Incognita/P019/`.
-/

@[expose] public section

open Filter Topology Incognita.BatchedBandits Incognita.BatchedBandits.Lift Incognita.P019

namespace Incognita.Exploration.P019

variable {β₀ : ℝ}

/-- [INC-P019, proof of Lemma `lem:plan`, Step 2] The samples used to estimate a mean cost are
fewer than those of the tests: for `i` large, `J_j (T_j + 1) ≤ 2 m_i` for all `j ≤ A i`. -/
lemma eventually_numMeanDuels_mul_le (hβ : 1 ≤ β₀) (A : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≤ A * i,
      numMeanDuels j * (duelLength β₀ j + 1 : ℝ) ≤ 2 * numDuels β₀ i := by
  rcases A.eq_zero_or_pos with rfl | hA
  · refine Eventually.of_forall fun i j hj ↦ ?_
    have : j = 0 := by omega
    simp [this, numMeanDuels]
  let C : ℝ := 2 * (4 * Real.exp β₀) * (A : ℝ) ^ (9 / 16 : ℝ)
  have hC : 0 < C := by have : (0 : ℝ) < A := by exact_mod_cast hA
                        positivity
  filter_upwards [eventually_beta_le_mul_rpow β₀ (show 0 < 2 / C by positivity)
    (show (0 : ℝ) < 7 / 16 by norm_num), eventually_ge_atTop 1] with i h1 hi j hj
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hAi : 1 ≤ A * i := Nat.mul_pos hA hi
  have hAi' : (1 : ℝ) ≤ (A : ℝ) * i := by exact_mod_cast hAi
  have hb := one_le_beta hβ i
  -- the largest `j`
  have h2 : (numMeanDuels j : ℝ) ≤ 2 * ((A : ℝ) * i) ^ (1 / 2 : ℝ) := by
    have h3 : √(j : ℝ) ≤ √((A : ℝ) * i) := Real.sqrt_le_sqrt (by exact_mod_cast hj)
    have h4 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (j : ℝ))).le
    have h5 := Real.one_le_sqrt.2 hAi'
    rw [← Real.sqrt_eq_rpow]
    unfold numMeanDuels
    linarith
  have h3 : (duelLength β₀ j + 1 : ℝ) ≤ 4 * Real.exp β₀ * ((A : ℝ) * i) ^ (1 / 16 : ℝ) := by
    have h4 : (duelLength β₀ j : ℝ) ≤ duelLength β₀ (A * i) := by
      exact_mod_cast duelLength_mono β₀ hj
    have h5 := duelLength_le hβ hAi
    have h6 : (3 : ℝ) ≤ duelLength β₀ (A * i) := by exact_mod_cast three_le_duelLength hβ _
    push_cast at h5
    linarith
  have h4 : ((A : ℝ) * i) ^ (1 / 2 : ℝ) * ((A : ℝ) * i) ^ (1 / 16 : ℝ) =
      (A : ℝ) ^ (9 / 16 : ℝ) * (i : ℝ) ^ (9 / 16 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.mul_rpow (by positivity) hi'.le]
    norm_num
  have h5 : (i : ℝ) ^ (9 / 16 : ℝ) * (i : ℝ) ^ (7 / 16 : ℝ) = i := by
    rw [← Real.rpow_add hi']
    norm_num
  have h6 : (i : ℝ) ≤ numDuels β₀ i * beta β₀ i :=
    le_trans (by nlinarith [eta_mem hβ i]) (le_numDuels_mul_beta hβ i)
  have h7 : C * (i : ℝ) ^ (9 / 16 : ℝ) * beta β₀ i ≤ 2 * i := by
    calc C * (i : ℝ) ^ (9 / 16 : ℝ) * beta β₀ i
      _ ≤ C * (i : ℝ) ^ (9 / 16 : ℝ) * (2 / C * (i : ℝ) ^ (7 / 16 : ℝ)) := by gcongr
      _ = C / C * 2 * ((i : ℝ) ^ (9 / 16 : ℝ) * (i : ℝ) ^ (7 / 16 : ℝ)) := by ring
      _ = 2 * i := by rw [h5, div_self hC.ne', one_mul]
  calc numMeanDuels j * (duelLength β₀ j + 1 : ℝ)
    _ ≤ 2 * ((A : ℝ) * i) ^ (1 / 2 : ℝ) * (4 * Real.exp β₀ * ((A : ℝ) * i) ^ (1 / 16 : ℝ)) := by
        gcongr
    _ = 2 * (4 * Real.exp β₀) *
          (((A : ℝ) * i) ^ (1 / 2 : ℝ) * ((A : ℝ) * i) ^ (1 / 16 : ℝ)) := by ring
    _ = C * (i : ℝ) ^ (9 / 16 : ℝ) := by rw [h4]; ring
    _ ≤ 2 * numDuels β₀ i := by
        refine le_of_mul_le_mul_right (h7.trans ?_) (show 0 < beta β₀ i by linarith)
        linarith

end Incognita.Exploration.P019
