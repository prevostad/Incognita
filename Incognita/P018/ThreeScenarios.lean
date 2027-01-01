/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.PriceLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P018, `prop:three`: three parameters suffice for a positive price

In the three-scenario model, the horizons `T_i = 2^{4^i}` and `T_i²` have the same source data,
hence the same trajectory. Pulling the arm `3` early is wasteful at `T_i`, and pulling the arm `2`
is wasteful at `T_i²`. The proof is that of the paper for the mean numbers of pulls: the constraints
are linear, so the truncated variable `z` of Steps 3 to 5 is not needed, and the values are only
bounded from above.

## Main statements

* `threeScenario_divergences`: the numbers of the paper, (eq:numbers).
* `value_threeScenario_le`: an allocation that satisfies the constraints bounds the value.
* `three_scenarios_arith`: the two regrets cannot both be small (Steps 3 to 5).
* `three_scenarios` [INC-P018, prop:three]. -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Incognita.P018

lemma targetKL_threeScenarioModel (k θ ϑ : Fin 3) : threeScenarioModel.targetKL k θ ϑ =
    LMLExplore.klBer (threeScenarioMean θ k) (threeScenarioMean ϑ k) := by
  rw [threeScenarioModel, targetKL_bernoulliSourceModel, coe_projIcc_threeScenarioMean,
    coe_projIcc_threeScenarioMean]

lemma sourceKL_threeScenarioModel (j : Fin 1) (θ ϑ : Fin 3) :
    threeScenarioModel.sourceKL j θ ϑ =
      LMLExplore.klBer ((![0.5, 0.5, 0.8] : Fin 3 → ℝ) θ) ((![0.5, 0.5, 0.8] : Fin 3 → ℝ) ϑ) := by
  have h (ϑ : Fin 3) : (Set.projIcc (0 : ℝ) 1 zero_le_one ((![0.5, 0.5, 0.8] : Fin 3 → ℝ) ϑ) : ℝ) =
      (![0.5, 0.5, 0.8] : Fin 3 → ℝ) ϑ := by
    rw [Set.projIcc_of_mem]
    fin_cases ϑ <;> norm_num
  refine (targetKL_bernoulliSourceModel (fun θ _ ↦ Set.projIcc 0 1 zero_le_one
    ((![0.5, 0.5, 0.8] : Fin 3 → ℝ) θ)) (fun θ k ↦ Set.projIcc 0 1 zero_le_one
      (threeScenarioMean θ k)) j θ ϑ).trans ?_
  rw [h, h]

/-- [INC-P018, proof of Proposition `prop:three`, (eq:numbers)] The divergences of the
three-scenario model, to two digits. -/
lemma threeScenario_divergences :
    (threeScenarioModel.targetKL 1 0 1).toReal ∈ Set.Ioo (0.74 : ℝ) 0.76 ∧
    (threeScenarioModel.targetKL 2 0 1).toReal ∈ Set.Ioo (0.75 : ℝ) 0.77 ∧
    (threeScenarioModel.targetKL 2 0 2).toReal ∈ Set.Ioo (0.33 : ℝ) 0.35 ∧
    0 < (threeScenarioModel.sourceKL 0 0 2).toReal := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l3 := Real.log_three_gt_d9
  have l3' := Real.log_three_lt_d9
  have l5 := Real.log_five_gt_d9
  have l5' := Real.log_five_lt_d9
  -- `2400 < 7 ^ 4 < 2430`, `17 ^ 3 < 5000` and `288 < 17 ^ 2`
  have h7 : 5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 < 4 * Real.log 7 := by
    have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 5 * 3 * 5 ^ 2 < 7 ^ 4 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h7' : 4 * Real.log 7 < Real.log 2 + 5 * Real.log 3 + Real.log 5 := by
    have h := Real.log_lt_log (by norm_num) (show (7 : ℝ) ^ 4 < 2 * 3 ^ 5 * 5 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h17 : 3 * Real.log 17 < 3 * Real.log 2 + 4 * Real.log 5 := by
    have h := Real.log_lt_log (by norm_num) (show (17 : ℝ) ^ 3 < 2 ^ 3 * 5 ^ 4 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h17' : 5 * Real.log 2 + 2 * Real.log 3 < 2 * Real.log 17 := by
    have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 5 * 3 ^ 2 < 17 ^ 2 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have hkl {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
      (LMLExplore.klBer p q).toReal =
        p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    rw [LMLExplore.toReal_klBer hp (Set.Ioo_subset_Icc_self hq) (LMLExplore.klBer_ne_top hq),
      InformationTheory.klBerReal_apply]
  have hdiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (x / y) = Real.log x - Real.log y :=
    Real.log_div hx.ne' hy.ne'
  have hmul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (x * y) = Real.log x + Real.log y :=
    Real.log_mul hx.ne' hy.ne'
  have e1 : (threeScenarioModel.targetKL 1 0 1).toReal = 1.4 * Real.log 2 - 0.2 * Real.log 3 := by
    rw [targetKL_threeScenarioModel, hkl (by norm_num [threeScenarioMean])
      (by norm_num [threeScenarioMean])]
    change 0.4 * Real.log (0.4 / 0.9) + (1 - 0.4) * Real.log ((1 - 0.4) / (1 - 0.9)) = _
    rw [show (0.4 / 0.9 : ℝ) = 2 * 2 / (3 * 3) by norm_num,
      show ((1 - 0.4) / (1 - 0.9) : ℝ) = 2 * 3 by norm_num, hdiv (by norm_num) (by norm_num),
      hmul two_pos two_pos, hmul three_pos three_pos, hmul two_pos three_pos]
    ring
  have e2 : (threeScenarioModel.targetKL 2 0 1).toReal =
      Real.log 2 - 0.4 * Real.log 3 - 0.3 * Real.log 17 + 0.7 * Real.log 7 := by
    rw [targetKL_threeScenarioModel, hkl (by norm_num [threeScenarioMean])
      (by norm_num [threeScenarioMean])]
    change 0.3 * Real.log (0.3 / 0.85) + (1 - 0.3) * Real.log ((1 - 0.3) / (1 - 0.85)) = _
    rw [show (0.3 / 0.85 : ℝ) = 2 * 3 / 17 by norm_num,
      show ((1 - 0.3) / (1 - 0.85) : ℝ) = 2 * 7 / 3 by norm_num, hdiv (by norm_num) (by norm_num),
      hdiv (by norm_num) (by norm_num), hmul two_pos three_pos, hmul two_pos (by norm_num)]
    ring
  have e3 : (threeScenarioModel.targetKL 2 0 2).toReal = 0.4 * (Real.log 7 - Real.log 3) := by
    rw [targetKL_threeScenarioModel, hkl (by norm_num [threeScenarioMean])
      (by norm_num [threeScenarioMean])]
    change 0.3 * Real.log (0.3 / 0.7) + (1 - 0.3) * Real.log ((1 - 0.3) / (1 - 0.7)) = _
    rw [show (0.3 / 0.7 : ℝ) = 3 / 7 by norm_num,
      show ((1 - 0.3) / (1 - 0.7) : ℝ) = 7 / 3 by norm_num, hdiv (by norm_num) (by norm_num),
      hdiv (by norm_num) (by norm_num)]
    ring
  have e4 : (threeScenarioModel.sourceKL 0 0 2).toReal = Real.log 5 - 2 * Real.log 2 := by
    rw [sourceKL_threeScenarioModel, hkl (by norm_num) (by norm_num)]
    change 0.5 * Real.log (0.5 / 0.8) + (1 - 0.5) * Real.log ((1 - 0.5) / (1 - 0.8)) = _
    rw [show (0.5 / 0.8 : ℝ) = 5 / (2 * (2 * 2)) by norm_num,
      show ((1 - 0.5) / (1 - 0.8) : ℝ) = 5 / 2 by norm_num, hdiv (by norm_num) (by norm_num),
      hdiv (by norm_num) (by norm_num), hmul two_pos (by norm_num), hmul two_pos two_pos]
    ring
  rw [e1, e2, e3, e4]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

lemma bestArm_threeScenarioModel : bestArm (threeScenarioModel.target 0) = 0 := by
  have h := gap_bestArm (ν := threeScenarioModel.target 0)
  rw [gap_threeScenarioModel] at h
  generalize bestArm (threeScenarioModel.target 0) = a at h
  revert h
  fin_cases a <;> norm_num [threeScenarioMean]

/-- Both alternatives keep the law of the best arm and make another arm better. -/
lemma alternatives_threeScenarioModel : threeScenarioModel.alternatives 0 = {1, 2} := by
  have h0 (ϑ : Fin 3) : threeScenarioModel.targetKL 0 0 ϑ = 0 := by
    rw [targetKL_threeScenarioModel, show threeScenarioMean ϑ 0 = threeScenarioMean 0 0 by
      fin_cases ϑ <;> rfl, LMLExplore.klBer_self]
  have hgap (ϑ a : Fin 3) (h : threeScenarioMean ϑ 0 < threeScenarioMean ϑ a) :
      0 < gap (threeScenarioModel.target ϑ) 0 := by
    have hm (k) : (threeScenarioModel.target ϑ k)[id] = threeScenarioMean ϑ k := by
      simp only [threeScenarioModel, bernoulliSourceModel,
        LMLExplore.Bandits.integral_id_bernoulliBandit, coe_projIcc_threeScenarioMean]
    refine (threeScenarioModel.mem_suboptimalAt_iff).2 (lt_of_lt_of_le ?_
      (le_ciSup (Set.finite_range _).bddAbove a))
    rwa [hm, hm]
  ext ϑ
  rw [StructuredModel.alternatives, bestArm_threeScenarioModel]
  simp only [Set.mem_ofPred, h0, and_true, StructuredModel.suboptimalAt, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases ϑ
  · norm_num [gap_threeScenarioModel, threeScenarioMean]
  · simpa using hgap 1 1 (by norm_num [threeScenarioMean])
  · simpa using hgap 2 2 (by norm_num [threeScenarioMean])

/-- A sum over the suboptimal arms. -/
lemma sum_erase_threeScenarioModel {inst : DecidableEq (Fin 3)} {R : Type*} [AddCommMonoid R]
    (f : Fin 3 → R) :
    ∑ k ∈ Finset.univ.erase (bestArm (threeScenarioModel.target 0)), f k = f 1 + f 2 := by
  obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
  rw [bestArm_threeScenarioModel, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    Finset.sum_pair (by decide)]

/-- The divergences that vanish: the arm `2` says nothing on `ϑ_2`, nor the source on `ϑ_1`. -/
lemma threeScenario_divergences_eq_zero : threeScenarioModel.targetKL 1 0 2 = 0 ∧
    threeScenarioModel.sourceKL 0 0 1 = 0 := by
  constructor
  · rw [targetKL_threeScenarioModel, show threeScenarioMean 2 1 = threeScenarioMean 0 1 from rfl,
      LMLExplore.klBer_self]
  · rw [sourceKL_threeScenarioModel]
    exact LMLExplore.klBer_self _

/-- [INC-P018, proof of Proposition `prop:three`, Step 1] The pulls `u` of the arm `2` and `v` of
the arm `3` that satisfy the two constraints bound the value. -/
lemma value_threeScenario_le {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h1 : 1 ≤ u * (threeScenarioModel.targetKL 1 0 1).toReal +
      v * (threeScenarioModel.targetKL 2 0 1).toReal)
    (h2 : 1 ≤ v * (threeScenarioModel.targetKL 2 0 2).toReal +
      t * (threeScenarioModel.sourceKL 0 0 2).toReal) :
    (threeScenarioModel.value 0 fun _ ↦ ENNReal.ofReal t).toReal ≤ 0.2 * u + 0.3 * v := by
  classical
  obtain ⟨z1, z2⟩ := threeScenario_divergences_eq_zero
  have hT (k ϑ) : threeScenarioModel.targetKL k 0 ϑ =
      ENNReal.ofReal (threeScenarioModel.targetKL k 0 ϑ).toReal := by
    refine (ENNReal.ofReal_toReal ?_).symm
    rw [targetKL_threeScenarioModel]
    refine LMLExplore.klBer_ne_top ?_
    fin_cases k <;> fin_cases ϑ <;> norm_num [threeScenarioMean]
  have hS : threeScenarioModel.sourceKL 0 0 2 =
      ENNReal.ofReal (threeScenarioModel.sourceKL 0 0 2).toReal := by
    refine (ENNReal.ofReal_toReal ?_).symm
    rw [sourceKL_threeScenarioModel]
    exact LMLExplore.klBer_ne_top (by norm_num)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((iInf₂_le ![0, u.toNNReal, v.toNNReal] fun ϑ hϑ ↦ ?_).trans_eq ?_)
  · rw [StructuredModel.information, sum_erase_threeScenarioModel, Fin.sum_univ_one]
    change 1 ≤ ENNReal.ofReal u * _ + ENNReal.ofReal v * _ + _
    rw [alternatives_threeScenarioModel] at hϑ
    rcases hϑ with rfl | rfl
    · rw [z2, mul_zero, add_zero, hT 1, hT 2, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hv,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.one_le_ofReal.2 h1
    · rw [z1, mul_zero, zero_add, hT 2, hS, ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul ht,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.one_le_ofReal.2 h2
  · rw [BatchedBandits.allocationCost, Fin.sum_univ_three]
    simp only [gap_threeScenarioModel]
    congr 1
    norm_num [threeScenarioMean, hu, hv]
    ring

/-- [INC-P018, proof of Proposition `prop:three`, Steps 3 to 5] With `a, b, d, s` the divergences
`κ_{2,1}, κ_{3,1}, κ_{3,2}, κ'`, let `x₁ ≤ x₂` and `y₁, y₂` be the mean numbers of pulls of the arms
`2` and `3` at the horizons of logarithms `L` and `2 L`. If they provide the evidence up to the
factor `1 - δ`, then the two regrets cannot both exceed the values by less than `c log T`, for `c`
smaller than the constant of the statement and `δ` small. -/
lemma three_scenarios_arith {a b d s c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hr : 0.2 / a < 0.3 / b) (hc : c < (1 / (0.3 / b - 0.2 / a) + 2 / (0.2 / a))⁻¹) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ {L x₁ y₁ x₂ y₂ N : ℝ}, 0 < L → s ≤ δ * L → x₁ ≤ x₂ →
      s * N ≤ L + s → (1 - δ) * L ≤ a * x₁ + b * y₁ → (1 - δ) * (2 * L) ≤ d * y₂ + s * N →
      0.2 * x₁ + 0.3 * y₁ ≤ (0.2 * (1 / a) + c) * L →
      (0.3 * (1 / (2 * d)) + c) * (2 * L) < 0.2 * x₂ + 0.3 * y₂ := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = 0.2 / a := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 0.3 / b - 0.2 / a := ⟨_, rfl⟩
  have hϱ0 : 0 < ϱ := hϱ ▸ by positivity
  have hg0 : 0 < g := hg ▸ sub_pos.2 hr
  rw [← hg, ← hϱ] at hc
  have hc1 : c / g + 2 * c / ϱ < 1 := by
    have h : 0 < 1 / g + 2 / ϱ := by positivity
    have h1 := mul_lt_mul_of_pos_right hc h
    rw [inv_mul_cancel₀ h.ne'] at h1
    exact lt_of_eq_of_lt (by ring) h1
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (c + ϱ * δ) / g + (2 * c + 0.9 * δ / d) / ϱ + δ < 1 ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h : ContinuousAt (fun δ : ℝ ↦ (c + ϱ * δ) / g + (2 * c + 0.9 * δ / d) / ϱ + δ) 0 := by
      fun_prop
    have h1 := h.tendsto.eventually_lt_const (u := 1) (by simpa using hc1)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨δ, hδ0, fun {L x₁ y₁ x₂ y₂ N} hL hs hx hN h1 h2 h3 ↦ ?_⟩
  by_contra! h4
  have ea : 0.2 * x₁ = ϱ * (a * x₁) := by rw [hϱ]; field_simp
  have eb : 0.3 * y₁ = (ϱ + g) * (b * y₁) := by rw [hϱ, hg]; field_simp; ring
  have ed : 0.3 * y₂ = 0.3 / d * (d * y₂) := by field_simp
  have e1 : 0.2 * (1 / a) = ϱ := by rw [hϱ]; ring
  have e2 : 0.3 * (1 / (2 * d)) = 0.3 / d / 2 := by field_simp
  rw [e1] at h3
  rw [e2] at h4
  -- the pulls of the arm `3` at the first horizon
  have h5 : b * y₁ ≤ (c + ϱ * δ) / g * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
    have := mul_le_mul_of_nonneg_left h1 hϱ0.le
    linarith
  -- the pulls of the arm `2`, which are still there at the second horizon
  have h6 : a * x₁ ≤ (2 * c + 0.9 * δ / d) / ϱ * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hϱ0]
    have h7 := mul_le_mul_of_nonneg_left (show L - 3 * δ * L ≤ d * y₂ by linarith)
      (show 0 ≤ 0.3 / d by positivity)
    have h8 : 0.9 * δ / d = 3 * δ * (0.3 / d) := by ring
    rw [h8]
    linarith
  have h7 := mul_lt_mul_of_pos_right hδ hL
  linarith

/-- [INC-P018, Proposition `prop:three`] In the three-scenario model, let
`ϱ_k = Δ_k(θ) / κ_k(θ, ϑ_1)` for `k ∈ {2, 3}`, `T_i = 2^{4^i}` for `i ≥ 1`, and let the sizes be
deterministic, `N'(T) = ⌈log T_i / κ'_1(θ, ϑ_2)⌉` for `T_i ≤ T < T_{i+1}` and `N'(T) = 0` for
`T < T_1`. Every consistent anytime learner satisfies
`limsup_T (E_θ[R_T] / log T - V_θ(c_T)) ≥ (1 / (ϱ_3 - ϱ_2) + 2 / ϱ_2)⁻¹ > 0.06`.

Form: the parameters `θ, ϑ_1, ϑ_2` are `0, 1, 2`, and the arms `1, 2, 3` are `0, 1, 2`, so `ϱ_2`
is `r 1` and `ϱ_3` is `r 2`. The sizes are `n T`, and an anytime learner is one learner `π` for
all the horizons. The divergences are finite and the value is at most `H_θ` (`lem:value`(b)), so
`toReal` is exact. The upper limit is in `[-∞, ∞]`, since the regret of a consistent learner
divided by `log T` may be unbounded. -/
theorem three_scenarios {r : Fin 3 → ℝ} (hr : ∀ k, r k =
      gap (threeScenarioModel.target 0) k / (threeScenarioModel.targetKL k 0 1).toReal)
    {n : ℕ → ℕ} (_hn0 : ∀ T < 2 ^ 4 ^ 1, n T = 0)
    (hn : ∀ i ≥ 1, ∀ T, 2 ^ 4 ^ i ≤ T → T < 2 ^ 4 ^ (i + 1) →
      n T = ⌈Real.log (2 ^ 4 ^ i) / (threeScenarioModel.sourceKL 0 0 2).toReal⌉₊)
    {π : PriorDataAlgorithm (Source (Fin 1)) (Fin 3)}
    (hπ : threeScenarioModel.IsConsistentLearner
      (threeScenarioModel.sourcePrior fun T ↦ constSize fun _ ↦ n T) fun _ ↦ π) :
    (((1 / (r 2 - r 1) + 2 / r 1)⁻¹ : ℝ) : EReal) ≤ limsup (fun T : ℕ ↦
        (((∫ x, onlineRegret (threeScenarioModel.target 0) x.2 ∂(priorGame
            (threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) T 0)
            (threeScenarioModel.target 0) π T)) / Real.log T -
          (threeScenarioModel.value 0 fun _ ↦ ENNReal.ofReal (n T / Real.log T)).toReal : ℝ) :
            EReal)) atTop ∧
      0.06 < (1 / (r 2 - r 1) + 2 / r 1)⁻¹ := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hd, hd'⟩, hs⟩ := threeScenario_divergences
  obtain ⟨z1, z2⟩ := threeScenario_divergences_eq_zero
  have hv := @value_threeScenario_le
  have hr1 : r 1 = 0.2 / (threeScenarioModel.targetKL 1 0 1).toReal := by
    rw [hr, gap_threeScenarioModel]; norm_num [threeScenarioMean]
  have hr2 : r 2 = 0.3 / (threeScenarioModel.targetKL 2 0 1).toReal := by
    rw [hr, gap_threeScenarioModel]; norm_num [threeScenarioMean]
  generalize ha0 : (threeScenarioModel.targetKL 1 0 1).toReal = a at *
  generalize hb0 : (threeScenarioModel.targetKL 2 0 1).toReal = b at *
  generalize hd0 : (threeScenarioModel.targetKL 2 0 2).toReal = d at *
  generalize hs0 : (threeScenarioModel.sourceKL 0 0 2).toReal = s at *
  have ha1 : 0 < a := by linarith
  have hb1 : 0 < b := by linarith
  have hd1 : 0 < d := by linarith
  have h1 : 0.2 / a < 0.2703 := by rw [div_lt_iff₀ ha1]; linarith
  have h2 : 0.3896 < 0.3 / b := by rw [lt_div_iff₀ hb1]; linarith
  rw [hr1, hr2]
  refine ⟨?_, ?_⟩
  swap
  · have h3 : 1 / (0.3 / b - 0.2 / a) < 8.4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h4 : 2 / (0.2 / a) < 7.6 := by
      rw [show 2 / (0.2 / a) = 10 * a by field_simp; norm_num]; linarith
    have h5 : 0 < 1 / (0.3 / b - 0.2 / a) := div_pos one_pos (by linarith)
    have h6 : 0 < 2 / (0.2 / a) := by positivity
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]
    exact (add_lt_add h3 h4).trans (by norm_num)
  by_contra! hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hδ'⟩ := three_scenarios_arith (s := s) ha1 hb1 hd1 (by linarith)
    (EReal.coe_lt_coe_iff.1 hc2)
  have hev := eventually_lt_of_limsup_lt hc1
  -- the mean numbers of pulls
  set E : Fin 3 → ℕ → ℝ := fun k T ↦ ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame
    (threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) T 0)
    (threeScenarioModel.target 0) π T) with hE
  have hE0 (k T) : 0 ≤ E k T := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hreg (T : ℕ) : ∫ x, onlineRegret (threeScenarioModel.target 0) x.2 ∂(priorGame
      (threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) T 0)
      (threeScenarioModel.target 0) π T) = 0.2 * E 1 T + 0.3 * E 2 T := by
    rw [integral_onlineRegret, Fin.sum_univ_three]
    simp only [gap_threeScenarioModel, hE]
    norm_num [threeScenarioMean]
  simp only [hreg, EReal.coe_lt_coe_iff] at hev
  -- the horizons
  let S : ℕ → ℕ := fun i ↦ 2 ^ 4 ^ i
  have hS : Tendsto S atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hS2 : Tendsto (fun i ↦ S i ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hS
  have hL : Tendsto (fun i ↦ Real.log (S i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hS)
  have hlog2 (i) : Real.log ((S i ^ 2 : ℕ) : ℝ) = 2 * Real.log (S i) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hSle (i) : S i ≤ S i ^ 2 := Nat.le_self_pow two_ne_zero _
  have hn1 (i) (hi : 1 ≤ i) : n (S i) = ⌈Real.log (S i) / s⌉₊ := by
    rw [hn i hi _ le_rfl (Nat.pow_lt_pow_right one_lt_two
      (Nat.pow_lt_pow_right (by norm_num) i.lt_succ_self))]
    simp [S]
  have hn2 (i) (hi : 1 ≤ i) : n (S i ^ 2) = n (S i) := by
    rw [hn1 i hi, hn i hi _ (hSle i)]
    · simp [S]
    · rw [← pow_mul]
      refine Nat.pow_lt_pow_right one_lt_two ?_
      rw [pow_succ]
      have : 0 < 4 ^ i := by positivity
      omega
  -- the sizes, and the values
  have hsize : ∀ᶠ i in atTop, 1 ≤ i ∧ 1 ≤ Real.log (S i) ∧ s ≤ δ * Real.log (S i) ∧
      Real.log (S i) ≤ s * n (S i) ∧ s * n (S i) ≤ Real.log (S i) + s := by
    filter_upwards [eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
      (hL.const_mul_atTop hδ.1).eventually_ge_atTop s] with i hi h3 h4
    have h5 := Nat.le_ceil (Real.log (S i) / s)
    have h6 := (Nat.ceil_lt_add_one (show 0 ≤ Real.log (S i) / s by positivity)).le
    rw [← hn1 i hi] at h5 h6
    refine ⟨hi, h3, h4, ?_, ?_⟩
    · rwa [div_le_iff₀' hs] at h5
    · have := mul_le_mul_of_nonneg_left h6 hs.le
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hs.ne'] at this
  have hcost : ∀ᶠ i in atTop,
      0.2 * E 1 (S i) + 0.3 * E 2 (S i) ≤ (0.2 * (1 / a) + c) * Real.log (S i) ∧
      0.2 * E 1 (S i ^ 2) + 0.3 * E 2 (S i ^ 2) ≤
        (0.3 * (1 / (2 * d)) + c) * (2 * Real.log (S i)) := by
    filter_upwards [hsize, hS.eventually hev, hS2.eventually hev] with i ⟨hi, h3, _, h5, _⟩ h6 h7
    have hl : 0 < Real.log (S i) := by linarith
    rw [hn2 i hi, hlog2] at h7
    constructor
    · have h8 := hv (u := 1 / a) (v := 0) (t := n (S i) / Real.log (S i)) (by positivity) le_rfl
        (by positivity) (by rw [zero_mul, add_zero, one_div_mul_cancel ha1.ne'])
        (by rw [zero_mul, zero_add, div_mul_eq_mul_div, le_div_iff₀ hl]; linarith)
      rw [← div_le_iff₀ hl]
      linarith
    · have h8 := hv (u := 0) (v := 1 / (2 * d)) (t := n (S i) / (2 * Real.log (S i))) le_rfl
        (by positivity) (by positivity)
        (by rw [zero_mul, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith)
        (by
          rw [show 1 / (2 * d) * d = 1 / 2 by field_simp]
          have : 1 / 2 ≤ n (S i) / (2 * Real.log (S i)) * s := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by positivity)]
            linarith
          linarith)
      rw [← div_le_iff₀ (by positivity)]
      linarith
  -- the evidence
  have hM (τ : TopologicalSpace (Fin 3)) [@DiscreteTopology (Fin 3) τ] :
      @StructuredModel.HasContinuousDivergences _ _ _ _ _ threeScenarioModel τ := by
    refine hasContinuousDivergences_bernoulliSourceModel (fun _ ↦ continuous_of_discreteTopology)
      (fun _ ↦ continuous_of_discreteTopology) (fun θ k ↦ ?_) fun θ _ ↦ ?_
    · rw [coe_projIcc_threeScenarioMean]
      fin_cases θ <;> fin_cases k <;> norm_num [threeScenarioMean]
    · rw [Set.projIcc_of_mem] <;> fin_cases θ <;> norm_num
  let _ : MetricSpace (Fin 3) := MetricSpace.induced Fin.val Fin.val_injective inferInstance
  have hbd (T : ℕ → ℕ) (hT : ∀ᶠ i in atTop, 0 ≤ Real.log (T i) ∧
      0.2 * E 1 (T i) + 0.3 * E 2 (T i) ≤ (1 + |c|) * Real.log (T i)) :
      ∀ᶠ i in atTop, ∀ k ≠ bestArm (threeScenarioModel.target 0),
        E k (T i) ≤ 5 * (1 + |c|) * Real.log (T i) := by
    filter_upwards [hT] with i ⟨hl, h3⟩ k hk
    rw [bestArm_threeScenarioModel] at hk
    have h4 := hE0 1 (T i)
    have h5 := hE0 2 (T i)
    fin_cases k
    · exact absurd rfl hk
    · change E 1 (T i) ≤ _; linarith
    · change E 2 (T i) ≤ _; linarith
  have hsz {i : ℕ} (h3 : s * n (S i) ≤ Real.log (S i) + s) (h4 : 1 ≤ Real.log (S i)) :
      (n (S i) : ℝ) ≤ (1 / s + 1) * Real.log (S i) := by
    have h5 : (n (S i) : ℝ) ≤ Real.log (S i) / s + 1 := by
      rw [← mul_le_mul_iff_right₀ hs, mul_add, mul_div_cancel₀ _ hs.ne', mul_one]; exact h3
    linarith [show (1 / s + 1) * Real.log (S i) = Real.log (S i) / s + Real.log (S i) by ring]
  have hev1 {ϑ : Fin 3} (hϑ : ϑ ∈ threeScenarioModel.alternatives 0) {T : ℕ → ℕ}
      (hT : Tendsto T atTop atTop) := eventually_le_integral_evidence_of_le_mul (by simp)
    (hM PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    zero_mem_uniqueOptimal_threeScenarioModel hϑ (n := fun T _ ↦ n T) hπ hT
    (A := 1 / s + 1) (by positivity) (C := 5 * (1 + |c|)) (hC0 := by positivity) (hδ := hδ)
  have he1 := hev1 (ϑ := 1) (by rw [alternatives_threeScenarioModel]; simp) hS
    (by filter_upwards [hsize] with i ⟨_, h3, _, _, h6⟩ _ using hsz h6 h3) (hbd S (by
      filter_upwards [hsize, hcost] with i ⟨_, h3, _⟩ ⟨h4, _⟩
      refine ⟨by linarith, h4.trans ?_⟩
      gcongr
      · rw [mul_one_div]; linarith
      · exact le_abs_self c))
  have he2 := hev1 (ϑ := 2) (by rw [alternatives_threeScenarioModel]; simp) hS2
    (by
      filter_upwards [hsize] with i ⟨hi, h3, _, _, h6⟩ _
      rw [hn2 i hi, hlog2]
      refine (hsz h6 h3).trans ?_
      gcongr
      linarith) (hbd _ (by
      filter_upwards [hsize, hcost] with i ⟨_, h3, _⟩ ⟨_, h4⟩
      rw [hlog2]
      refine ⟨by linarith, h4.trans ?_⟩
      gcongr
      · rw [mul_one_div, div_le_one (by positivity)]; linarith
      · exact le_abs_self c))
  obtain ⟨i, ⟨hi, h3, h4, h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ :=
    (hsize.and (hcost.and (he1.and he2))).exists
  rw [sum_erase_threeScenarioModel, Fin.sum_univ_one] at h9 h10
  rw [z2, ha0, hb0, ENNReal.toReal_zero, zero_mul, add_zero] at h9
  rw [z1, hd0, hs0, ENNReal.toReal_zero, zero_mul, zero_add, hlog2, hn2 i hi] at h10
  refine (hδ' (by linarith) h4 (x₁ := E 1 (S i)) (x₂ := E 1 (S i ^ 2)) ?_ h6 h9 h10 h7).not_ge h8
  have h11 : threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) (S i ^ 2) 0 =
      threeScenarioModel.sourcePrior (fun T ↦ constSize fun _ ↦ n T) (S i) 0 := by
    simp only [StructuredModel.sourcePrior, hn2 i hi]
  simp only [hE, h11]
  exact integral_onlineCount_mono _ _ π 1 (hSle i)

end Incognita.P018
