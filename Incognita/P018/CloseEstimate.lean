/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Evidence
public import Incognita.P018.RobustPlan
public import Incognita.TransferBandits.AnytimePlanTestCommit

/-! # P018, `lem:cost`: a close estimate costs little more

The robust plan of `lem:plan` for `θ` is nearly sufficient for a close parameter `θ'`, in the epoch
`u` and in all the epochs from `v` on, and a small addition repairs the error. The addition works
against every alternative that the best arm alone does not exclude.

All the errors are at most a constant times `1 / w_u²`, since `w_u ≤ w_v + 1 / w_v²` by (S6).

## Main statements

* `tendsto_width_epochHorizon`, `epoch_ratio`: the factors `w_v` and `w_u`.
* `abs_missingEvidence_sub_le` (claim (b)), `missingEvidence_le_max_add` (Step 2 of claim (c)).
* `eventually_exists_sufficientPurchase` (Step 3 of claim (c)).
* `close_estimate` [INC-P018, lem:cost]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Topology Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le)

open scoped ENNReal NNReal

namespace Incognita.P018

/-! ### The factors of the epochs -/

section Epochs

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} {S : Schedule α}

/-- The log-horizons of the epochs tend to infinity: `L_{u+1} - L_u = L_u / w_u ≥ 1`. -/
lemma tendsto_logEpoch (hS : M.IsSlowSchedule S) : Tendsto S.logEpoch atTop atTop := by
  refine tendsto_atTop_mono (fun u ↦ ?_) tendsto_natCast_atTop_atTop
  induction u with
  | zero => simpa using zero_le_one.trans (S.one_le_logEpoch 0)
  | succ u ih =>
    have hw := S.one_le_width _ (S.start_le_epochHorizon u)
    have hL := S.one_le_logEpoch u
    have h1 : S.width (S.epochHorizon u) ≤ S.logEpoch u :=
      (hS.width_le_rpow _ (S.start_le_epochHorizon u)).trans (by
        rw [S.log_epochHorizon]; exact Real.rpow_le_self_of_one_le hL (by norm_num))
    have h2 := (one_le_div (zero_lt_one.trans_le hw)).2 h1
    change _ ≤ S.logEpoch u * (1 + 1 / S.width (S.epochHorizon u))
    rw [mul_add, mul_one, mul_one_div]
    push_cast
    linarith

/-- The factors `w_u` of the epochs tend to infinity. -/
lemma tendsto_width_epochHorizon (hS : M.IsSlowSchedule S) :
    Tendsto (fun u ↦ S.width (S.epochHorizon u)) atTop atTop :=
  hS.tendsto_width.comp (Real.tendsto_exp_atTop.comp (tendsto_logEpoch hS))

/-- Every constant times `1 / w_u²` is small for `u` large. -/
lemma eventually_mul_inv_sq_width_le (hS : M.IsSlowSchedule S) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u in atTop, A * (S.width (S.epochHorizon u) ^ 2)⁻¹ ≤ c := by
  have h := ((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_width_epochHorizon hS)))).const_mul A
  rw [mul_zero] at h
  exact h.eventually_le_const hc

/-- [INC-P018, proof of Lemma `lem:cost`, (eq:u1)] The factors of two epochs `v ≤ u` with
`L_v ≥ √L_u`, when `w_u ≥ 3`: they differ by at most `2 / w_u²`. -/
lemma epoch_ratio (hS : M.IsSlowSchedule S) {u v : ℕ} (hvu : v ≤ u)
    (hL : √(S.logEpoch u) ≤ S.logEpoch v) (hu : 3 ≤ S.width (S.epochHorizon u)) :
    S.width (S.epochHorizon v) ≤ S.width (S.epochHorizon u) ∧
      S.width (S.epochHorizon u) - 1 ≤ S.width (S.epochHorizon v) ∧
      S.width (S.epochHorizon u) ^ 3 ≤ 2 * S.width (S.epochHorizon v) ^ 3 ∧
      (S.width (S.epochHorizon v) ^ 2)⁻¹ ≤ 2 * (S.width (S.epochHorizon u) ^ 2)⁻¹ ∧
      S.width (S.epochHorizon u) ≤
        S.width (S.epochHorizon v) + 2 * (S.width (S.epochHorizon u) ^ 2)⁻¹ := by
  have hT : S.epochHorizon v ≤ S.epochHorizon u := Real.exp_le_exp.2 (S.logEpoch_mono hvu)
  have h1 := hS.width_mono _ _ (S.start_le_epochHorizon v) hT
  have h2 := hS.width_le_add _ _ (S.start_le_epochHorizon v) hT (by
    rw [S.log_epochHorizon, S.log_epochHorizon]
    exact (Real.sqrt_le_left (zero_le_one.trans (S.one_le_logEpoch v))).1 hL)
  have h3 := S.one_le_width _ (S.start_le_epochHorizon v)
  generalize S.width (S.epochHorizon v) = a at *
  generalize S.width (S.epochHorizon u) = b at *
  have h4 : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h3)
  have h5 : 2 ≤ a := by linarith
  have h6 : (a ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h7 : b ≤ 9 / 8 * a := by linarith
  have h8 : b ^ 2 ≤ (9 / 8 * a) ^ 2 := by gcongr
  have h9 : b ^ 3 ≤ (9 / 8 * a) ^ 3 := by gcongr
  have h10 : (a ^ 2)⁻¹ ≤ 2 * (b ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a]
  exact ⟨h1, by linarith, by nlinarith [show 0 < a ^ 3 by positivity], h10, by linarith⟩

/-- The number `η_v = w_v^{-3}` is at most `2 / w_u²`, under the bounds of `epoch_ratio`. -/
lemma inv_cube_le {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (h : b ^ 3 ≤ 2 * a ^ 3) :
    (a ^ 3)⁻¹ ≤ 2 * (b ^ 2)⁻¹ ∧ b * (a ^ 3)⁻¹ ≤ 2 * (b ^ 2)⁻¹ := by
  have h1 : b * (a ^ 3)⁻¹ ≤ 2 * (b ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [h, show b * b ^ 2 = b ^ 3 by ring]
  exact ⟨(le_mul_of_one_le_left (by positivity) hb).trans h1, h1⟩

end Epochs

/-! ### Claims (a) and (b) -/

section Close

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} {S : Schedule α} {θ θ' ϑ : Θ}

/-- [INC-P018, Lemma `lem:cost`(a)] A parameter whose means are within `η < Δ_min / 2` of those of
`θ ∈ Θ_1` is in `Θ_1`, with the same best arm, and its gaps are within `2 η` of those of `θ`. -/
lemma mem_uniqueOptimal_of_abs_mean_sub_le (hθ : θ ∈ M.uniqueOptimal) {η : ℝ}
    (hη : 2 * η < minGap (M.target θ))
    (h : ∀ k, |(M.target θ' k)[id] - (M.target θ k)[id]| ≤ η) :
    θ' ∈ M.uniqueOptimal ∧ bestArm (M.target θ') = bestArm (M.target θ) ∧
      ∀ k, |gap (M.target θ') k - gap (M.target θ) k| ≤ 2 * η := by
  have hlt (k : α) (hk : k ≠ bestArm (M.target θ)) :
      (M.target θ' k)[id] < (M.target θ' (bestArm (M.target θ)))[id] := by
    have h1 := minGap_le (hθ k hk)
    rw [gap_eq_bestArm_sub] at h1
    linarith [(abs_le.1 (h k)).2, (abs_le.1 (h (bestArm (M.target θ)))).1]
  have hb := LMLExplore.Bandits.bestArm_eq_of_forall_lt hlt
  refine ⟨fun k hk ↦ ?_, hb, fun k ↦ ?_⟩
  · rw [hb] at hk
    rw [gap_eq_bestArm_sub, hb]
    exact sub_pos.2 (hlt k hk)
  · rw [gap_eq_bestArm_sub, gap_eq_bestArm_sub, hb, abs_le]
    have h1 := abs_le.1 (h k)
    have h2 := abs_le.1 (h (bestArm (M.target θ)))
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [Fintype α] [Nonempty α] in
/-- The divergences are at most `κ̄`, in real numbers. -/
lemma toReal_KL_le_divergenceBound (h : M.divergenceBound ≠ ∞) (θ ϑ : Θ) :
    (∀ k, (M.targetKL k θ ϑ).toReal ≤ M.divergenceBound.toReal) ∧
      ∀ j, (M.sourceKL j θ ϑ).toReal ≤ M.divergenceBound.toReal :=
  ⟨fun k ↦ ENNReal.toReal_mono h (le_add_left (le_sup_of_le_left
    (le_iSup_of_le k (le_iSup₂_of_le θ ϑ le_rfl)))),
  fun j ↦ ENNReal.toReal_mono h (le_add_left (le_sup_of_le_right
    (le_iSup_of_le j (le_iSup₂_of_le θ ϑ le_rfl))))⟩

variable [Fintype ι]

/-- [INC-P018, Lemma `lem:cost`(b)] The missing evidences of `θ` and of a `v`-close parameter with
the same best arm differ by at most `C_2 L_u / w_u²`, if `w_u³ ≤ 2 w_v³`. -/
lemma abs_missingEvidence_sub_le (hκ : M.divergenceBound ≠ ∞) (hS : M.IsSlowSchedule S)
    {n : ι → ℕ} {u v : ℕ} (hvu : v ≤ u)
    (hw : S.width (S.epochHorizon u) ^ 3 ≤ 2 * S.width (S.epochHorizon v) ^ 3)
    (hc : M.IsEpochClose S n v θ θ') (hb : bestArm (M.target θ') = bestArm (M.target θ)) (ϑ : Θ) :
    |M.missingEvidence S n u θ' ϑ - M.missingEvidence S n u θ ϑ| ≤
      (2 * (1 + Fintype.card ι) + 2 * Fintype.card ι * M.divergenceBound.toReal) *
        S.logEpoch u / S.width (S.epochHorizon u) ^ 2 := by
  have hL : 0 ≤ S.logEpoch u := zero_le_one.trans (S.one_le_logEpoch u)
  have hwu := S.one_le_width _ (S.start_le_epochHorizon u)
  have hwv := S.one_le_width _ (S.start_le_epochHorizon v)
  have hη := (inv_cube_le (zero_lt_one.trans_le hwv) hwu hw).2
  have hn0 : (initialPulls (S.epochHorizon v) : ℝ) ≤
      2 * S.logEpoch u / S.width (S.epochHorizon u) ^ 2 := by
    have h2 := initialPulls_le_div hS (S.start_le_epochHorizon u)
    rw [S.log_epochHorizon] at h2
    refine (Nat.cast_le.2 (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))).trans h2
    simpa only [S.log_epochHorizon] using S.logEpoch_mono hvu
  set w := S.width (S.epochHorizon u)
  set L := S.logEpoch u
  set η := (S.width (S.epochHorizon v) ^ 3)⁻¹
  set B := M.divergenceBound.toReal
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hη0 : 0 ≤ η := by positivity
  have hwL : w * L * η ≤ 2 * L / w ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hη hL, show 2 * (w ^ 2)⁻¹ * L = 2 * L / w ^ 2 by ring]
  -- the term of the best arm, and that of each source
  have h1 : |w * L * ((M.targetKL (bestArm (M.target θ)) θ' ϑ).toReal -
      (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal)| ≤ 2 * L / w ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hc.targetKL _ ϑ) (by positivity)).trans hwL
  have h2 (j : ι) : |min (n j : ℝ) (w * L) * ((M.sourceKL j θ' ϑ).toReal -
      (M.sourceKL j θ ϑ).toReal)| ≤ 2 * L / w ^ 2 * (1 + B) := by
    have hm : 0 ≤ min (n j : ℝ) (w * L) := le_min (Nat.cast_nonneg _) (by positivity)
    have hq : 0 ≤ 2 * L / w ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hm]
    rcases le_or_gt (initialPulls (S.epochHorizon v)) (n j) with hj | hj
    · exact ((mul_le_mul (min_le_right _ _) (hc.sourceKL j hj ϑ) (abs_nonneg _)
        (by positivity)).trans hwL).trans (le_mul_of_one_le_right hq (by linarith))
    · have h3 : (n j : ℝ) ≤ initialPulls (S.epochHorizon v) := by exact_mod_cast hj.le
      have h6 : |(M.sourceKL j θ' ϑ).toReal - (M.sourceKL j θ ϑ).toReal| ≤ 1 + B :=
        (abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg
          ((toReal_KL_le_divergenceBound hκ _ _).2 j) ENNReal.toReal_nonneg
          ((toReal_KL_le_divergenceBound hκ _ _).2 j)).trans (by linarith)
      exact mul_le_mul ((min_le_left _ _).trans (h3.trans hn0)) h6 (abs_nonneg _) hq
  have h3 : M.missingEvidence S n u θ' ϑ - M.missingEvidence S n u θ ϑ =
      -(w * L * ((M.targetKL (bestArm (M.target θ)) θ' ϑ).toReal -
        (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal)) -
      ∑ j, min (n j : ℝ) (w * L) * ((M.sourceKL j θ' ϑ).toReal - (M.sourceKL j θ ϑ).toReal) := by
    simp only [StructuredModel.missingEvidence, hb, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h3]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ h2 j))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- [INC-P018, proof of Lemma `lem:cost`(c), Step 2] The evidence that was missing in an epoch
`s ≤ u` is at most the one that is missing in the epoch `u`, up to a small error. -/
lemma missingEvidence_le_max_add (hκ : M.divergenceBound ≠ ∞) {n : ι → ℕ} {s u : ℕ} (hsu : s ≤ u)
    (hw : S.width (S.epochHorizon s) ≤ S.width (S.epochHorizon u)) (hζ : 0 ≤ M.epochMargin S u)
    (hζs : 0 ≤ M.epochMargin S s) (θ ϑ : Θ) :
    M.missingEvidence S n s θ ϑ ≤ max (M.missingEvidence S n u θ ϑ) 0 +
      (M.epochMargin S s + (1 + Fintype.card ι) * M.divergenceBound.toReal *
        (S.width (S.epochHorizon u) - S.width (S.epochHorizon s))) * S.logEpoch u := by
  have hLs : 0 < S.logEpoch s := zero_lt_one.trans_le (S.one_le_logEpoch s)
  have hLu : 0 < S.logEpoch u := zero_lt_one.trans_le (S.one_le_logEpoch u)
  have hLsu := S.logEpoch_mono hsu
  have hK := toReal_KL_le_divergenceBound hκ θ ϑ
  set B := M.divergenceBound.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have herr : 0 ≤ (M.epochMargin S s + (1 + Fintype.card ι) * B *
      (S.width (S.epochHorizon u) - S.width (S.epochHorizon s))) * S.logEpoch u :=
    mul_nonneg (add_nonneg hζs (mul_nonneg (by positivity) (sub_nonneg.2 hw))) hLu.le
  rcases le_or_gt (M.missingEvidence S n s θ ϑ) 0 with h0 | h0
  · exact h0.trans (add_nonneg (le_max_right _ _) herr)
  refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
  set q := S.logEpoch u / S.logEpoch s
  have hq1 : 1 ≤ q := (one_le_div hLs).2 hLsu
  have hqL : q * S.logEpoch s = S.logEpoch u := div_mul_cancel₀ _ hLs.ne'
  refine (le_mul_of_one_le_left h0.le hq1).trans ?_
  unfold StructuredModel.missingEvidence
  set wu := S.width (S.epochHorizon u)
  set ws := S.width (S.epochHorizon s)
  set Lu := S.logEpoch u
  set Ls := S.logEpoch s
  set κ := (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal
  have hwL : 0 ≤ (wu - ws) * Lu := mul_nonneg (sub_nonneg.2 hw) hLu.le
  have h1 (j : ι) : min (n j : ℝ) (wu * Lu) * (M.sourceKL j θ ϑ).toReal - B * (wu - ws) * Lu ≤
      q * (min (n j : ℝ) (ws * Ls) * (M.sourceKL j θ ϑ).toReal) := by
    have h2 : min (n j : ℝ) (wu * Lu) - (wu - ws) * Lu ≤ q * min (n j : ℝ) (ws * Ls) := by
      rcases min_choice (n j : ℝ) (ws * Ls) with h | h <;> rw [h]
      · have := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (n j)) hq1
        linarith [min_le_left (n j : ℝ) (wu * Lu)]
      · have : q * (ws * Ls) = ws * Lu := by rw [← hqL]; ring
        linarith [min_le_right (n j : ℝ) (wu * Lu)]
    linarith [mul_le_mul_of_nonneg_right h2 (ENNReal.toReal_nonneg (a := M.sourceKL j θ ϑ)),
      mul_le_mul_of_nonneg_left (hK.2 j) hwL]
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  have h3 : (wu - ws) * Lu * κ ≤ (wu - ws) * Lu * B := mul_le_mul_of_nonneg_left (hK.1 _) hwL
  have h4 : 0 ≤ M.epochMargin S u * Lu := mul_nonneg hζ hLu.le
  calc _ = (1 + M.epochMargin S s) * (q * Ls) - ws * (q * Ls) * κ -
        q * ∑ j, min (n j : ℝ) (ws * Ls) * (M.sourceKL j θ ϑ).toReal := by ring
    _ ≤ _ := by rw [hqL]; linarith

open Classical in
/-- The constraint of `lem:plan` for the sizes `n / L`, in real numbers. -/
lemma real_constraint_of_robust_plan (hM : ∀ k, M.targetKL k θ ϑ ≠ ∞)
    (hM' : ∀ j, M.sourceKL j θ ϑ ≠ ∞) {x : α → ℝ≥0} {n : ι → ℕ} {w L ζ : ℝ} (hw : 0 ≤ w)
    (hL : 0 < L) (hζ : 0 ≤ ζ)
    (h : 1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ +
      M.information θ x (fun j ↦ min (ENNReal.ofReal (n j / L)) (ENNReal.ofReal w)) ϑ) :
    (1 + ζ) * L ≤ w * L * (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal +
      L * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * (M.targetKL k θ ϑ).toReal +
      ∑ j, min (n j : ℝ) (w * L) * (M.sourceKL j θ ϑ).toReal := by
  simp only [StructuredModel.information, ← ENNReal.ofReal_min] at h
  have hx (k : α) : (x k : ℝ≥0∞) * M.targetKL k θ ϑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hM k)
  have hj (j : ι) : ENNReal.ofReal (min (n j / L) w) * M.sourceKL j θ ϑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM' j)
  have hx' := ENNReal.sum_ne_top.2 fun k (_ : k ∈ Finset.univ.erase (bestArm (M.target θ))) ↦ hx k
  have hj' := ENNReal.sum_ne_top.2 fun j (_ : j ∈ Finset.univ) ↦ hj j
  have hs := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w)) (hM (bestArm (M.target θ)))
  have hm (j : ι) : 0 ≤ min (n j / L) w := by positivity
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, ENNReal.add_ne_top.2 ⟨hx', hj'⟩⟩) h
  rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hs (ENNReal.add_ne_top.2 ⟨hx', hj'⟩), ENNReal.toReal_add hx' hj',
    ENNReal.toReal_sum fun k _ ↦ hx k, ENNReal.toReal_sum fun j _ ↦ hj j] at h1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal hζ,
    ENNReal.toReal_ofReal (hm _), ENNReal.toReal_one, ENNReal.coe_toReal] at h1
  have h2 (j : ι) : min (n j : ℝ) (w * L) = L * min (n j / L) w := by
    rw [mul_min_of_nonneg _ _ hL.le, mul_div_cancel₀ _ hL.ne', mul_comm w]
  simp only [h2, mul_assoc L, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left h1 hL.le]

omit [MeasurableSpace α] [Nonempty α] in
open Classical in
/-- An error `c` in each term is an error of at most `K c` in a sum over the arms `k ≠ s`. -/
lemma sum_erase_le_add {s : α} {f g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ≠ s, f k ≤ g k + c) :
    ∑ k ∈ Finset.univ.erase s, f k ≤
      ∑ k ∈ Finset.univ.erase s, g k + Fintype.card α * c := by
  refine (Finset.sum_le_sum fun k hk ↦ h k (Finset.ne_of_mem_erase hk)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact Finset.card_le_univ _

end Close

/-! ### Claim (c) -/

section Purchase

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {M : StructuredModel Θ α ι} {S : Schedule α} {θ : Θ}

open Classical in
/-- [INC-P018, proof of Lemma `lem:cost`, Setting] The best arm excludes, with a uniform divergence
`κ₀ > 0`, the parameters of `𝓑_{k⋆}` that the other arms do not exclude. -/
lemma exists_pos_le_targetKL_bestArm [Finite ι] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal ≤
        minGap (M.target θ) ^ 2 → κ₀ ≤ (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal := by
  have hc (k : α) : Continuous fun ϑ ↦ (M.targetKL k θ ϑ).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      ((hM.continuous_targetKL k).comp (Continuous.prodMk_right θ))
      fun ϑ ↦ hM.targetKL_ne_top k θ ϑ
  set D : Set Θ := closure (M.suboptimalAt (bestArm (M.target θ))) ∩
    {ϑ | ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal ≤
      minGap (M.target θ) ^ 2}
  have hDc : IsCompact D := (isClosed_closure.inter
    (isClosed_le (continuous_finsetSum _ fun k _ ↦ hc k) continuous_const)).isCompact
  rcases D.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun ϑ hϑ h' ↦ absurd (show ϑ ∈ D from ⟨subset_closure hϑ, h'⟩) (by simp [h])⟩
  obtain ⟨ϑ₀, hϑ₀, hmin⟩ := hDc.exists_isMinOn h (hc (bestArm (M.target θ))).continuousOn
  refine ⟨_, ENNReal.toReal_pos (fun h0 ↦ ?_) (hM.targetKL_ne_top _ θ ϑ₀),
    fun ϑ hϑ h' ↦ hmin ⟨subset_closure hϑ, h'⟩⟩
  have h1 := information_ge hK hM hθ (ϑ := ϑ₀) ⟨hϑ₀.1, h0⟩
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun k _ ↦ hM.targetKL_ne_top k θ ϑ₀),
    ENNReal.toReal_sum fun k _ ↦ hM.targetKL_ne_top k θ ϑ₀] at h1
  have h2 := hϑ₀.2
  simp only [Set.mem_ofPred_eq] at h2
  linarith [pow_pos (minGap_pos hK hθ) 2]

variable [Fintype ι]

/-- [INC-P018, proof of Lemma `lem:cost`(c), Step 3] For `u` large, the robust plan of `θ` with a
small addition is a sufficient purchase for every `v`-close parameter `θ'`, and it costs at most
`(V̄_θ(n / L_u) + ε) L_u`. -/
lemma eventually_exists_sufficientPurchase (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S) (hθ : θ ∈ M.uniqueOptimal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ (n : ι → ℕ) (v : ℕ), v ≤ u → √(S.logEpoch u) ≤ S.logEpoch v →
      ∀ θ' : Θ, M.IsEpochClose S n v θ θ' → ∃ y ∈ M.sufficientPurchases S n v u θ',
        ENNReal.ofReal (allocationCost y (M.target θ')) ≤
          (M.closedValue θ (fun j ↦ ENNReal.ofReal (n j / S.logEpoch u)) + ENNReal.ofReal ε) *
            ENNReal.ofReal (S.logEpoch u) := by
  classical
  have hκ : M.divergenceBound ≠ ∞ := (model_continuous hK hM).2.2.2.2.2.2
  obtain ⟨κ₀, hκ₀, hdich⟩ := exists_pos_le_targetKL_bestArm hK hM hθ
  obtain ⟨w₀, X, ζ, -, hX, hζ, hplan⟩ := robust_plan hK hM hθ subset_rfl isClosed_closure
    (half_pos hε)
  have hΔ := minGap_pos hK hθ
  set Δ := minGap (M.target θ)
  set b := bestArm (M.target θ) with hb
  set B := M.divergenceBound.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  set K : ℝ := (Fintype.card α : ℝ)
  set J : ℝ := (Fintype.card ι : ℝ)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  set C₀ : ℝ := 3 * K + 4 + J * (5 + 4 * B) with hC₀
  set C₂ : ℝ := 2 * (1 + J) + 2 * J * B with hC₂
  set C : ℝ := 2 * C₂ + 2 * C₀ + 2 * ((1 + J) * B) with hC
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hW := tendsto_width_epochHorizon hS
  have hQ := @eventually_mul_inv_sq_width_le _ _ _ _ _ _ _ _ hS
  filter_upwards [hW.eventually_ge_atTop (max 3 w₀), hW.eventually_ge_atTop (4 / κ₀ + 1),
    hQ C₀ hζ, hQ (2 * C₀) one_pos, hQ (K * 2) (half_pos (pow_pos hΔ 2)), hQ 2 (half_pos hκ₀),
    hQ 8 hΔ, hQ (K * (2 * 2 * X + 2 * (C + K * X * 2) / Δ ^ 2)) (half_pos hε)]
    with u h3w hκw hq1 hq2 hq3 hq4 hq5 hq6 n v hvu hLv θ' hc
  have hwu := (le_max_left _ _).trans h3w
  have hL : 0 < S.logEpoch u := zero_lt_one.trans_le (S.one_le_logEpoch u)
  obtain ⟨-, -, hv3, -, -⟩ := epoch_ratio hS hvu hLv hwu
  have hwv : 0 < S.width (S.epochHorizon v) :=
    zero_lt_one.trans_le (S.one_le_width _ (S.start_le_epochHorizon v))
  have hηQ := (inv_cube_le hwv (by linarith) hv3).1
  have hmarg (s : ℕ) : M.epochMargin S s = C₀ * (S.width (S.epochHorizon s) ^ 2)⁻¹ :=
    div_eq_mul_inv _ _
  have hmarg0 (s : ℕ) : 0 ≤ M.epochMargin S s := by rw [hmarg]; positivity
  set η := (S.width (S.epochHorizon v) ^ 3)⁻¹
  set Q := (S.width (S.epochHorizon u) ^ 2)⁻¹
  have hη0 : 0 ≤ η := by positivity
  have hQ0 : 0 < Q := by positivity
  obtain ⟨-, hb', hgap⟩ := mem_uniqueOptimal_of_abs_mean_sub_le hθ (η := η)
    (show 2 * η < Δ by linarith) hc.mean
  obtain ⟨x, hxX, hxcost, hx⟩ := hplan (S.width (S.epochHorizon u)) ((le_max_right _ _).trans h3w)
    fun j ↦ ENNReal.ofReal (n j / S.logEpoch u)
  -- the addition `2 r / Δ_min²`
  set r : ℝ := C * Q + K * X * η with hr
  have hr0 : 0 ≤ r := by positivity
  set y : α → ℝ≥0 := fun k ↦ ((x k + 2 * r / Δ ^ 2) * S.logEpoch u).toNNReal
  have hyk (k : α) : (y k : ℝ) = (x k + 2 * r / Δ ^ 2) * S.logEpoch u :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨y, fun s hs ϑ hϑ ↦ ?_, ?_⟩
  · rw [hb', ← hb] at hϑ ⊢
    obtain ⟨hsu, hs1, hs3, hs2, hsw⟩ :=
      epoch_ratio hS hs.2 (hLv.trans (S.logEpoch_mono hs.1)) hwu
    have hsLs : 0 < S.logEpoch s := zero_lt_one.trans_le (S.one_le_logEpoch s)
    have hsL : S.logEpoch s ≤ S.logEpoch u := S.logEpoch_mono hs.2
    have hws0 := zero_le_one.trans (S.one_le_width _ (S.start_le_epochHorizon s))
    have hsQ {A : ℝ} (hA : 0 ≤ A) : A * (S.width (S.epochHorizon s) ^ 2)⁻¹ ≤ 2 * A * Q := by
      linarith [mul_le_mul_of_nonneg_left hs2 hA]
    have hζs : M.epochMargin S s ≤ 2 * C₀ * Q := (hmarg s).trans_le (hsQ hC₀0)
    by_cases hcase : ∑ k ∈ Finset.univ.erase b, (M.targetKL k θ ϑ).toReal ≤ Δ ^ 2
    · -- the best arm excludes `ϑ`
      refine le_trans ?_ (Finset.sum_nonneg fun k _ ↦ by positivity)
      have h1 : κ₀ / 2 ≤ (M.targetKL b θ' ϑ).toReal := by
        linarith [hdich ϑ hϑ hcase, (abs_le.1 (hc.targetKL b ϑ)).1]
      have h2 : 4 ≤ S.width (S.epochHorizon s) * κ₀ :=
        (div_le_iff₀ hκ₀).1 (by linarith)
      have h3 : 0 ≤ ∑ j, min (n j : ℝ) (S.width (S.epochHorizon s) * S.logEpoch s) *
          (M.sourceKL j θ' ϑ).toReal := by
        have := mul_nonneg hws0 hsLs.le
        exact Finset.sum_nonneg fun j _ ↦ by positivity
      have h4 : 2 ≤ S.width (S.epochHorizon s) * (M.targetKL b θ' ϑ).toReal := by
        linarith [mul_le_mul_of_nonneg_left h1 hws0]
      have h5 := mul_le_mul_of_nonneg_right h4 hsLs.le
      have h6 := mul_le_mul_of_nonneg_right (hζs.trans hq2) hsLs.le
      unfold StructuredModel.missingEvidence
      rw [hb', ← hb]
      linarith
    · -- the plan and the addition exclude `ϑ`
      push Not at hcase
      have h1 : Δ ^ 2 / 2 ≤ ∑ k ∈ Finset.univ.erase b, (M.targetKL k θ' ϑ).toReal := by
        have h2 := sum_erase_le_add (s := b) hη0 fun k _ ↦
          show (M.targetKL k θ ϑ).toReal ≤ (M.targetKL k θ' ϑ).toReal + η by
            linarith [(abs_le.1 (hc.targetKL k ϑ)).1]
        have h3 : K * η ≤ K * (2 * Q) := by gcongr
        linarith
      have h2 := sum_erase_le_add (s := b) (mul_nonneg hX.le hη0) fun k hk ↦
        show (x k : ℝ) * (M.targetKL k θ ϑ).toReal ≤ x k * (M.targetKL k θ' ϑ).toReal + X * η by
          have h4 : (x k : ℝ) * (M.targetKL k θ ϑ).toReal ≤
              x k * ((M.targetKL k θ' ϑ).toReal + η) := by
            gcongr; linarith [(abs_le.1 (hc.targetKL k ϑ)).1]
          linarith [mul_le_mul_of_nonneg_right (hxX k hk) hη0]
      have h3 := real_constraint_of_robust_plan (hM.targetKL_ne_top · θ ϑ)
        (hM.sourceKL_ne_top · θ ϑ) (by linarith) hL hζ.le (hx ϑ (subset_closure hϑ))
      have h4 : max (M.missingEvidence S n u θ ϑ) 0 ≤
          S.logEpoch u * ∑ k ∈ Finset.univ.erase b, (x k : ℝ) * (M.targetKL k θ ϑ).toReal := by
        refine max_le ?_ (mul_nonneg hL.le (Finset.sum_nonneg fun k _ ↦ by positivity))
        unfold StructuredModel.missingEvidence
        linarith [mul_le_mul_of_nonneg_right ((hmarg u).trans_le hq1) hL.le]
      have h5 : M.missingEvidence S n s θ' ϑ ≤ M.missingEvidence S n s θ ϑ +
          2 * C₂ * Q * S.logEpoch u := by
        have h6 := (abs_le.1 (abs_missingEvidence_sub_le hκ hS (n := n) hs.1
          ((pow_le_pow_left₀ hws0 hsu 3).trans hv3) hc hb' ϑ)).2
        have h7 : C₂ * S.logEpoch s / S.width (S.epochHorizon s) ^ 2 ≤
            2 * C₂ * Q * S.logEpoch u := by
          rw [mul_div_right_comm, div_eq_mul_inv]
          exact mul_le_mul (hsQ hC₂0) hsL hsLs.le (by positivity)
        linarith
      have h6 := missingEvidence_le_max_add hκ (n := n) hs.2 hsu (hmarg0 u) (hmarg0 s) θ ϑ
      have h7 := mul_le_mul_of_nonneg_right (add_le_add hζs (mul_le_mul_of_nonneg_left
        (show S.width (S.epochHorizon u) - S.width (S.epochHorizon s) ≤ 2 * Q by linarith)
        (show 0 ≤ (1 + J) * B by positivity))) hL.le
      have h8 : ∑ k ∈ Finset.univ.erase b, (y k : ℝ) * (M.targetKL k θ' ϑ).toReal =
          S.logEpoch u * (∑ k ∈ Finset.univ.erase b, (x k : ℝ) * (M.targetKL k θ' ϑ).toReal +
            2 * r / Δ ^ 2 * ∑ k ∈ Finset.univ.erase b, (M.targetKL k θ' ϑ).toReal) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hyk]; ring
      have h9 : r ≤ 2 * r / Δ ^ 2 * ∑ k ∈ Finset.univ.erase b, (M.targetKL k θ' ϑ).toReal := by
        refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
        field_simp
      rw [h8]
      have h10 := mul_le_mul_of_nonneg_left (add_le_add h2 h9) hL.le
      have h11 : S.logEpoch u * r = (2 * C₂ * Q + (2 * C₀ * Q + (1 + J) * B * (2 * Q))) *
          S.logEpoch u + S.logEpoch u * (K * X * η) := by rw [hr, hC]; ring
      linarith
  · -- the cost
    have hcost : allocationCost y (M.target θ') ≤
        (allocationCost x (M.target θ) + ε / 2) * S.logEpoch u := by
      have h1 : allocationCost y (M.target θ') ≤
          ∑ k, (x k * gap (M.target θ) k + (2 * η * X + 2 * r / Δ ^ 2)) * S.logEpoch u := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hyk, mul_right_comm]
        gcongr
        have hg0 : 0 ≤ gap (M.target θ) k := gap_nonneg
        by_cases hk : k = b
        · rw [show gap (M.target θ') k = 0 by rw [hk, hb, ← hb', gap_bestArm], mul_zero]
          positivity
        · have h2 : gap (M.target θ') k ≤ 1 := by
            simpa using gap_le_of_mem_Icc (a := k) (mean_mem_Icc (M.target_mem θ'))
          have h3 : (x k : ℝ) * gap (M.target θ') k ≤ x k * (gap (M.target θ) k + 2 * η) := by
            gcongr; linarith [(abs_le.1 (hgap k)).2]
          linarith [mul_le_mul_of_nonneg_right (hxX k hk) hη0,
            mul_le_of_le_one_right (show 0 ≤ 2 * r / Δ ^ 2 by positivity) h2]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at h1
      refine h1.trans ?_
      gcongr
      · exact le_rfl
      · refine le_trans ?_ hq6
        have h2 : r ≤ (C + K * X * 2) * Q := by
          linarith [mul_le_mul_of_nonneg_left hηQ (mul_nonneg hK0 hX.le)]
        calc K * (2 * η * X + 2 * r / Δ ^ 2)
            ≤ K * (2 * (2 * Q) * X + 2 * ((C + K * X * 2) * Q) / Δ ^ 2) := by gcongr
          _ = _ := by ring
    have hx0 : 0 ≤ allocationCost x (M.target θ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
    refine (ENNReal.ofReal_le_ofReal hcost).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx0 (half_pos hε).le]
    refine mul_le_mul' ?_ le_rfl
    refine (add_le_add_left hxcost _).trans_eq ?_
    rw [add_assoc, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    rfl

end Purchase

/-- [INC-P018, Lemma `lem:cost`] Let `θ ∈ Θ_1` and `C_2 = 2 (1 + |𝒥|) + 2 |𝒥| κ̄`. There are `u_1`
and, for every `ε > 0`, `u_ε ≥ u_1`, which depend on the model, the schedule, `θ` and `ε` only, such
that the following holds for all sizes `n`, all `u ≥ u_1`, all `v ≤ u` with `L_v ≥ √L_u`, and all
`θ'` that are `v`-close to `θ`.
(a) `θ' ∈ Θ_1`, its optimal arm is `k⋆`, and `|Δ_k(θ') - Δ_k(θ)| ≤ 2 η_v ≤ Δ_min / 2` for every `k`.
(b) `|need_u(θ', ϑ) - need_u(θ, ϑ)| ≤ C_2 L_u / w_u²` for every `ϑ ∈ Θ`.
(c) `S_{v,u}(θ')` is not empty. If `u ≥ u_ε`, the minimum of `∑_{k ≠ k⋆} Δ_k(θ') x_k` over
`S_{v,u}(θ')` is at most `(V̄_θ(n / L_u) + ε) L_u`. -/
@[nolint unusedArguments]
theorem close_estimate {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ (u₁ : ℕ) (uε : ℝ → ℕ), (∀ ε, 0 < ε → u₁ ≤ uε ε) ∧
      ∀ (n : ι → ℕ) (u v : ℕ), u₁ ≤ u → v ∈ Set.Icc 1 u → √(S.logEpoch u) ≤ S.logEpoch v →
      ∀ θ' : Θ, M.IsEpochClose S n v θ θ' →
        (θ' ∈ M.uniqueOptimal ∧ bestArm (M.target θ') = bestArm (M.target θ) ∧
          (∀ k, |gap (M.target θ') k - gap (M.target θ) k| ≤
            2 * (S.width (S.epochHorizon v) ^ 3)⁻¹) ∧
          2 * (S.width (S.epochHorizon v) ^ 3)⁻¹ ≤ BatchedBandits.minGap (M.target θ) / 2) ∧
        (∀ ϑ, |M.missingEvidence S n u θ' ϑ - M.missingEvidence S n u θ ϑ| ≤
          (2 * (1 + Fintype.card ι) + 2 * Fintype.card ι * M.divergenceBound.toReal) *
            S.logEpoch u / S.width (S.epochHorizon u) ^ 2) ∧
        (M.sufficientPurchases S n v u θ').Nonempty ∧
        ∀ ε, 0 < ε → uε ε ≤ u →
          ⨅ x ∈ M.sufficientPurchases S n v u θ',
              ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ')) ≤
            (M.closedValue θ (fun j ↦ ENNReal.ofReal (n j / S.logEpoch u)) + ENNReal.ofReal ε) *
              ENNReal.ofReal (S.logEpoch u) := by
  have hκ : M.divergenceBound ≠ ∞ := (model_continuous hK hM).2.2.2.2.2.2
  have hΔ := minGap_pos hK hθ
  have hW := tendsto_width_epochHorizon hS
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 ((eventually_exists_sufficientPurchase hK hM hS hθ
    one_pos).and ((hW.eventually_ge_atTop 3).and (eventually_mul_inv_sq_width_le hS 8 hΔ)))
  choose! N hN using fun (ε : ℝ) (hε : 0 < ε) ↦
    eventually_atTop.1 (eventually_exists_sufficientPurchase hK hM hS hθ hε)
  refine ⟨u₁, fun ε ↦ max u₁ (N ε), fun ε _ ↦ le_max_left _ _,
    fun n u v hu hv hLv θ' hc ↦ ?_⟩
  obtain ⟨hne, hwu, hq⟩ := hu₁ u hu
  obtain ⟨-, -, hv3, -, -⟩ := epoch_ratio hS hv.2 hLv hwu
  have hη := (inv_cube_le (zero_lt_one.trans_le (S.one_le_width _ (S.start_le_epochHorizon v)))
    (by linarith) hv3).1
  obtain ⟨h1, hb, hgap⟩ := mem_uniqueOptimal_of_abs_mean_sub_le hθ (by linarith) hc.mean
  obtain ⟨y, hy, -⟩ := hne n v hv.2 hLv θ' hc
  refine ⟨⟨h1, hb, hgap, by linarith⟩, abs_missingEvidence_sub_le hκ hS hv.2 hv3 hc hb, ⟨y, hy⟩,
    fun ε hε hu' ↦ ?_⟩
  obtain ⟨y, hy, hcost⟩ := hN ε hε u ((le_max_right _ _).trans hu') n v hv.2 hLv θ' hc
  exact (iInf₂_le y hy).trans hcost

end Incognita.P018
