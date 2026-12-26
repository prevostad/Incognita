/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.Relations
public import LMLExplore.ReinforcementLearning.Offline.Bandit

/-! # Capped-Transfer: schedules exist, and relations with known objects

For every rate `g` allowed by [INC-P016, def:tight], the explicit schedule [INC-P016, eq:tau]
satisfies the conditions of `CappedSchedule` (`exists_cappedSchedule`): with `u_t` the largest power
of `2` that is at most `t`, `ψ(m) = log (m + 1)`, `M_t = ⌈√(log (u_t ∨ 3))⌉`, `σ_t = e^{-ψ(M_t)/8}`
and `τ_t = g(t)^{-1/4}`.

Relations with existing objects:

* `lowerConfidence_eq_lcbIndex`: the lower confidence bound of the dropping rule is LMLExplore's
  `lcbIndex` at the level `4 log (t ∨ 3)`.
* `lowerConfidence_leader_eq_lcbIndex_lcbArm`: the leader and LMLExplore's `lcbArm` have the same
  lower confidence bound; they differ only in the rule for ties.
* `seededCapped_policy_eq_seededTransfer`: at a history where no arm is dropped, the rule is that of
  the learner `seededTransfer` of [INC-P013] with the bounds `L_k + σ_t` and the rate `δ⁺_t`.
-/

@[expose] public section

open Filter

open scoped Topology

namespace Incognita.TransferBandits

/-- The grid sizes `M_t = ⌈√(log (u_t ∨ 3))⌉` of [INC-P016, eq:tau], with `u_t = 2 ^ ⌊log₂ t⌋`. -/
noncomputable def cappedGrid (t : ℕ) : ℕ := ⌈√(Real.log (max ((2 : ℝ) ^ Nat.log 2 t) 3))⌉₊

lemma one_lt_log_max_three (x : ℝ) : 1 < Real.log (max x 3) :=
  (Real.lt_log_iff_exp_lt (by positivity)).2
    (Real.exp_one_lt_three.trans_le (le_max_right _ _))

lemma one_le_cappedGrid (t : ℕ) : 1 ≤ cappedGrid t :=
  Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (zero_lt_one.trans (one_lt_log_max_three _)))

lemma monotone_cappedGrid : Monotone cappedGrid := fun s t hst ↦ by
  have h := Nat.log_mono_right (b := 2) hst
  unfold cappedGrid
  gcongr
  norm_num

lemma tendsto_cappedGrid : Tendsto cappedGrid atTop atTop := by
  have h2 : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ Nat.log 2 t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop.2 fun b ↦ by
        filter_upwards [eventually_ge_atTop (2 ^ b)] with t ht
        exact Nat.le_log_of_pow_le one_lt_two ht)
  exact tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun t ↦ le_max_left _ _) h2)))

lemma cappedGrid_le {t : ℕ} (ht : 3 ≤ t) : (cappedGrid t : ℝ) ≤ 2 * √(Real.log t) := by
  have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 1 < Real.log t := by simpa [max_eq_left h3] using one_lt_log_max_three (t : ℝ)
  have h2 : (2 : ℝ) ^ Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hs : 1 ≤ √(Real.log t) := Real.one_le_sqrt.2 h1.le
  calc (cappedGrid t : ℝ) ≤ √(Real.log (max ((2 : ℝ) ^ Nat.log 2 t) 3)) + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    _ ≤ √(Real.log t) + 1 := by gcongr; exact max_le h2 h3
    _ ≤ 2 * √(Real.log t) := by linarith

/-- `M_t log (M_t + 1) = o(log t)`. -/
lemma tendsto_cappedGrid_mul_log_div :
    Tendsto (fun t : ℕ ↦ (cappedGrid t : ℝ) * Real.log ((cappedGrid t : ℝ) + 1) / Real.log t)
      atTop (𝓝 0) := by
  have hy : Tendsto (fun t : ℕ ↦ √(Real.log t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun y : ℝ ↦ 2 * (Real.log (3 * y) / y)) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop (zero_lt_three' ℝ))).const_mul 6
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply, id]
    field_simp
    ring
  refine squeeze_zero' ?_ ?_ (hlim.comp hy)
  · filter_upwards with t
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp)))
      (Real.log_natCast_nonneg t)
  · filter_upwards [eventually_ge_atTop 3] with t ht
    have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have h1 : 1 < Real.log t := by simpa [max_eq_left h3] using one_lt_log_max_three (t : ℝ)
    have hs : 1 ≤ √(Real.log t) := Real.one_le_sqrt.2 h1.le
    have hM := cappedGrid_le ht
    have hsq : √(Real.log t) * √(Real.log t) = Real.log t := Real.mul_self_sqrt (by linarith)
    have hlog : Real.log ((cappedGrid t : ℝ) + 1) ≤ Real.log (3 * √(Real.log t)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log ((cappedGrid t : ℝ) + 1) := Real.log_nonneg (by simp)
    simp only [Function.comp_apply]
    calc (cappedGrid t : ℝ) * Real.log ((cappedGrid t : ℝ) + 1) / Real.log t
        ≤ 2 * √(Real.log t) * Real.log (3 * √(Real.log t)) / Real.log t := by gcongr
      _ = 2 * (Real.log (3 * √(Real.log t)) / √(Real.log t)) := by
        nth_rewrite 3 [← hsq]
        field_simp

/-- **Witness** of `CappedSchedule` [INC-P016, eq:tau]: every nondecreasing `g : ℕ → [1, ∞)` with
`g(t) → ∞` and `g(t) ≤ log (t ∨ 3)` is the rate of a schedule. -/
lemma exists_cappedSchedule {g : ℕ → ℝ} (hg : Monotone g) (h1 : ∀ t, 1 ≤ g t)
    (hlim : Tendsto g atTop atTop) (hle : ∀ t : ℕ, g t ≤ Real.log (max (t : ℝ) 3)) :
    ∃ S : CappedSchedule, S.rate = g := by
  have hmono : ∀ s t : ℕ, s ≤ t →
      Real.log ((cappedGrid s : ℝ) + 1) ≤ Real.log ((cappedGrid t : ℝ) + 1) := fun s t hst ↦
    Real.log_le_log (by positivity) (by gcongr; exact monotone_cappedGrid hst)
  have hψ : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpos : ∀ t, 0 < g t := fun t ↦ zero_lt_one.trans_le (h1 t)
  refine ⟨{
    bonus := fun m ↦ Real.log ((m : ℝ) + 1)
    grid := cappedGrid
    rate := g
    width := fun t ↦ Real.exp (-(Real.log ((cappedGrid t : ℝ) + 1) / 8))
    margin := fun t ↦ g t ^ (-(1 / 4) : ℝ)
    isBonus := ⟨fun a _ b _ hab ↦ Real.log_le_log (by positivity) (by gcongr),
      fun m _ ↦ Real.log_nonneg (by simp), hψ⟩
    isFastGridSchedule := ⟨monotone_cappedGrid.monotoneOn _, fun t _ ↦ one_le_cappedGrid t,
      tendsto_cappedGrid, tendsto_cappedGrid_mul_log_div⟩
    width_pos := fun _ _ ↦ Real.exp_pos _
    width_le_one := fun t _ ↦ Real.exp_le_one_iff.2 (neg_nonpos.2
      (div_nonneg (Real.log_nonneg (by simp)) (by norm_num)))
    width_antitoneOn := fun s _ t _ hst ↦ Real.exp_le_exp.2 (neg_le_neg
      (div_le_div_of_nonneg_right (hmono s t hst) (by norm_num)))
    tendsto_width := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hψ.comp tendsto_cappedGrid).atTop_div_const (by norm_num))
    bddAbove_width := ⟨0, by
      rintro _ ⟨t, -, rfl⟩
      simp [Real.log_inv, Real.log_exp]⟩
    const_block := fun j t h h' ↦ by
      have : cappedGrid t = cappedGrid (2 ^ j) := by
        rw [cappedGrid, cappedGrid, Nat.log_eq_of_pow_le_of_lt_pow h h', Nat.log_pow one_lt_two]
      exact ⟨this, by rw [this]⟩
    monotone_rate := hg
    one_le_rate := h1
    tendsto_rate := hlim
    rate_le := hle
    margin_pos := fun t _ ↦ Real.rpow_pos_of_pos (hpos t) _
    tendsto_margin := (tendsto_rpow_neg_atTop (by norm_num)).comp hlim
    tendsto_sqrt_rate_mul_margin := by
      refine ((tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).comp hlim).congr fun t ↦ ?_
      rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_add (hpos t)]
      norm_num }, rfl⟩

/-- The rate `g(t) = log (t ∨ 3)`, the largest one, has a schedule: `CappedSchedule` is not
empty. -/
lemma exists_cappedSchedule_log :
    ∃ S : CappedSchedule, S.rate = fun t : ℕ ↦ Real.log (max (t : ℝ) 3) :=
  exists_cappedSchedule
    (fun s t hst ↦ Real.log_le_log (by positivity) (max_le_max_right 3 (by exact_mod_cast hst)))
    (fun _ ↦ (one_lt_log_max_three _).le)
    (Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun t ↦ le_max_left _ _)
      tendsto_natCast_atTop_atTop)) fun _ ↦ le_rfl

/-! ### Relations with LMLExplore and with the learner of P013 -/

section Relations

open LMLExplore.ReinforcementLearning

variable {α Ω : Type*}

/-- **Known case**: on the history of the first `t` rounds of a sequence of arms `A` and rewards
`Y`, `lowerConfidence` is LMLExplore's `lcbIndex` at the level `4 log (t ∨ 3)`, for an arm already
pulled. (An arm never pulled has `lcbIndex = -1`.) -/
lemma lowerConfidence_eq_lcbIndex [DecidableEq α] {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {t : ℕ} {k : α}
    {ω : Ω} (hk : Learning.pullCount A k t ω ≠ 0) :
    lowerConfidence (fun i : Fin t ↦ (A i ω, Y i ω)) k =
      lcbIndex A Y (4 * Real.log (max (t : ℝ) 3)) t k ω := by
  have hh : pairsHist (fun i : Fin t ↦ (A i ω, Y i ω)) =
      Learning.history (fun _ _ ↦ ()) A Y t ω := rfl
  have hw : 4 * Real.log (max (t : ℝ) 3) / (2 * Learning.pullCount A k t ω) =
      2 * Real.log (max (t : ℝ) 3) / Learning.pullCount A k t ω := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [lcbIndex_of_pullCount_ne_zero hk, hw, lowerConfidence, Relations.onlineCount_eq_pullCount',
    hh, ← Learning.pullCount_eq_pullCount', Learning.empMean_eq_empMean' (O := fun _ _ ↦ ())]
  congr!

/-- **Known case**: once every arm has been pulled, the leader has the same lower confidence bound
as LMLExplore's `lcbArm` at the level `4 log (t ∨ 3)`. Both maximise it; the leader is the smallest
maximiser, `lcbArm` an unspecified one. -/
lemma lowerConfidence_leader_eq_lcbIndex_lcbArm [DecidableEq α] [Fintype α] [Nonempty α]
    {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω}
    (h : ∀ k, Learning.pullCount A k t ω ≠ 0) :
    lowerConfidence (fun i : Fin t ↦ (A i ω, Y i ω))
        (leader fun i : Fin t ↦ (A i ω, Y i ω)) =
      lcbIndex A Y (4 * Real.log (max (t : ℝ) 3)) t
        (lcbArm A Y (4 * Real.log (max (t : ℝ) 3)) t ω) ω := by
  refine le_antisymm ?_ ?_
  · rw [lowerConfidence_eq_lcbIndex (h _)]
    exact lcbIndex_le_lcbIndex_lcbArm
  · rw [← lowerConfidence_eq_lcbIndex (h _)]
    exact BatchedBandits.firstArgmax_spec _ _ _

/-- **Known case**: at source data and a history where no arm is dropped, Capped-Transfer draws its
arm as the learner `seededTransfer` of [INC-P013] with the drift bounds `L_k + σ_n` and the rate
`δ⁺`. -/
lemma seededCapped_policy_eq_seededTransfer [MeasurableSpace α] [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    (S : CappedSchedule) (w : RoundingSeed α) {n : ℕ} {x : Source α × (Fin n → α × ℝ)}
    (hx : ∀ k, ¬ IsDropped 𝓕 L S.rate S.margin x k) :
    (seededCapped h𝓕 L S w).policy n x =
      (seededTransfer 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) w).policy n
        x := by
  have hD : {k | IsDropped 𝓕 L S.rate S.margin x k} = ∅ := Set.eq_empty_iff_forall_notMem.2 hx
  rw [seededCapped_policy, hD, keptPolicyMeasure_empty, seededTransfer_policy]

end Relations

end Incognita.TransferBandits
