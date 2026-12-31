/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.CloseEstimate
public import Incognita.P018.ShortExplorations
import Incognita.P018.ExactUpper
import Incognita.TransferBandits.PlanTestCommitMeasurable

/-! # P018, proof of `lem:purchases`, Steps 1, 2 and 4: the estimates and their paths

In a safe epoch `u`, the estimates of the epochs `v ≤ u` with `L_v ≥ √L_u` exist and are close to
the true parameter `θ`. So the point of the epoch `u` on their paths costs at most `Γ_{K-1}` times
the closed value, it is not truncated, and it buys nearly the evidence that is missing under `θ`.
The weight of the other estimates in the target is at most `exp (1 - √w_u / 2)`, which is negligible
with respect to `1 / w_u²`.

## Main statements

* `eventually_one_sub_sum_epochWeight_le`: the weight of the old estimates.
* `exists_runEstimate_close`: in a good epoch the estimate exists, and it is close to `θ`.
* `exists_recent_paths`: the paths of the recent estimates. -/

@[expose] public section

open MeasureTheory Bandits Filter Topology Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le)

open scoped ENNReal NNReal

namespace Incognita.P018

section Weights

variable {α : Type*} [Fintype α] {S : Schedule α}

/-- The weights of the epochs `v, …, u` sum to `1 - ∏ (1 - α_s)`, the product being over the same
epochs; `Schedule.sum_epochWeight` is the case `v = 1`. -/
lemma sum_Icc_epochWeight {v u : ℕ} (h : v ≤ u) : ∑ s ∈ Finset.Icc v u, S.epochWeight u s =
    1 - ∏ s ∈ Finset.Icc v u, (1 - S.epochStep s) := by
  induction u, h using Nat.le_induction with
  | base => simp [Schedule.epochWeight]
  | succ u h ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Finset.sum_congr rfl fun s hs ↦ epochWeight_succ (S := S) (Finset.mem_Icc.1 hs).2,
      ← Finset.mul_sum, ih, Schedule.epochWeight, Finset.Ioc_self, Finset.prod_empty]
    ring

variable {Θ ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] {M : StructuredModel Θ α ι}

/-- [INC-P018, proof of Lemma `lem:purchases`, Step 2] As `log (L_{s+1} / L_s) ≤ 1 / w_s`, the sum
of the `α_s ≥ w_u^{-1/2} / w_s` is at least a telescoping sum. -/
lemma prod_one_sub_epochStep_le (hS : M.IsSlowSchedule S) {v u : ℕ} (h : v ≤ u) :
    ∏ s ∈ Finset.Icc v u, (1 - S.epochStep s) ≤ Real.exp
      (-((√(S.width (S.epochHorizon u)))⁻¹ *
        (Real.log (S.logEpoch (u + 1)) - Real.log (S.logEpoch v)))) := by
  have hstep {s : ℕ} (hs : s ≤ u) : (√(S.width (S.epochHorizon u)))⁻¹ *
      (Real.log (S.logEpoch (s + 1)) - Real.log (S.logEpoch s)) ≤ S.epochStep s := by
    have hw := S.one_le_width _ (S.start_le_epochHorizon s)
    have hw0 := zero_lt_one.trans_le hw
    have hwu : S.width (S.epochHorizon s) ≤ S.width (S.epochHorizon u) :=
      hS.width_mono _ _ (S.start_le_epochHorizon s) (Real.exp_le_exp.2 (S.logEpoch_mono hs))
    have hL := zero_lt_one.trans_le (S.one_le_logEpoch s)
    have h1 : Real.log (S.logEpoch (s + 1)) - Real.log (S.logEpoch s) ≤
        (S.width (S.epochHorizon s))⁻¹ := by
      change Real.log (S.logEpoch s * (1 + 1 / S.width (S.epochHorizon s))) - _ ≤ _
      rw [Real.log_mul hL.ne' (by positivity), add_sub_cancel_left, one_div]
      linarith [Real.log_le_sub_one_of_pos
        (show 0 < 1 + (S.width (S.epochHorizon s))⁻¹ by positivity)]
    have h2 : S.epochStep s =
        (√(S.width (S.epochHorizon s)))⁻¹ * (S.width (S.epochHorizon s))⁻¹ := by
      rw [Schedule.epochStep, show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num,
        Real.rpow_add hw0, Real.rpow_neg hw0.le, Real.rpow_neg_one, Real.sqrt_eq_rpow]
    rw [h2]
    calc _ ≤ (√(S.width (S.epochHorizon u)))⁻¹ * (S.width (S.epochHorizon s))⁻¹ := by gcongr
      _ ≤ _ := by gcongr
  calc _ ≤ ∏ s ∈ Finset.Icc v u, Real.exp (-S.epochStep s) :=
        Finset.prod_le_prod₀ (fun s _ ↦ sub_nonneg.2 (epochStep_mem s).2)
          fun s _ ↦ Real.one_sub_le_exp_neg _
    _ ≤ _ := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h1 := Finset.sum_Ico_sub (fun s ↦ Real.log (S.logEpoch s)) (h.trans (Nat.le_succ u))
        rw [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc] at h1
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_le_sum fun s hs ↦ hstep (Finset.mem_Icc.1 hs).2

/-- [INC-P018, proof of Lemma `lem:purchases`, Step 2] **The estimates of the epochs `v` with
`L_v < √L_u` have a weight negligible with respect to `1 / w_u²`** in the target of the epoch
`u`. -/
lemma eventually_one_sub_sum_epochWeight_le (hS : M.IsSlowSchedule S) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u in atTop, (1 - ∑ v ∈ Finset.Icc 1 u with √(S.logEpoch u) ≤ S.logEpoch v,
      S.epochWeight u v) * S.width (S.epochHorizon u) ^ 2 ≤ c := by
  have hsqrt : Tendsto (fun u ↦ √(S.width (S.epochHorizon u)) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_width_epochHorizon hS)).atTop_div_const two_pos
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hsqrt).const_mul
    (16 * Real.exp 1)
  rw [mul_zero] at hlim
  have hL0 : ∀ᶠ u in atTop, S.logEpoch 0 < √(S.logEpoch u) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_logEpoch hS)).eventually_gt_atTop _
  filter_upwards [hlim.eventually_le_const hc, hL0, eventually_ge_atTop 1] with u hu hL0 hu1
  have hw := S.one_le_width _ (S.start_le_epochHorizon u)
  have hL := S.one_le_logEpoch u
  have hLu : √(S.logEpoch u) ≤ S.logEpoch u := Real.sqrt_le_self_iff.2 (.inr hL)
  -- the first recent epoch
  obtain ⟨v, ⟨hv1, hv⟩, hmin⟩ : ∃ v, (1 ≤ v ∧ √(S.logEpoch u) ≤ S.logEpoch v) ∧
      ∀ s < v, ¬(1 ≤ s ∧ √(S.logEpoch u) ≤ S.logEpoch s) := by
    classical
    have hex : ∃ v, 1 ≤ v ∧ √(S.logEpoch u) ≤ S.logEpoch v := ⟨u, hu1, hLu⟩
    exact ⟨_, Nat.find_spec hex, fun s hs ↦ Nat.find_min hex hs⟩
  have hvu : v ≤ u := not_lt.1 fun h ↦ hmin u h ⟨hu1, hLu⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := S.epochWeight u) (s := Finset.Icc v u)
    (t := {s ∈ Finset.Icc 1 u | √(S.logEpoch u) ≤ S.logEpoch s}) (fun s hs ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
      exact Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨hv1.trans h1, h2⟩, hv.trans (S.logEpoch_mono h1)⟩)
    fun s _ _ ↦ epochWeight_nonneg u s
  rw [sum_Icc_epochWeight hvu] at hsub
  -- `L_v ≤ 2 √L_u`
  have hLv : S.logEpoch v ≤ 2 * √(S.logEpoch u) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hv1
    have h1 : S.logEpoch s ≤ √(S.logEpoch u) := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact hL0.le
      · exact (not_le.1 fun h ↦ hmin s s.lt_succ_self ⟨hs, h⟩).le
    have h2 := S.one_le_width _ (S.start_le_epochHorizon s)
    have h3 : 1 / S.width (S.epochHorizon s) ≤ 1 := (div_le_one (by linarith)).2 h2
    change S.logEpoch s * (1 + 1 / S.width (S.epochHorizon s)) ≤ _
    nlinarith [S.one_le_logEpoch s]
  set x := √(S.width (S.epochHorizon u)) with hx
  have hx1 : 1 ≤ x := Real.one_le_sqrt.2 hw
  have hxx : x * x = S.width (S.epochHorizon u) := Real.mul_self_sqrt (by linarith)
  have hexp : x / 2 - 1 ≤ x⁻¹ * (Real.log (S.logEpoch (u + 1)) - Real.log (S.logEpoch v)) := by
    have h1 : Real.log (S.logEpoch v) ≤ 1 + Real.log (S.logEpoch u) / 2 := by
      refine (Real.log_le_log (by linarith [S.one_le_logEpoch v]) hLv).trans ?_
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_sqrt (by linarith)]
      linarith [Real.log_two_lt_d9]
    have h2 : Real.log (S.logEpoch u) ≤ Real.log (S.logEpoch (u + 1)) :=
      Real.log_le_log (by linarith) (S.logEpoch_mono (Nat.le_succ u))
    have h3 := hS.width_le_log_log _ (S.start_le_epochHorizon u)
    rw [S.log_epochHorizon, ← hxx] at h3
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ Real.exp (-(x / 2 - 1)) * S.width (S.epochHorizon u) ^ 2 := by
        gcongr
        exact (sub_le_comm.1 hsub).trans
          ((prod_one_sub_epochStep_le hS hvu).trans (Real.exp_le_exp.2 (neg_le_neg hexp)))
    _ = 16 * Real.exp 1 * ((x / 2) ^ 4 * Real.exp (-(x / 2))) := by
        rw [show -(x / 2 - 1) = 1 + -(x / 2) by ring, Real.exp_add, ← hxx]
        ring
    _ ≤ c := hu

end Weights

/-- Two laws within `r` of the same frequencies of the cells are within `2 r` of each other. -/
lemma sum_abs_cellLaw_sub_le {P P' : Measure ℝ} {h n : ℕ} {y : ℕ → ℝ} {r : ℝ}
    (hP : cellDist P h y n ≤ r) (hP' : cellDist P' h y n ≤ r) :
    ∑ i, |(cellLaw P h).real {i} - (cellLaw P' h).real {i}| ≤ 2 * r := by
  refine le_trans ?_ ((add_le_add hP hP').trans_eq (two_mul r).symm)
  unfold cellDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_sub_comm (cellFreq h y n i)]
  exact abs_sub_le _ _ _

/-- Finite divergences that differ by at most `η` in `[0, ∞]` differ by at most `η` in `ℝ`. -/
lemma abs_toReal_sub_le {a b : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hab : a ≤ b + ENNReal.ofReal η) (hba : b ≤ a + ENNReal.ofReal η) :
    |a.toReal - b.toReal| ≤ η := by
  have h1 := ENNReal.toReal_le_add hab hb ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_le_add hba ha ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hη] at h1 h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

section Close

variable {Θ α ι : Type*} [TopologicalSpace Θ] [Fintype α] [Nonempty α] [MeasurableSpace α]
  [Fintype ι] [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α} {θ : Θ}
  (e : Fin (Fintype.card α) ≃ α) (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι) (X : α → ℕ → ℝ)

/-- [INC-P018, proof of Lemma `lem:purchases`, Step 1] **In a good epoch the estimate exists, and it
is close to `θ`**: `θ` is admissible, and the laws on the cells of two admissible parameters are
within `2 ρ_v`. -/
lemma exists_runEstimate_close (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S)
    (hθ : θ ∈ M.uniqueOptimal) {v : ℕ} (hv : 1 ≤ v) (hgood : M.IsGoodEpoch S θ ω.2 X v) :
    ∃ θ', M.runEstimate S e (sourceData N ω) X v = some θ' ∧ θ' ∈ M.uniqueOptimal ∧
      M.IsEpochClose S (N ω) v θ θ' := by
  obtain ⟨τ, -, h2, h3, h4⟩ := exists_estimateTime (M := M) e (sourceData N ω) X hS hv
  have hD := aptEstimates_aptHist e (sourceData N ω) X h2 (h4 _ h2)
  have hT := S.start_le_epochHorizon v
  have hn0 := S.initialPulls_le _ hT
  -- the samples of the sources are those of the stacks
  have hsrc (θ' : Θ) (j : ι) : cellDist (M.source θ' j) (S.level (S.epochHorizon v))
      ((sourceData N ω).2 j) (min (N ω j) (S.maxPulls (S.epochHorizon v))) =
      cellDist (M.source θ' j) (S.level (S.epochHorizon v)) (ω.2 j)
        (min (N ω j) (S.maxPulls (S.epochHorizon v))) :=
    cellDist_congr _ fun i hi ↦ by simp [sourceData, hi.trans_le (min_le_left _ _)]
  have hθD : θ ∈ M.aptEstimates S (sourceData N ω) X
      (fun k ↦ onlineCount k (M.aptHist S e (sourceData N ω) X τ)) v :=
    ⟨hθ, fun k ↦ hgood.2 _ ⟨le_min (h3 k) hn0, min_le_right _ _⟩ k, fun j hj ↦ by
      rw [sourceCount_sourceData] at hj ⊢
      rw [hsrc]
      exact hgood.1 _ ⟨le_min hj hn0, min_le_right _ _⟩ j⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', M.runEstimate S e (sourceData N ω) X v = some θ' := by
    refine ⟨_, dite_eq_left ?_⟩
    rw [hD]
    exact ⟨θ, hθD⟩
  have hθ'D := mem_aptEstimates_of_eq_some _ hθ'
  rw [hD] at hθ'D
  have hq := hS.isCellPrecision _ hT
  have hη : 0 ≤ (S.width (S.epochHorizon v) ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (zero_le_one.trans (S.one_le_width _ hT)) 3)
  have ht (k : α) := hq.target_close k _ _ (sum_abs_cellLaw_sub_le (hθ'D.2.1 k) (hθD.2.1 k))
  have ht' (k : α) := hq.target_close k _ _ (sum_abs_cellLaw_sub_le (hθD.2.1 k) (hθ'D.2.1 k))
  exact ⟨θ', hθ', hθ'D.1, fun k ϑ ↦ abs_toReal_sub_le hη (hM.targetKL_ne_top _ _ _)
    (hM.targetKL_ne_top _ _ _) ((ht k).2 ϑ) ((ht' k).2 ϑ), fun k ↦ (ht k).1,
    fun j hj ϑ ↦ abs_toReal_sub_le hη (hM.sourceKL_ne_top _ _ _) (hM.sourceKL_ne_top _ _ _)
      (hq.source_close j _ _ (sum_abs_cellLaw_sub_le (hθ'D.2.2 j hj) (hθD.2.2 j hj)) ϑ)
      (hq.source_close j _ _ (sum_abs_cellLaw_sub_le (hθD.2.2 j hj) (hθ'D.2.2 j hj)) ϑ)⟩

omit [TopologicalSpace Θ] in
/-- [INC-P018, proof of Lemma `lem:purchases`, Step 1] If the least cost over `S_{v,u}(θ')` is at
most `A`, the point of the path costs at most `Γ_{K-1} A ≤ e A`. So its coordinates are at most
`e A / δ`, where `δ` bounds the gaps below, and if `√w_u L_u` is larger the truncation has no
effect. -/
lemma epochPath_of_iInf_le (hK : 2 ≤ Fintype.card α) {θ' : Θ} (hθ' : θ' ∈ M.uniqueOptimal)
    {n : ι → ℕ} {v u : ℕ} (hvu : v ≤ u) (hne : (M.sufficientPurchases S n v u θ').Nonempty)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hinf : ⨅ x ∈ M.sufficientPurchases S n v u θ', ENNReal.ofReal
      (allocationCost x (M.target θ')) ≤ ENNReal.ofReal A)
    (hgap : ∀ k ≠ bestArm (M.target θ'), δ ≤ gap (M.target θ') k)
    (hcap : Real.exp 1 * A / δ ≤ √(S.width (S.epochHorizon u)) * S.logEpoch u) :
    M.epochPath S n v θ' u ∈ M.sufficientPurchases S n v u θ' ∧
      (∀ k, (M.epochPath S n v θ' u k : ℝ) ≤ Real.exp 1 * A / δ) ∧
      ENNReal.ofReal (allocationCost (M.epochPath S n v θ' u) (M.target θ')) ≤
        priceOfGoods (Fintype.card α - 1) * ⨅ x ∈ M.sufficientPurchases S n v u θ',
          ENNReal.ofReal (allocationCost x (M.target θ')) := by
  have hz := Classical.epsilon_spec (exists_isEpochPath (S := S) hK hθ' n v)
  set z := Classical.epsilon (M.IsEpochPath S n v θ') with hzdef
  have hcost := hz.cost_le u hvu hne
  have h1 : allocationCost (z u) (M.target θ') ≤ Real.exp 1 * A := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hcost.trans ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos 1).le]
    exact mul_le_mul' (priceOfGoods_le_exp _) hinf
  have h2 (k : α) : (z u k : ℝ) ≤ Real.exp 1 * A / δ := by
    by_cases hk : k = bestArm (M.target θ')
    · rw [hk, hz.apply_bestArm u hvu hne]
      exact div_nonneg (by positivity) hδ.le
    · rw [le_div_iff₀ hδ]
      calc (z u k : ℝ) * δ ≤ z u k * gap (M.target θ') k := by gcongr; exact hgap k hk
        _ ≤ allocationCost (z u) (M.target θ') :=
          Finset.single_le_sum (f := fun k ↦ (z u k : ℝ) * gap (M.target θ') k)
            (fun k _ ↦ mul_nonneg (z u k).coe_nonneg gap_nonneg) (Finset.mem_univ k)
        _ ≤ _ := h1
  have h3 : M.epochPath S n v θ' u = z u := by
    funext k
    unfold StructuredModel.epochPath
    dsimp only
    rw [ite_eq_left hne, ← hzdef]
    exact min_eq_left (NNReal.le_toNNReal_of_coe_le ((h2 k).trans hcap))
  rw [h3]
  exact ⟨hz.mem u hvu hne, h2, hcost⟩

end Close

open Classical in
/-- [INC-P018, proof of Lemma `lem:purchases`, Steps 1 and 4] **The paths of the recent estimates**
`v ≤ u`, `L_v ≥ √L_u`, in a safe epoch `u`: the estimate exists and has the best arm `k⋆`; the point
`z_{v,u}` has coordinates of at most `C L_u`; it buys the evidence that is missing under `θ`, up to
`(C_2 + 1) L_u / w_u²`; and it costs at most `(Γ_{K-1} V̄_θ(n / L_u) + ε) L_u` under `θ`. -/
lemma exists_recent_paths {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ (C : ℝ) (u₂ : ℕ) (uε : ℝ → ℕ), 1 ≤ C ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι)
        (X : α → ℕ → ℝ) (u : ℕ), u₂ ≤ u → M.IsSafeEpoch S θ ω.2 X u →
      ∀ v ∈ Set.Icc 1 u, √(S.logEpoch u) ≤ S.logEpoch v →
      ∀ z, z = M.estimatePath S (N ω) v (M.runEstimate S e (sourceData N ω) X v) u →
        (∃ θ', M.runEstimate S e (sourceData N ω) X v = some θ' ∧
          bestArm (M.target θ') = bestArm (M.target θ)) ∧
        (∀ k, (z k : ℝ) ≤ C * S.logEpoch u) ∧
        (∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)), M.missingEvidence S (N ω) u θ ϑ -
            (2 * (1 + Fintype.card ι) + 2 * Fintype.card ι * M.divergenceBound.toReal + 1) *
              (S.width (S.epochHorizon u) ^ 2)⁻¹ * S.logEpoch u ≤
          ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), z k * (M.targetKL k θ ϑ).toReal) ∧
        ∀ ε, 0 < ε → uε ε ≤ u → ∑ k, gap (M.target θ) k * z k ≤
          ((priceOfGoods (Fintype.card α - 1)).toReal * (M.closedValue θ
            fun j ↦ ENNReal.ofReal (N ω j / S.logEpoch u)).toReal + ε) * S.logEpoch u := by
  obtain ⟨u₁, uε, -, hclose⟩ := close_estimate hK hM hS hθ
  have hΔ := minGap_pos hK hθ
  set Δ := minGap (M.target θ)
  set K : ℝ := (Fintype.card α : ℝ)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hH : 0 ≤ M.valueBound θ := Finset.sum_nonneg fun k _ ↦ div_nonneg gap_nonneg (by positivity)
  set A : ℝ := M.valueBound θ + 1
  set C : ℝ := max 1 (Real.exp 1 * A / (Δ / 2))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hW := tendsto_width_epochHorizon hS
  obtain ⟨u₂, hu₂⟩ := eventually_atTop.1 ((hW.eventually_ge_atTop 3).and
    ((hW.eventually_ge_atTop (2 * (K * C))).and
      ((Real.tendsto_sqrt_atTop.comp hW).eventually_ge_atTop C)))
  choose! Nε hNε using fun (ε : ℝ) (hε : 0 < ε) ↦
    eventually_atTop.1 (eventually_mul_inv_sq_width_le hS (K * (2 * 2 * C)) (half_pos hε))
  have hΓe := priceOfGoods_le_exp (Fintype.card α - 1)
  have hΓ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΓe
  set G := (priceOfGoods (Fintype.card α - 1)).toReal
  have hG : G ≤ Real.exp 1 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos 1).le hΓe
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  refine ⟨C, max (max u₁ (uε 1)) u₂, fun ε ↦ max (uε (ε / (2 * Real.exp 1))) (Nε ε), hC1,
    fun e N ω X u hu hsafe v hv hLv z hz ↦ ?_⟩
  obtain ⟨hw3, hwK, hwC⟩ := hu₂ u ((le_max_right _ _).trans hu)
  have hu' := (le_max_left _ _).trans hu
  have hL : 0 < S.logEpoch u := zero_lt_one.trans_le (S.one_le_logEpoch u)
  obtain ⟨θ', hest, hθ', hc⟩ := exists_runEstimate_close e N ω X hM hS hθ hv.1 (hsafe v hv hLv)
  obtain ⟨⟨-, hb, hgap, hηΔ⟩, hmiss, hne, hinf⟩ :=
    hclose (N ω) u v ((le_max_left _ _).trans hu') hv hLv θ' hc
  obtain ⟨-, -, hv3, -, -⟩ := epoch_ratio hS hv.2 hLv hw3
  have hwv : 0 < S.width (S.epochHorizon v) :=
    zero_lt_one.trans_le (S.one_le_width _ (S.start_le_epochHorizon v))
  obtain ⟨hηQ, hwη⟩ := inv_cube_le hwv (by linarith) hv3
  set η := (S.width (S.epochHorizon v) ^ 3)⁻¹
  have hη0 : 0 ≤ η := by positivity
  -- the closed value is finite
  set c : ι → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (N ω j / S.logEpoch u)
  have hVH := closedValue_le_valueBound hK hM hθ c
  have hV := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVH
  have hreal (ε : ℝ) (hε : 0 < ε) : (M.closedValue θ c + ENNReal.ofReal ε) *
      ENNReal.ofReal (S.logEpoch u) =
      ENNReal.ofReal (((M.closedValue θ c).toReal + ε) * S.logEpoch u) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
      ENNReal.ofReal_toReal hV]
  have hVA : (M.closedValue θ c).toReal + 1 ≤ A := by
    linarith [ENNReal.toReal_le_of_le_ofReal hH hVH]
  have hAC : Real.exp 1 * (A * S.logEpoch u) / (Δ / 2) ≤ C * S.logEpoch u := by
    rw [← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le
  obtain ⟨hmem, hzC, hzcost⟩ := epochPath_of_iInf_le hK hθ' hv.2 hne (A := A * S.logEpoch u)
    (δ := Δ / 2) (by positivity) (half_pos hΔ)
    ((hinf 1 one_pos ((le_max_right _ _).trans hu')).trans (by
      rw [hreal 1 one_pos]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hVA hL.le)))
    (fun k hk ↦ by
      rw [hb] at hk
      linarith [minGap_le (hθ k hk), (abs_le.1 (hgap k)).1])
    (hAC.trans (mul_le_mul_of_nonneg_right hwC hL.le))
  obtain rfl : z = M.epochPath S (N ω) v θ' u := by rw [hz, hest]; rfl
  set z := M.epochPath S (N ω) v θ' u
  replace hzC (k : α) := (hzC k).trans hAC
  refine ⟨⟨θ', hest, hb⟩, hzC, fun ϑ hϑ ↦ ?_, fun ε hε hu'' ↦ ?_⟩
  · have h1 := hmem u ⟨hv.2, le_rfl⟩ ϑ (by rwa [hb])
    rw [hb] at h1
    have h2 := sum_erase_le_add (s := bestArm (M.target θ)) (c := C * S.logEpoch u * η)
      (by positivity) fun k _ ↦ show (z k : ℝ) * (M.targetKL k θ' ϑ).toReal ≤
        z k * (M.targetKL k θ ϑ).toReal + C * S.logEpoch u * η by
      have h3 : (z k : ℝ) * (M.targetKL k θ' ϑ).toReal ≤
          z k * ((M.targetKL k θ ϑ).toReal + η) := by
        gcongr; linarith [(abs_le.1 (hc.targetKL k ϑ)).2]
      linarith [mul_le_mul_of_nonneg_right (hzC k) hη0]
    have h3 := (abs_le.1 (hmiss ϑ)).1
    -- `K C η_v ≤ 1 / w_u²`
    have h4 : K * (C * S.logEpoch u * η) ≤
        (S.width (S.epochHorizon u) ^ 2)⁻¹ * S.logEpoch u := by
      have h5 : 2 * (K * C) * η ≤ 2 * (S.width (S.epochHorizon u) ^ 2)⁻¹ :=
        (mul_le_mul_of_nonneg_right hwK hη0).trans hwη
      linarith [mul_le_mul_of_nonneg_right h5 hL.le]
    rw [div_eq_mul_inv] at h3
    linarith
  · have hε' : 0 < ε / (2 * Real.exp 1) := by positivity
    have h1 := hzcost.trans (mul_le_mul_right (hinf _ hε' ((le_max_left _ _).trans hu'')) _)
    rw [hreal _ hε', ← ENNReal.ofReal_toReal hΓ, ← ENNReal.ofReal_mul hG0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : G * (ε / (2 * Real.exp 1)) ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_right hG hε'.le).trans_eq ?_
      field_simp
    have h3 : ∑ k, gap (M.target θ) k * z k ≤
        allocationCost z (M.target θ') + K * (2 * η * (C * S.logEpoch u)) := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, allocationCost,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h4 : gap (M.target θ) k * z k ≤ (gap (M.target θ') k + 2 * η) * z k := by
        gcongr; linarith [(abs_le.1 (hgap k)).1]
      linarith [mul_le_mul_of_nonneg_left (hzC k) (show 0 ≤ 2 * η by positivity)]
    have h4 := hNε ε hε u ((le_max_right _ _).trans hu'')
    have h5 : K * (2 * η * (C * S.logEpoch u)) ≤ ε / 2 * S.logEpoch u := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 hL.le)
      have := mul_le_mul_of_nonneg_left hηQ (show 0 ≤ K * 2 * C * S.logEpoch u by positivity)
      linarith
    linarith [mul_le_mul_of_nonneg_right h2 hL.le]

end Incognita.P018
