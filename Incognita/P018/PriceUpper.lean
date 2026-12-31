/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.LateExplorations
public import Incognita.P018.SufficientPurchases
import Incognita.ForLML.SequentialLearning.FiniteActions
import Incognita.P018.ExactUpper
import Incognita.P018.SlowSchedule
import Incognita.TransferBandits.AnytimePlanTestCommitMeasurable

/-! # P018, `thm:price`(i): one anytime learner pays at most `Γ_{K-1}` times the value

At the end of the explorations, the pulls of a suboptimal arm are at most the largest target of the
late epochs, and the last target is nearly the largest one. So the late explorations cost at most
`Γ_{K-1} V̄_θ` at the last epoch, and `lem:epochs` bounds everything else.

## Main statements

* `onlineCount_lt_of_mem_aptExploration`: an arm is pulled in an exploration below its goals only.
* `exists_runTarget_le_add`: the targets hardly decrease.
* `aptLateRegret_le_sum`: the regret of the late explorations (Step 1 of the paper).
* `closedValue_mul_le`: the value at slightly smaller sizes, by convexity.
* `price_upper` [INC-P018, thm:price(i)]. -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- In the stack model, the rounds at which the arm `k` is pulled with fewer than `B` pulls are at
most `B`: LMLExplore's `card_filter_action_eq_and_pullCount_lt_le` for the stack model. -/
lemma card_le_of_onlineCount_lt {α : Type*} (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)
    {F : Finset ℕ} {k : α} {B : ℕ}
    (h : ∀ n ∈ F, f n (stackHist f X n) = k ∧ onlineCount k (stackHist f X n) < B) :
    F.card ≤ B := by
  classical
  refine (Finset.card_le_card fun n hn ↦ ?_).trans
    (LMLExplore.card_filter_action_eq_and_pullCount_lt_le
      (A := fun j (_ : Unit) ↦ f j (stackHist f X j)) k B (F.sup id + 1) ())
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, ← onlineCount_stackHist_eq_pullCount]
  exact ⟨Finset.le_sup (f := id) hn, h n hn⟩

section Run

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  (e : Fin (Fintype.card α) ≃ α)

/-- [INC-P018, proof of Theorem `thm:price`(i), Step 1] In the exploration of an epoch `u` whose
estimate is `θ'`, an arm `k ≠ k̂` is pulled only as long as it has fewer than `n_{0,u}` pulls or
fewer than `z̄_{u,k}`. -/
lemma onlineCount_lt_of_mem_aptExploration (hS : M.IsSlowSchedule S) (s : Source ι)
    (X : α → ℕ → ℝ) {u n : ℕ} (hn : n ∈ M.aptExploration S e s X u) {θ' : Θ}
    (hθ' : M.runEstimate S e s X u = some θ')
    (hk : M.aptArm S e s (M.aptHist S e s X n) ≠ bestArm (M.target θ')) :
    onlineCount (M.aptArm S e s (M.aptHist S e s X n)) (M.aptHist S e s X n) <
      max (initialPulls (S.epochHorizon u))
        ⌈M.runTarget S e s X u (M.aptArm S e s (M.aptHist S e s X n))⌉₊ := by
  classical
  obtain ⟨hn, g, hg⟩ := Finset.mem_filter.1 hn
  have hn' : n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u) := by simpa using hn
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    subst h; exact (hn'.1.trans_lt hn'.2).false
  -- the arm pulled is below its goal
  obtain ⟨-, k, hk0⟩ := aptPhase_explore hS (epochOf_eq hn') hg
  have h2 := BatchedBandits.firstArgmax_spec e
    (fun k ↦ (g k : ℝ) - onlineCount k (M.aptHist S e s X n)) k
  have ha : BatchedBandits.firstArgmax e
      (fun k ↦ (g k : ℝ) - onlineCount k (M.aptHist S e s X n)) =
        M.aptArm S e s (M.aptHist S e s X n) := by
    simp only [StructuredModel.aptArm, hg, StructuredModel.aptPlay]
  rw [ha] at h2
  have h3 : (onlineCount k (M.aptHist S e s X n) : ℝ) < g k := by exact_mod_cast hk0
  generalize M.aptArm S e s (M.aptHist S e s X n) = a at *
  have h4 : onlineCount a (M.aptHist S e s X n) < g a := by
    exact_mod_cast (by linarith : (onlineCount a (M.aptHist S e s X n) : ℝ) < g a)
  refine h4.trans_le ?_
  -- the goals are those of (E1) or of (E3)
  by_cases h1 : ∃ k, onlineCount k (M.aptHist S e s X n) < initialPulls (S.epochHorizon u)
  · unfold StructuredModel.aptPhase at hg
    simp only [epochOf_eq hn'] at hg
    rw [ite_eq_right (by omega), ite_eq_left h1] at hg
    obtain rfl := APTPhase.explore.inj hg
    exact le_max_left _ _
  · have hn0 (k : α) : initialPulls (S.epochHorizon u) ≤ onlineCount k (M.aptHist S e s X n) :=
      not_lt.1 fun h ↦ h1 ⟨k, h⟩
    have hE {v : ℕ} (hv : v ∈ Set.Icc 1 u) := aptEstimate_eq_runEstimate e s X hS hv hn'.1 hn0
    have htar : M.aptTarget S s.1 (M.aptEstimate S s (M.aptHist S e s X n)) u =
        M.runTarget S e s X u := by
      funext k
      rw [runTarget_eq e s X hS]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hE (Finset.mem_Icc.1 hv)]
    unfold StructuredModel.aptPhase at hg
    simp only [epochOf_eq hn', hE ⟨hu, le_rfl⟩, hθ', htar] at hg
    split_ifs at hg with h5 h6
    obtain rfl := APTPhase.explore.inj hg
    rw [StructuredModel.aptGoal, ite_eq_right hk]
    exact le_max_right _ _

end Run

section Upper

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}

/-- [INC-P018, proof of Theorem `thm:price`(i), Step 1] **The targets hardly decrease**: from some
epoch on, if the targets of an arm are at most `C L_u`, then
`z̄_u ≤ z̄_U + ε (L_U - L_u)` for `u ≤ U`. -/
lemma exists_runTarget_le_add [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S) {C ε : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) : ∃ u₀ : ℕ, ∀ (e : Fin (Fintype.card α) ≃ α) (s : Source ι) (X : α → ℕ → ℝ) (k : α)
      (u U : ℕ), u₀ ≤ u → u ≤ U →
      (∀ v ∈ Set.Icc u U, M.runTarget S e s X v k ≤ C * S.logEpoch v) →
        M.runTarget S e s X u k ≤ M.runTarget S e s X U k + ε * (S.logEpoch U - S.logEpoch u) := by
  have hlim : Tendsto (fun u ↦ C * (√(S.width (S.epochHorizon u)))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_width_epochHorizon hS))).const_mul C
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max 1 u₀, fun e s X k u U hu hU h ↦ ?_⟩
  induction U, hU using Nat.le_induction with
  | base => simp
  | succ U hU ih =>
    refine (ih fun v hv ↦ h v ⟨hv.1, hv.2.trans (Nat.le_succ U)⟩).trans ?_
    have h1 := ((short_explorations hK hM hS e s X).2 (U + 1) (by omega) k).2
    rw [Nat.add_sub_cancel] at h1
    have h2 := h U ⟨hU, Nat.le_succ U⟩
    have hw := S.one_le_width _ (S.start_le_epochHorizon U)
    have hL := zero_lt_one.trans_le (S.one_le_logEpoch U)
    have h3 : S.epochStep (U + 1) ≤
        (√(S.width (S.epochHorizon U)))⁻¹ * (S.width (S.epochHorizon U))⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hw) (hS.width_mono _ _
        (S.start_le_epochHorizon U) (Real.exp_le_exp.2 (S.logEpoch_mono (Nat.le_succ U))))
        (by norm_num)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith), ← Real.rpow_neg_one,
        ← Real.rpow_add (by linarith)]
      norm_num
    have h4 : S.logEpoch (U + 1) - S.logEpoch U =
        (S.width (S.epochHorizon U))⁻¹ * S.logEpoch U := by
      change S.logEpoch U * (1 + 1 / S.width (S.epochHorizon U)) - _ = _
      ring
    have h5 := hu₀ U (by omega)
    have h6 : S.epochStep (U + 1) * M.runTarget S e s X U k ≤
        ε * (S.logEpoch (U + 1) - S.logEpoch U) := by
      calc _ ≤ S.epochStep (U + 1) * (C * S.logEpoch U) :=
            mul_le_mul_of_nonneg_left h2 (epochStep_mem _).1
        _ ≤ (√(S.width (S.epochHorizon U)))⁻¹ * (S.width (S.epochHorizon U))⁻¹ *
              (C * S.logEpoch U) := by gcongr
        _ = C * (√(S.width (S.epochHorizon U)))⁻¹ *
              ((S.width (S.epochHorizon U))⁻¹ * S.logEpoch U) := by ring
        _ ≤ _ := by rw [h4]; gcongr
    linarith

omit [MetricSpace Θ] [CompactSpace Θ] [MeasurableSingletonClass α] [MeasurableSingletonClass ι] in
open Classical in
/-- [INC-P018, proof of Theorem `thm:price`(i), Step 1] **The late explorations.** If in every
late epoch the estimate has the best arm of `θ`, and the target of each other arm `k` is at most
`Y k`, then the late explorations cost at most `∑_k Δ_k (Y_k + √L + 2)`. -/
lemma aptLateRegret_le_sum (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α) (θ : Θ)
    (s : Source ι) (x' : ι → ℕ → ℝ) (X : α → ℕ → ℝ) (T : ℕ) {Y : α → ℝ} (hY : ∀ k, 0 ≤ Y k)
    (h : (∀ u ∈ Set.Icc 1 (S.epochOf (T - 1)), S.logEpoch (S.epochOf (T - 1)) ^ (1 / 4 : ℝ) ≤
        S.logEpoch u → M.IsGoodEpoch S θ x' X u) →
      ∀ u ∈ Set.Icc 1 (S.epochOf (T - 1)), √(S.logEpoch (S.epochOf (T - 1))) < S.logEpoch u →
        (∃ θ', M.runEstimate S e s X u = some θ' ∧
          bestArm (M.target θ') = bestArm (M.target θ)) ∧
        ∀ k ≠ bestArm (M.target θ), M.runTarget S e s X u k ≤ Y k) :
    M.aptLateRegret S e θ s x' X T ≤
      ∑ k, gap (M.target θ) k * (Y k + √(S.logEpoch (S.epochOf (T - 1))) + 2) := by
  set U := S.epochOf (T - 1)
  set L := S.logEpoch U
  have hrhs : 0 ≤ ∑ k, gap (M.target θ) k * (Y k + √L + 2) := Finset.sum_nonneg fun k _ ↦
    mul_nonneg gap_nonneg (by linarith [hY k, Real.sqrt_nonneg L])
  unfold StructuredModel.aptLateRegret
  dsimp only
  split_ifs with hE
  swap
  · exact hrhs
  replace h := h hE
  set a : ℕ → α := fun n ↦ M.aptArm S e s (M.aptHist S e s X n) with ha
  set I := (Finset.Icc 1 U).filter fun u ↦ √L < S.logEpoch u
  have hdisj : (I : Set ℕ).PairwiseDisjoint
      fun u ↦ (M.aptExploration S e s X u).filter fun n ↦ n < T := by
    intro u _ v _ huv
    refine Finset.disjoint_left.2 fun n hn hn' ↦ huv ?_
    have h1 {w : ℕ} (hw : n ∈ (M.aptExploration S e s X w).filter fun n ↦ n < T) :
        S.epochOf n = w :=
      epochOf_eq (by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1)
    exact (h1 hn).symm.trans (h1 hn')
  rw [← Finset.sum_biUnion hdisj]
  set F := I.biUnion fun u ↦ (M.aptExploration S e s X u).filter fun n ↦ n < T
  rw [← Finset.sum_fiberwise F a]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun n hn ↦ by
    rw [show M.aptArm S e s (M.aptHist S e s X n) = k from (Finset.mem_filter.1 hn).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases eq_or_ne k (bestArm (M.target θ)) with rfl | hk
  · simp
  refine mul_le_mul_of_nonneg_left ?_ gap_nonneg
  have hcard : (F.filter fun n ↦ a n = k).card ≤ max (initialPulls (S.epochHorizon U)) ⌈Y k⌉₊ := by
    refine card_le_of_onlineCount_lt (fun _ h ↦ M.aptArm S e s h) X (k := k) fun n hn ↦ ?_
    obtain ⟨hnF, hnk⟩ := Finset.mem_filter.1 hn
    obtain ⟨u, hu, hnu⟩ := Finset.mem_biUnion.1 hnF
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    rw [Finset.mem_Icc] at hu1
    obtain ⟨⟨θ', hθ', hb⟩, htar⟩ := h u hu1 hu2
    have h1 := onlineCount_lt_of_mem_aptExploration e hS s X (Finset.mem_filter.1 hnu).1 hθ'
      (by rw [hb]; exact hnk.trans_ne hk)
    rw [show M.aptArm S e s (M.aptHist S e s X n) = k from hnk] at h1
    refine ⟨hnk, h1.trans_le (max_le_max ?_ (Nat.ceil_mono (htar k hk)))⟩
    unfold initialPulls
    rw [S.log_epochHorizon, S.log_epochHorizon]
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (S.logEpoch_mono hu1.2))
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [Nat.cast_max, initialPulls, S.log_epochHorizon]
  have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg L)
  have h2 := Nat.ceil_lt_add_one (hY k)
  exact max_le (by linarith [hY k]) (by linarith [Real.sqrt_nonneg L])

/-- [INC-P018, proof of Theorem `thm:price`(i), Step 2] The closed value at the sizes `l c`,
`l ≤ 1`: at most the value at `c` plus `(1 - l) H_θ`, by convexity between `c` and `0`. -/
lemma closedValue_mul_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {l : ℝ≥0} (hl : l ≤ 1) (c : ι → ℝ≥0) :
    M.closedValue θ (fun j ↦ ((l * c j : ℝ≥0) : ℝ≥0∞)) ≤
      M.closedValue θ (fun j ↦ (c j : ℝ≥0∞)) +
        ((1 - l : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (M.valueBound θ) := by
  have h := (value_convex hK hM hθ subset_rfl).1.2 (Set.mem_univ c) (Set.mem_univ (0 : ι → ℝ≥0))
    (zero_le (a := l)) (zero_le (a := 1 - l)) (add_tsub_cancel_of_le hl)
  have h0 : (fun j ↦ ((l • c + (1 - l) • (0 : ι → ℝ≥0)) j : ℝ≥0∞)) =
      fun j ↦ ((l * c j : ℝ≥0) : ℝ≥0∞) := by
    funext j; simp
  beta_reduce at h
  rw [h0] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_le_of_le_one_left' (by exact_mod_cast hl)
  · rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (closedValue_le_valueBound hK hM hθ _) _

/-- [INC-P018, proof of Theorem `thm:price`(i), Steps 1 and 2] For `T` large, at every point, the
late explorations cost at most `(Γ_{K-1} V̄_θ(N'(T) / L) + ε) L`, with `L = L_{u_T}`. -/
lemma eventually_aptLateRegret_le [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop, ∀ (ω : SourceSpace ι) (X : α → ℕ → ℝ),
      ENNReal.ofReal (M.aptLateRegret S e θ (sourceData (ρ T) ω) ω.2 X T) ≤
        (priceOfGoods (Fintype.card α - 1) * M.closedValue θ (fun j ↦
            ENNReal.ofReal (ρ T ω j / S.logEpoch (S.epochOf (T - 1)))) + ENNReal.ofReal ε) *
          ENNReal.ofReal (S.logEpoch (S.epochOf (T - 1))) := by
  obtain ⟨C, u₂, uε, hC, h2⟩ := sufficient_purchases hK hM hS hθ
  have hK0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card α : ℝ) with hKdef
  obtain ⟨u₀, h0⟩ := exists_runTarget_le_add (ι := ι) hK hM hS (zero_le_one.trans hC)
    (show 0 < ε / 4 / K by positivity)
  have hL := (tendsto_logEpoch hS).comp (tendsto_epochOf hS)
  have hsL := Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [(tendsto_epochOf hS).eventually_ge_atTop (uε (ε / 4)), hL.eventually_gt_atTop 1,
    hsL.eventually_ge_atTop (S.logEpoch (max u₀ u₂)), hsL.eventually_ge_atTop (4 * K / ε),
    eventually_gt_atTop S.start, hsL.eventually_ge_atTop 2]
    with T hT1 hT2 hT3 hT4 hT5 hT6 ω X
  simp only [Function.comp_apply] at hT2 hT3 hT4 hT6
  have hU1 := (log_mem_epoch hS hT5).1
  set U := S.epochOf (T - 1)
  set L := S.logEpoch U
  set s := sourceData (ρ T) ω
  have hL0 : 0 < L := zero_lt_one.trans hT2
  have hsq := Real.mul_self_sqrt hL0.le
  have hlate {u : ℕ} (hu : √L < S.logEpoch u) : max u₀ u₂ ≤ u :=
    (S.logEpoch_mono.reflect_lt (hT3.trans_lt hu)).le
  by_cases hE : ∀ u ∈ Set.Icc 1 U, L ^ (1 / 4 : ℝ) ≤ S.logEpoch u → M.IsGoodEpoch S θ ω.2 X u
  swap
  · have h1 : M.aptLateRegret S e θ s ω.2 X T = 0 := by
      unfold StructuredModel.aptLateRegret
      exact ite_eq_right hE
    simp [h1]
  -- the late epochs are safe
  have hsafe {u : ℕ} (hu : u ∈ Set.Icc 1 U) (hu' : √L < S.logEpoch u) :
      M.IsSafeEpoch S θ ω.2 X u := fun v hv hv' ↦ by
    refine hE v ⟨hv.1, hv.2.trans hu.2⟩ (le_trans ?_ hv')
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hu'.le)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  have hUlate : √L < L := by nlinarith
  have hU := h2 e ρ hρ T ω X U hU1 ((le_max_right _ _).trans (hlate hUlate))
    (hsafe ⟨hU1, le_rfl⟩ hUlate)
  have hz0 (k : α) : 0 ≤ M.runTarget S e s X U k := by
    rw [runTarget_eq e s X hS]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (epochWeight_nonneg U v) (NNReal.coe_nonneg _)
  have h1 := aptLateRegret_le_sum hS e θ s ω.2 X T
    (Y := fun k ↦ M.runTarget S e s X U k + ε / 4 / K * L)
    (fun k ↦ add_nonneg (hz0 k) (by positivity)) fun _ u hu hu' ↦ by
      have hu2 := h2 e ρ hρ T ω X u hu.1 ((le_max_right _ _).trans (hlate hu')) (hsafe hu hu')
      refine ⟨hu2.1.1, fun k hk ↦ (h0 e s X k u U ((le_max_left _ _).trans (hlate hu')) hu.2
        fun v hv ↦ ?_).trans ?_⟩
      · have hv' := hu'.trans_le (S.logEpoch_mono hv.1)
        have hvU : v ∈ Set.Icc 1 U := ⟨hu.1.trans hv.1, hv.2⟩
        exact (h2 e ρ hρ T ω X v hvU.1 ((le_max_right _ _).trans (hlate hv')) (hsafe hvU hv')).2.1
          k hk
      · gcongr
        exact sub_le_self _ (zero_le_one.trans (S.one_le_logEpoch u))
  have h3 : ∑ k, gap (M.target θ) k * (M.runTarget S e s X U k + ε / 4 / K * L + √L + 2) ≤
      ∑ k, gap (M.target θ) k * M.runTarget S e s X U k + 3 * (ε / 4) * L := by
    have h4 : ε / 4 / K * L + √L + 2 ≤ 3 * (ε / 4) * L / K := by
      have h5 : K * √L ≤ ε / 4 * L := by
        have h6 := (div_le_iff₀ hε).1 hT4
        nlinarith [mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg L)]
      have h7 : √L ≤ ε / 4 / K * L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hK0]; linarith
      have h8 : 3 * (ε / 4) * L / K = 3 * (ε / 4 / K * L) := by ring
      linarith
    calc _ ≤ ∑ k, (gap (M.target θ) k * M.runTarget S e s X U k + 3 * (ε / 4) * L / K) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [add_assoc, add_assoc, ← add_assoc (ε / 4 / K * L), mul_add]
          gcongr
          exact (mul_le_of_le_one_left (by positivity) (gap_target_le_one θ k)).trans h4
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hKdef]
          congr 1
          field_simp
  refine (ENNReal.ofReal_le_ofReal (h1.trans h3)).trans (ENNReal.ofReal_add_le.trans ?_)
  refine (add_le_add (hU.2.2 (ε / 4) (by positivity) hT1) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ← add_mul, add_assoc,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 3
  ring

end Upper

/-- [INC-P018, Theorem `thm:price`(i)] Let `K ≥ 2` and let the prior data be source data. There is
an anytime learner, which depends neither on `θ` nor on the size rule, that is consistent for
every size rule and satisfies, for every size rule and every `θ ∈ Θ_1`,
`E_θ[(R_T / log T - Γ_{K-1} V̄_θ(c_T))_+] → 0` as `T → ∞`.

Form: an anytime learner is one learner `π` for all the horizons, the constant sequence
`fun _ ↦ π`; it is chosen before the size rules `ρ` and before `θ`. The positive part is the
truncated subtraction of `[0, ∞]`, and the expectation a lower integral. -/
theorem price_upper {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    ∃ π : PriorDataAlgorithm (Source ι) α,
      ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ π) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, (ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T) -
              priceOfGoods (Fintype.card α - 1) * M.closedValue θ (sizeRatio T x.1))
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) π T)) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := slow_schedule hK hM
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨M.anytimePlanTestCommit S e, fun ρ hρ ↦
    ⟨anytimePlanTestCommit_consistent e hK hS hρ, fun θ hθ ↦ ?_⟩⟩
  have : Nonempty Θ := ⟨θ⟩
  obtain ⟨_, u₂, _, -, h2⟩ := sufficient_purchases hK hM hS hθ
  obtain ⟨hr, -, h3⟩ := late_explorations hK hM hS e hρ
  obtain ⟨Q, hQm, hQ, hQ0⟩ := h3 θ hθ ⟨u₂, fun T ω X u hu1 hu hs ↦
    (h2 e ρ hρ T ω X u hu1 hu hs).1.2⟩
  set W := (sourceMeasure (M.source θ)).prod
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
  set Γ := priceOfGoods (Fintype.card α - 1)
  have hΓ : Γ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priceOfGoods_le_exp _)
  set H := ENNReal.ofReal (M.valueBound θ) with hH
  have hH' : H ≠ ∞ := ENNReal.ofReal_ne_top
  let r : ℕ → ℝ := fun T ↦ S.logEpoch (S.epochOf (T - 1)) / Real.log T
  have hr' : Tendsto r atTop (𝓝 1) := hr
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨ε, hε0, hε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  -- the deterministic error
  let D : ℕ → ℝ≥0∞ := fun T ↦ Γ * H * ENNReal.ofReal (r T - 1) +
    (Γ * (ENNReal.ofReal (1 - (r T)⁻¹) * H) + ε) * ENNReal.ofReal (r T)
  have hD : Tendsto D atTop (𝓝 ε) := by
    have h1 : Tendsto (fun T ↦ ENNReal.ofReal (r T - 1)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hr'.sub_const 1)
    have h4 : Tendsto (fun T ↦ ENNReal.ofReal (1 - (r T)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((hr'.inv₀ one_ne_zero).const_sub 1)
    have h5 : Tendsto (fun T ↦ ENNReal.ofReal (r T)) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal hr'
    have h6 := (ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.mul_ne_top hΓ hH'))).add
      (ENNReal.Tendsto.mul ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h4 (.inr hH'))
        (.inr hΓ)).add_const (ε : ℝ≥0∞)) (.inr ENNReal.one_ne_top) h5 (.inr (by simp)))
    simpa using h6
  have hlim := hD.add hQ0
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually_le_const hε, eventually_ge_atTop 3,
    eventually_gt_atTop S.start, eventually_aptLateRegret_le hK hM hS e hρ hθ
      (show (0 : ℝ) < ε by exact_mod_cast hε0)] with T hT hT3 hTs hTlate
  refine le_trans ?_ hT
  have hl : 0 < Real.log T := zero_lt_one.trans_le (Real.one_le_log_natCast_of_three_le hT3)
  have hlL := (log_mem_epoch hS hTs).2.2
  have hL0 := hl.trans_le hlL
  have hr1 : 1 ≤ r T := (one_le_div hl).2 hlL
  have hr0 : 0 ≤ 1 - (r T)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr1)
  have hF : Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦
      (sourceData (ρ T) x.1, M.aptHist S e (sourceData (ρ T) x.1) x.2 T) := by
    have hD : Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦ sourceData (ρ T) x.1 :=
      (measurable_sourceData (hρ T).measurable).comp measurable_fst
    exact hD.prodMk ((measurable_aptHist (M := M) (S := S) e T).comp (hD.prodMk measurable_snd))
  rw [priorGame_anytimePlanTestCommit e (fun T ↦ (hρ T).measurable) T θ]
  refine (lintegral_map_le _ hF.aemeasurable).trans ?_
  calc _ ≤ ∫⁻ x, (D T + Q T x / ENNReal.ofReal (Real.log T)) ∂W := by
        refine lintegral_mono fun x ↦ tsub_le_iff_left.2 ?_
        obtain ⟨ω, X⟩ := x
        have h1 := hQ T hTs ω X
        -- the sizes at `L` and at `log T`
        let l : ℝ≥0 := (r T)⁻¹.toNNReal
        have hl1 : l ≤ 1 := Real.toNNReal_le_one.2 (inv_le_one_of_one_le₀ hr1)
        have h4 := closedValue_mul_le hK hM hθ hl1 fun j ↦ (ρ T ω j / Real.log T).toNNReal
        have h5 : (fun j ↦ ((l * (ρ T ω j / Real.log T).toNNReal : ℝ≥0) : ℝ≥0∞)) =
            fun j ↦ ENNReal.ofReal (ρ T ω j / S.logEpoch (S.epochOf (T - 1))) := by
          funext j
          rw [← Real.toNNReal_mul (by positivity), ENNReal.ofReal]
          congr 2
          simp only [r]
          field_simp
        have h6 : ((1 - l : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (r T)⁻¹) := by
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.coe_sub]
          rfl
        rw [h5, h6] at h4
        change _ ≤ M.closedValue θ (sizeRatio T (sourceData (ρ T) ω)) + _ at h4
        have hVH := closedValue_le_valueBound hK hM hθ (sizeRatio T (sourceData (ρ T) ω))
        change _ ≤ Γ * M.closedValue θ (sizeRatio T (sourceData (ρ T) ω)) + _
        generalize M.closedValue θ (sizeRatio T (sourceData (ρ T) ω)) = V at h4 hVH ⊢
        have h8 : ENNReal.ofReal (S.logEpoch (S.epochOf (T - 1))) / ENNReal.ofReal (Real.log T) =
            ENNReal.ofReal (r T) := (ENNReal.ofReal_div_of_pos hl).symm
        have h9 : ENNReal.ofReal (r T) = 1 + ENNReal.ofReal (r T - 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hr1)]
          congr 1; ring
        calc _ ≤ ENNReal.ofReal (M.aptLateRegret S e θ (sourceData (ρ T) ω) ω.2 X T) /
                ENNReal.ofReal (Real.log T) + Q T (ω, X) / ENNReal.ofReal (Real.log T) := by
              rw [ENNReal.ofReal_div_of_pos hl, ← ENNReal.add_div]
              gcongr
              refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
              rw [ENNReal.ofReal_coe_nnreal]
          _ ≤ (Γ * (V + ENNReal.ofReal (1 - (r T)⁻¹) * H) + ε) * ENNReal.ofReal (r T) +
                Q T (ω, X) / ENNReal.ofReal (Real.log T) := by
              rw [← h8, ← mul_div_assoc]
              gcongr
              refine (hTlate ω X).trans ?_
              rw [ENNReal.ofReal_coe_nnreal]
              gcongr
          _ = Γ * V + Γ * V * ENNReal.ofReal (r T - 1) +
                (Γ * (ENNReal.ofReal (1 - (r T)⁻¹) * H) + ε) * ENNReal.ofReal (r T) +
                Q T (ω, X) / ENNReal.ofReal (Real.log T) := by
              rw [mul_add, add_assoc (Γ * V), add_mul (Γ * V)]
              nth_rw 1 [h9]
              ring
          _ ≤ Γ * V + (D T + Q T (ω, X) / ENNReal.ofReal (Real.log T)) := by
              rw [add_assoc, add_assoc, ← add_assoc (Γ * V * _)]
              simp only [D]
              gcongr
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        simp only [div_eq_mul_inv]
        exact lintegral_mul_const _ (hQm T).coe_nnreal_ennreal

end Incognita.P018
