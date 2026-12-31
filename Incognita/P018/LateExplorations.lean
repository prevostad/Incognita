/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.EpochRun
public import Incognita.P018.CloseEstimate
import Incognita.P018.Consistent
import Incognita.P018.UCBRegret
import Incognita.TransferBandits.AnytimePlanTestCommitMeasurable

/-! # P018, `lem:epochs`: only the late explorations count

The epochs are few: `u ≤ 2 (log L_u)²`. So the wrong commitments, UCB1, the epochs that are not good
and the small epochs have a total cost of at most `√L`, up to a power of `log L`.

## Main statements

* `cast_le_two_mul_log_logEpoch_sq`, `tendsto_logEpoch_epochOf_div_log`: the epochs.
* `onlineRegret_aptHist_le`, `exists_epochCosts`: the regret of a run, epoch by epoch.
* `measure_exists_not_good_le`: the epochs that are not good.
* `anytimePlanTestCommit_consistent`: claim (a), through `priorGame_anytimePlanTestCommit`.
* `late_explorations` [INC-P018, lem:epochs]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Epochs

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} {S : Schedule α}

/-- [INC-P018, proof of Lemma `lem:epochs`, (eq:uT)] **The epochs are few**: `u ≤ 2 (log L_u)²`,
since `L_{v+1} / L_v = 1 + 1 / w_v` and `w_v ≤ w_u ≤ log L_u` for `v ≤ u`. -/
lemma cast_le_two_mul_log_logEpoch_sq (hS : M.IsSlowSchedule S) (u : ℕ) :
    (u : ℝ) ≤ 2 * Real.log (S.logEpoch u) ^ 2 := by
  set w := S.width (S.epochHorizon u) with hw
  have hw1 : 1 ≤ w := S.one_le_width _ (S.start_le_epochHorizon u)
  have hstep (v : ℕ) (hv : v ≤ u) : (v : ℝ) / (2 * w) ≤ Real.log (S.logEpoch v) := by
    induction v with
    | zero => simpa using Real.log_nonneg (S.one_le_logEpoch 0)
    | succ v ih =>
      have h1 := S.one_le_width _ (S.start_le_epochHorizon v)
      have h2 : S.width (S.epochHorizon v) ≤ w := hS.width_mono _ _ (S.start_le_epochHorizon v)
        (Real.exp_le_exp.2 (S.logEpoch_mono (by omega)))
      have hL := zero_lt_one.trans_le (S.one_le_logEpoch v)
      set x := 1 / S.width (S.epochHorizon v) with hx
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 := (div_le_one (by linarith)).2 h1
      have h3 : x / 2 ≤ Real.log (1 + x) := by
        refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx0.le)
        rw [div_le_div_iff₀ two_pos (by linarith)]
        nlinarith
      have h4 : 1 / w ≤ x := one_div_le_one_div_of_le (by linarith) h2
      change _ ≤ Real.log (S.logEpoch v * (1 + x))
      rw [Real.log_mul hL.ne' (by positivity)]
      have h5 : ((v + 1 : ℕ) : ℝ) / (2 * w) = v / (2 * w) + 1 / w / 2 := by
        push_cast; field_simp
      rw [h5]
      linarith [ih (by omega)]
  have h1 := hstep u le_rfl
  have h2 := hS.width_le_log_log _ (S.start_le_epochHorizon u)
  rw [S.log_epochHorizon, ← hw] at h2
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- Every round is in an epoch. -/
lemma lt_epochEnd_epochOf (hS : M.IsSlowSchedule S) (n : ℕ) : n < S.epochEnd (S.epochOf n) := by
  refine Nat.sInf_mem (s := {u | n < S.epochEnd u}) ?_
  have h := (Real.tendsto_exp_atTop.comp (tendsto_logEpoch hS)).eventually_ge_atTop ((n : ℝ) + 1)
  obtain ⟨u, hu⟩ := h.exists
  exact ⟨u, Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hu))⟩

/-- For `T > T_0`, the epoch `u_T` of the round `T` has `u_T ≥ 1` and
`L_{u_T - 1} < log T ≤ L_{u_T}`. -/
lemma log_mem_epoch (hS : M.IsSlowSchedule S) {T : ℕ} (hT : S.start < T) :
    1 ≤ S.epochOf (T - 1) ∧ S.logEpoch (S.epochOf (T - 1) - 1) < Real.log T ∧
      Real.log T ≤ S.logEpoch (S.epochOf (T - 1)) := by
  have h0 := lt_epochEnd_epochOf hS (T - 1)
  have h1 : 1 ≤ S.epochOf (T - 1) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, S.epochEnd_zero] at h0
    omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨h2, h3⟩ := (S.epochOf_eq_iff h1).1 rfl
  rw [Nat.sub_add_cancel (by omega)] at h2 h3
  exact ⟨h1, (Real.lt_log_iff_exp_lt hT0).2 h2, (Real.log_le_iff_le_exp hT0).2 h3⟩

/-- The epoch of the round `T` tends to infinity. -/
lemma tendsto_epochOf (hS : M.IsSlowSchedule S) :
    Tendsto (fun T : ℕ ↦ S.epochOf (T - 1)) atTop atTop := by
  refine tendsto_atTop.2 fun u ↦ ?_
  filter_upwards [eventually_gt_atTop (S.epochEnd u)] with T hT
  by_contra! h
  have := (lt_epochEnd_epochOf hS (T - 1)).trans_le (S.epochEnd_mono h.le)
  omega

/-- [INC-P018, Lemma `lem:epochs`, first claim] `L_{u_T} / log T → 1`. -/
lemma tendsto_logEpoch_epochOf_div_log (hS : M.IsSlowSchedule S) :
    Tendsto (fun T : ℕ ↦ S.logEpoch (S.epochOf (T - 1)) / Real.log T) atTop (𝓝 1) := by
  have hlim : Tendsto (fun T : ℕ ↦ 1 + 1 / S.width (S.epochHorizon (S.epochOf (T - 1) - 1))) atTop
      (𝓝 1) := by
    simpa using ((tendsto_width_epochHorizon hS).comp ((tendsto_sub_atTop_nat 1).comp
      (tendsto_epochOf hS))).const_div_atTop 1 |>.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop S.start] with T hT <;>
    obtain ⟨h1, h2, h3⟩ := log_mem_epoch hS hT
  · exact (one_le_div ((zero_lt_one.trans_le (S.one_le_logEpoch _)).trans h2)).2 h3
  · have h4 := zero_lt_one.trans_le (S.one_le_logEpoch (S.epochOf (T - 1) - 1))
    have h5 := S.one_le_width _ (S.start_le_epochHorizon (S.epochOf (T - 1) - 1))
    rw [div_le_iff₀ (h4.trans h2), mul_comm]
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' h1
    rw [hv, Nat.add_sub_cancel] at h2 h5 ⊢
    exact mul_le_mul_of_nonneg_right h2.le 
      (add_nonneg zero_le_one (one_div_nonneg.2 (zero_le_one.trans h5)))

/-- The number of pulls `m_v` for `v ≤ u`: at most `2 L_v (1 + log L_u)`. -/
lemma maxPulls_epochHorizon_le (hS : M.IsSlowSchedule S) {v u : ℕ} (h : v ≤ u) :
    (S.maxPulls (S.epochHorizon v) : ℝ) ≤ 2 * S.logEpoch v * (1 + Real.log (S.logEpoch u)) := by
  have h1 := hS.maxPulls_le _ (S.start_le_epochHorizon v)
  have h2 := hS.width_le_log_log _ (S.start_le_epochHorizon v)
  rw [S.log_epochHorizon] at h1 h2
  have h3 := zero_lt_one.trans_le (S.one_le_logEpoch v)
  have h4 := Real.log_le_log h3 (S.logEpoch_mono h)
  nlinarith

end Epochs

section Run

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  (e : Fin (Fintype.card α) ≃ α)

open Classical in
/-- [INC-P018, proof of Lemma `lem:epochs`] **The regret of a run, epoch by epoch**: the first `T_0`
rounds, the explorations of the epochs with `L_u > c`, at most `K m_u ≤ 2 K c (1 + log L)` for each
other exploration, and the other rounds of each epoch, until its end. -/
lemma onlineRegret_aptHist_le (hS : M.IsSlowSchedule S) (s : Source ι) (X : α → ℕ → ℝ) (θ : Θ)
    (T : ℕ) {c : ℝ} (hc : 0 ≤ c) : onlineRegret (M.target θ) (M.aptHist S e s X T) ≤
      ∑ u ∈ (Finset.Icc 1 (S.epochOf (T - 1))).filter fun u ↦ c < S.logEpoch u,
        ∑ n ∈ (M.aptExploration S e s X u).filter fun n ↦ n < T,
          gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n)) +
      (S.start + S.epochOf (T - 1) * (Fintype.card α *
        (2 * c * (1 + Real.log (S.logEpoch (S.epochOf (T - 1))))))) +
      ∑ u ∈ Finset.Icc 1 (S.epochOf (T - 1)),
        (∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \ M.aptExploration S e s X u,
          ENNReal.ofReal (gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n)))).toReal := by
  set r : ℕ → ℝ := fun n ↦ gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n))
  let g : ℕ → ℝ := fun n ↦ if n < T then r n else 0
  have hr0 (n : ℕ) : 0 ≤ r n := gap_nonneg
  have hgr (n : ℕ) : g n ≤ r n := by dsimp only [g]; split_ifs; exacts [le_rfl, hr0 n]
  have hsplit (U : ℕ) : ∑ n ∈ Finset.range (S.epochEnd U), g n =
      ∑ n ∈ Finset.range S.start, g n +
        ∑ u ∈ Finset.Icc 1 U, ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u), g n := by
    induction U with
    | zero => simp [S.epochEnd_zero]
    | succ U ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih, Nat.add_sub_cancel,
        Finset.sum_range_add_sum_Ico _ (S.epochEnd_mono (Nat.le_succ U))]
  have h2 := lt_epochEnd_epochOf hS (T - 1)
  set U := S.epochOf (T - 1)
  have h1 : onlineRegret (M.target θ) (M.aptHist S e s X T) =
      ∑ n ∈ Finset.range (S.epochEnd U), g n := by
    rw [StructuredModel.aptHist, onlineRegret_stackHist, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h3 : ∑ n ∈ Finset.range S.start, g n ≤ S.start := (Finset.sum_le_card_nsmul _ _ 1
    fun n _ ↦ (hgr n).trans (gap_target_le_one θ _)).trans (by simp)
  have h4 : ∑ u ∈ Finset.Icc 1 U, ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u), g n ≤
      ∑ u ∈ Finset.Icc 1 U, (∑ n ∈ (M.aptExploration S e s X u).filter fun n ↦ n < T, r n +
        (∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \ M.aptExploration S e s X u,
          ENNReal.ofReal (r n)).toReal) := Finset.sum_le_sum fun u _ ↦ by
    have hsub : M.aptExploration S e s X u ⊆ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) :=
      Finset.filter_subset _ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hr0 n,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hr0 n), ← Finset.sum_sdiff hsub, add_comm,
      Finset.sum_filter]
    exact add_le_add le_rfl (Finset.sum_le_sum fun n _ ↦ hgr n)
  have hl := Real.log_nonneg (S.one_le_logEpoch U)
  have h5 : ∑ u ∈ (Finset.Icc 1 U).filter fun u ↦ ¬ c < S.logEpoch u,
      ∑ n ∈ (M.aptExploration S e s X u).filter fun n ↦ n < T, r n ≤
        U * (Fintype.card α * (2 * c * (1 + Real.log (S.logEpoch U)))) := by
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card α * (2 * c * (1 + Real.log
      (S.logEpoch U)))) fun u hu ↦ ?_).trans ?_
    · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hu
      refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ ↦ gap_target_le_one θ _).trans ?_
      rw [nsmul_eq_mul, mul_one]
      refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
        (card_aptExploration_le e s X hS u))).trans ?_
      rw [Nat.cast_mul]
      have h8 := maxPulls_epochHorizon_le hS (Finset.mem_Icc.1 h6).2
      exact mul_le_mul_of_nonneg_left (h8.trans (by gcongr; exact not_lt.1 h7)) (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul]
      gcongr
      exact (Finset.card_filter_le _ _).trans (by simp)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U)
    (fun u ↦ c < S.logEpoch u) fun u ↦ ∑ n ∈ (M.aptExploration S e s X u).filter _, r n] at h4
  rw [h1, hsplit]
  refine (add_le_add h3 h4).trans ((add_le_add_left (add_le_add_right h5 _) _ |>
    add_le_add le_rfl).trans_eq ?_)
  ring

omit [Nonempty α] [Fintype ι] in
/-- [INC-P018, proof of Lemma `lem:epochs`, Step 3] **The epochs that are not good**: one of the
epochs `v ≤ u` with `L_v ≥ a` is not good with probability at most `u / a²`, by (S4). -/
lemma measure_exists_not_good_le (hS : M.IsSlowSchedule S) (θ : Θ) (u : ℕ) {a : ℝ} (ha : 0 < a) :
    ((sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
      {x | ∃ v ∈ Finset.Icc 1 u, a ≤ S.logEpoch v ∧ ¬ M.IsGoodEpoch S θ x.1.2 x.2 v} ≤
        ENNReal.ofReal (u / a ^ 2) := by
  have hset : {x : SourceSpace ι × (α → ℕ → ℝ) | ∃ v ∈ Finset.Icc 1 u, a ≤ S.logEpoch v ∧
      ¬ M.IsGoodEpoch S θ x.1.2 x.2 v} = ⋃ v ∈ Finset.Icc 1 u,
        {x | a ≤ S.logEpoch v ∧ ¬ M.IsGoodEpoch S θ x.1.2 x.2 v} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (ENNReal.ofReal (a ^ 2)⁻¹) fun v _ ↦ ?_).trans_eq ?_)
  · by_cases hv : a ≤ S.logEpoch v
    · have h := hS.measure_compl_good_le _ (S.start_le_epochHorizon v) θ
      rw [S.log_epochHorizon] at h
      refine (measure_mono fun x hx ↦ ?_).trans (h.trans ?_)
      · exact hx.2
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    · simp [hv]
  · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The game of `Anytime Plan-Test-Commit` with source data**, on the source space and the
stacks. -/
lemma priorGame_anytimePlanTestCommit [MeasurableSingletonClass α] {ρ : ℕ → SourceSpace ι → ι → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) (T : ℕ) (θ : Θ) :
    priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.anytimePlanTestCommit S e) T =
      ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)).map
        fun x ↦ (sourceData (ρ T) x.1, M.aptHist S e (sourceData (ρ T) x.1) x.2 T) := by
  have hD := measurable_sourceData (hρ T)
  have hH := measurable_aptHist (M := M) (S := S) e T
  refine (priorGame_eq_map_stackHist (M.measurable_aptArm S e) (M.anytimePlanTestCommit_policy S e)
    (M.sourcePrior ρ T θ) (M.target θ) T hH).trans ?_
  rw [StructuredModel.sourcePrior, sourceLaw,
    ← Measure.map_id (μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k),
    Measure.map_prod_map _ _ hD measurable_id, Measure.map_id]
  exact Measure.map_map (measurable_fst.prodMk hH) (hD.prodMap measurable_id)

end Run

section Late

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ}

open Classical in
/-- [INC-P018, proof of Lemma `lem:epochs`, Steps 1 and 2] **The costs `J_u` of the epochs outside
the explorations**: `E[J_u] ≤ C L_u ℙ(UCB1 is played in the epoch u) + 1`. -/
lemma exists_epochCosts (hK : 2 ≤ Fintype.card α) (hS : M.IsSlowSchedule S)
    (hρ : IsSourceStrategy ρ) (θ : Θ) {W : Measure (SourceSpace ι × (α → ℕ → ℝ))}
    (hW : W = (sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) :
    ∃ (J : ℕ → ℕ → SourceSpace ι × (α → ℕ → ℝ) → ℝ≥0∞) (C : ℝ), 0 ≤ C ∧
      (∀ T u, Measurable (J T u)) ∧ (∀ T u x, J T u x ≠ ∞) ∧
      (∀ T u, 1 ≤ u → ∫⁻ x, J T u x ∂W ≤ ENNReal.ofReal (C * S.logEpoch u) *
        W {x | M.PlaysUCB S e (sourceData (ρ T) x.1) x.2 u} + 1) ∧
      ∀ T ω X (c : ℝ), 0 ≤ c → onlineRegret (M.target θ) (M.aptHist S e (sourceData (ρ T) ω) X T) ≤
        ∑ u ∈ (Finset.Icc 1 (S.epochOf (T - 1))).filter fun u ↦ c < S.logEpoch u,
          ∑ n ∈ (M.aptExploration S e (sourceData (ρ T) ω) X u).filter fun n ↦ n < T,
            gap (M.target θ) (M.aptArm S e (sourceData (ρ T) ω)
              (M.aptHist S e (sourceData (ρ T) ω) X n)) +
        (S.start + S.epochOf (T - 1) * (Fintype.card α *
          (2 * c * (1 + Real.log (S.logEpoch (S.epochOf (T - 1))))))) +
        ∑ u ∈ Finset.Icc 1 (S.epochOf (T - 1)), (J T u (ω, X)).toReal := by
  subst hW
  obtain ⟨C, hC⟩ := ucb_regret hK M θ
  have hD (T : ℕ) := measurable_sourceData (hρ T).measurable
  have hD' (T : ℕ) : Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦
      (sourceData (ρ T) x.1, x.2) := ((hD T).comp measurable_fst).prodMk measurable_snd
  have hJ (T u : ℕ) := (measurable_epochRegret (M := M) (S := S) e θ u).comp (hD' T)
  refine ⟨fun T u x ↦ ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \
      M.aptExploration S e (sourceData (ρ T) x.1) x.2 u, ENNReal.ofReal (gap (M.target θ)
        (M.aptArm S e (sourceData (ρ T) x.1) (M.aptHist S e (sourceData (ρ T) x.1) x.2 n))),
    |C|, abs_nonneg C, by exact hJ, fun T u x ↦ ENNReal.sum_ne_top.2 fun _ _ ↦
      ENNReal.ofReal_ne_top, fun T u hu ↦ ?_,
    fun T ω X c hc ↦ onlineRegret_aptHist_le e hS (sourceData (ρ T) ω) X θ T hc⟩
  have h0 := zero_le_one.trans (S.one_le_logEpoch u)
  have h3 : 3 ≤ S.epochEnd u :=
    S.three_le_start.trans (S.epochEnd_zero.symm.trans_le (S.epochEnd_mono (Nat.zero_le u)))
  have h4 : Real.log (S.epochEnd u) ≤ S.logEpoch u := (Real.log_le_log (Nat.cast_pos.2
    (three_pos.trans_le h3)) (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hev := (measurable_sourceEvidence M (S.level (S.epochHorizon u))
    (S.maxPulls (S.epochHorizon u)) θ).ereal_exp
  have hev1 := lintegral_exp_sourceEvidence_le M hρ (S.one_le_level _ (S.start_le_epochHorizon u))
    (S.maxPulls (S.epochHorizon u)) T θ
  rw [StructuredModel.sourcePrior, sourceLaw, lintegral_map hev (hD T)] at hev1
  rw [lintegral_prod _ (by exact (hJ T u).aemeasurable), Measure.prod_apply
    (by exact hD' T (measurableSet_playsUCB e u)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun ω ↦ lintegral_epochRegret_le e hS (sourceData (ρ T) ω) θ hu
    (by positivity) fun n h1 h2 ↦ (hC e _ n h3 h1 h2).trans (mul_le_mul (le_abs_self C) h4
      (Real.log_natCast_nonneg _) (abs_nonneg C))).trans ?_
  have hev2 := hev.comp (hD T)
  simp only [Function.comp_def] at hev2
  rw [lintegral_add_right _ hev2]
  exact add_le_add le_rfl hev1

/-- [INC-P018, Lemma `lem:epochs` (a)] **`Anytime Plan-Test-Commit` is consistent**: its mean regret
is at most `D (log T)⁴`. -/
lemma anytimePlanTestCommit_consistent (hK : 2 ≤ Fintype.card α) (hS : M.IsSlowSchedule S)
    (hρ : IsSourceStrategy ρ) :
    M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ M.anytimePlanTestCommit S e) := by
  intro θ c hc
  obtain ⟨J, C, hC, hJm, -, hJi, hJ⟩ := exists_epochCosts e hK hS hρ θ rfl
  set K : ℝ := (Fintype.card α : ℝ)
  have hlim : Tendsto (fun T : ℕ ↦ (S.start + 8 * K + 2 * C + 2) * 16 *
      (Real.log T ^ 4 / (T : ℝ) ^ c)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop 4 hc).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h.const_mul ((S.start + 8 * K + 2 * C + 2) * 16)
  refine squeeze_zero' (.of_forall fun T ↦ div_nonneg (integral_nonneg fun x ↦
    onlineRegret_nonneg _ _) (by positivity)) ?_ hlim
  filter_upwards [(tendsto_logEpoch_epochOf_div_log hS).eventually_le_const one_lt_two,
    eventually_ge_atTop 3] with T hT hT3
  rw [← mul_div_assoc]
  gcongr
  have hT1 := Real.one_le_log_natCast_of_three_le hT3
  rw [div_le_iff₀ (by linarith)] at hT
  have hU := cast_le_two_mul_log_logEpoch_sq hS (S.epochOf (T - 1))
  have hL := S.one_le_logEpoch (S.epochOf (T - 1))
  set U := S.epochOf (T - 1)
  set L := S.logEpoch U
  have hl := Real.log_nonneg hL
  have hlL := Real.log_le_self (zero_le_one.trans hL)
  have hR : Measurable fun x : Source ι × (Fin T → α × ℝ) ↦ onlineRegret (M.target θ) x.2 := by
    fun_prop
  have hD : Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦ sourceData (ρ T) x.1 :=
    (measurable_sourceData (hρ T).measurable).comp measurable_fst
  have hF := hD.prodMk ((measurable_aptHist (M := M) (S := S) e T).comp (hD.prodMk measurable_snd))
  rw [priorGame_anytimePlanTestCommit e (fun T ↦ (hρ T).measurable) T θ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ onlineRegret_nonneg _ _)
      hR.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lintegral_map hR.ennreal_ofReal (by exact hF)]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (S.start + U * (K * (2 * L * (1 + Real.log L)))) +
        ∑ u ∈ Finset.Icc 1 U, J T u x) ∂((sourceMeasure (M.source θ)).prod
          (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) := by
        refine lintegral_mono fun x ↦ ?_
        have h := hJ T x.1 x.2 L (zero_le_one.trans hL)
        rw [Finset.filter_false_of_mem fun u hu ↦ (S.logEpoch_mono (Finset.mem_Icc.1 hu).2).not_gt,
          Finset.sum_empty, zero_add] at h
        refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
          (add_le_add le_rfl ?_))
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
        exact Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_toReal_le
    _ ≤ ENNReal.ofReal (S.start + U * (K * (2 * L * (1 + Real.log L)))) +
        U * ENNReal.ofReal (C * L + 1) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun u _ ↦ hJm T u]
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ _ fun u hu ↦ (hJi T u (Finset.mem_Icc.1 hu).1).trans
          ?_).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
        gcongr
        exact (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (S.logEpoch_mono (Finset.mem_Icc.1 hu).2) hC))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (U : ℝ) ≤ 2 * L ^ 2 := hU.trans (by gcongr)
        calc _ ≤ S.start * L ^ 4 + 2 * L ^ 2 * (K * (2 * L * (L + L))) +
              2 * L ^ 2 * (C * L ^ 2 + L ^ 2) := by
              gcongr
              · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hL)
              · nlinarith
              · exact one_le_pow₀ hL
          _ = (S.start + 8 * K + 2 * C + 2) * L ^ 4 := by ring
          _ ≤ (S.start + 8 * K + 2 * C + 2) * (2 * Real.log T) ^ 4 := by gcongr
          _ = _ := by ring

end Late

/-- `(1 + log x)⁵ = o(√x)`. -/
lemma tendsto_one_add_log_pow_div_sqrt :
    Tendsto (fun x : ℝ ↦ (1 + Real.log x) ^ 5 / √x) atTop (𝓝 0) := by
  have h := (((isLittleO_log_rpow_rpow_atTop 5 one_half_pos).tendsto_div_nhds_zero).comp
    (tendsto_id.const_mul_atTop (Real.exp_pos 1))).const_mul √(Real.exp 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 := Real.exp_pos 1
  simp only [Function.comp_apply, id, ← Real.sqrt_eq_rpow, Real.sqrt_mul h1.le,
    Real.log_mul h1.ne' hx.ne', Real.log_exp, Real.rpow_ofNat]
  field_simp

/-- [INC-P018, Lemma `lem:epochs`] Let the sizes be size rules and consider `Anytime
Plan-Test-Commit` with a slow schedule. For `T > T_0` let `u_T` be the epoch that contains the round
`T`, `L = L_{u_T}`, and `E_T` the event that all the epochs `u ≤ u_T` with `L_u ≥ L^{1/4}` are good.
Then `L / log T → 1`, and:
(a) the learner is consistent;
(b) let `θ ∈ Θ_1`, and suppose that there is `u_3` such that UCB1 is not played in a safe epoch
`u ≥ u_3`. Then `R_T ≤ R°_T + Q_T`, where `R°_T` is the regret of the explorations of the epochs
`u ≤ u_T` with `L_u > √L` if `E_T` holds, and `0` otherwise, and `Q_T ≥ 0` satisfies
`E_θ[Q_T] = o(log T)`.

Form: the round `T` of the paper is the round `T - 1` here. In (b), `(ω, X)` are the source point
and the stacks of the arms, with their law under `ℙ_θ`; the hypothesis and the inequality hold at
every point. `R°_T` (`aptLateRegret`) counts the rounds of the explorations before the horizon only,
which gives a smaller `R°_T` than the whole explorations. The expectation of `Q_T` is in
`[0, ∞]`. The claims hold for every order `e` of the arms. That the divergences are continuous and
that `θ ∈ Θ_1` are not used. -/
@[nolint unusedArguments]
theorem late_explorations {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (_hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    Tendsto (fun T : ℕ ↦ S.logEpoch (S.epochOf (T - 1)) / Real.log T) atTop (𝓝 1) ∧
    M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ M.anytimePlanTestCommit S e) ∧
    ∀ θ ∈ M.uniqueOptimal,
      (∃ u₃ : ℕ, ∀ (T : ℕ) (ω : SourceSpace ι) (X : α → ℕ → ℝ) (u : ℕ), 1 ≤ u → u₃ ≤ u →
        M.IsSafeEpoch S θ ω.2 X u → ¬ M.PlaysUCB S e (sourceData (ρ T) ω) X u) →
      ∃ Q : ℕ → SourceSpace ι × (α → ℕ → ℝ) → ℝ≥0, (∀ T, Measurable (Q T)) ∧
        (∀ T : ℕ, S.start < T → ∀ (ω : SourceSpace ι) (X : α → ℕ → ℝ),
          onlineRegret (M.target θ) (M.aptHist S e (sourceData (ρ T) ω) X T) ≤
            M.aptLateRegret S e θ (sourceData (ρ T) ω) ω.2 X T + Q T (ω, X)) ∧
        Tendsto (fun T : ℕ ↦ (∫⁻ p, Q T p ∂((sourceMeasure (M.source θ)).prod
            (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))) /
          ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  classical
  refine ⟨tendsto_logEpoch_epochOf_div_log hS, anytimePlanTestCommit_consistent e hK hS hρ,
    fun θ _ ⟨u₃, h₃⟩ ↦ ?_⟩
  obtain ⟨J, C, hC, hJm, hJt, hJi, hJ⟩ := exists_epochCosts e hK hS hρ θ rfl
  set W := (sourceMeasure (M.source θ)).prod
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
  set K : ℝ := (Fintype.card α : ℝ)
  let U : ℕ → ℕ := fun T ↦ S.epochOf (T - 1)
  let L : ℕ → ℝ := fun T ↦ S.logEpoch (U T)
  have hL (T : ℕ) : 1 ≤ L T := S.one_le_logEpoch _
  have hl (T : ℕ) : 0 ≤ Real.log (L T) := Real.log_nonneg (hL T)
  let b : ℕ → ℝ → ℝ := fun T c ↦ U T * (K * (2 * c * (1 + Real.log (L T))))
  have hb (T : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ b T c := by have := hl T; positivity
  let E : ℕ → Set (SourceSpace ι × (α → ℕ → ℝ)) := fun T ↦ {x | ∃ v ∈ Finset.Icc 1 (U T),
    L T ^ (1 / 4 : ℝ) ≤ S.logEpoch v ∧ ¬ M.IsGoodEpoch S θ x.1.2 x.2 v}
  let I : ℕ → SourceSpace ι × (α → ℕ → ℝ) → ℝ≥0∞ := fun T ↦
    (toMeasurable W (E T)).indicator fun _ ↦ ENNReal.ofReal (b T (L T))
  have hIt (T x) : I T x ≠ ∞ := by dsimp only [I, Set.indicator]; split_ifs <;> simp
  have hIm (T) : Measurable (I T) := measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hSt (T x) : ∑ u ∈ Finset.Icc 1 (U T), J T u x ≠ ∞ := ENNReal.sum_ne_top.2 fun u _ ↦ hJt T u x
  have hSm (T) : Measurable fun x ↦ ∑ u ∈ Finset.Icc 1 (U T), J T u x :=
    Finset.measurable_fun_sum _ fun u _ ↦ hJm T u
  refine ⟨fun T x ↦ (ENNReal.ofReal (S.start + b T √(L T)) + ∑ u ∈ Finset.Icc 1 (U T), J T u x +
    I T x).toNNReal, fun T ↦ ((measurable_const.add (hSm T)).add (hIm T)).ennreal_toNNReal,
    fun T _ ω X ↦ ?_, ?_⟩
  · have hA := hb T (Real.sqrt_nonneg (L T))
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_add (by simp [hSt]) (hIt _ _),
      ENNReal.toReal_add (by simp) (hSt _ _), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_sum fun u _ ↦ hJt T u _]
    dsimp only [StructuredModel.aptLateRegret]
    split_ifs with hE
    · linarith [hJ T ω X _ (Real.sqrt_nonneg (L T)), ENNReal.toReal_nonneg (a := I T (ω, X))]
    · have h1 := hJ T ω X (L T) (zero_le_one.trans (hL T))
      rw [Finset.filter_false_of_mem fun u hu ↦ (S.logEpoch_mono (Finset.mem_Icc.1 hu).2).not_gt,
        Finset.sum_empty, zero_add] at h1
      have h2 : (ω, X) ∈ E T := by simpa [E, and_assoc] using hE
      have h3 : (I T (ω, X)).toReal = b T (L T) := by
        simp [I, subset_toMeasurable _ _ h2, hb T (zero_le_one.trans (hL T))]
      linarith
  -- the mean of `Q T` is at most `D √L (1 + log L)⁵`
  set Λ := S.logEpoch u₃
  have hΛ : 1 ≤ Λ := S.one_le_logEpoch u₃
  have hJ1 (T u : ℕ) (hu : u ∈ Finset.Icc 1 (U T)) :
      ∫⁻ x, J T u x ∂W ≤ ENNReal.ofReal (C * Λ + C * U T + 1) := by
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.1 hu
    have hLu := zero_lt_one.trans_le (S.one_le_logEpoch u)
    refine (hJi T u hu1).trans ?_
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
    gcongr
    rcases lt_or_ge u u₃ with h | h
    · refine (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_left (S.logEpoch_mono h.le) hC
      have : 0 ≤ C * U T := by positivity
      linarith
    · have h1 : W {x | M.PlaysUCB S e (sourceData (ρ T) x.1) x.2 u} ≤
          ENNReal.ofReal (u / √(S.logEpoch u) ^ 2) := by
        refine (measure_mono fun x hx ↦ ?_).trans
          (measure_exists_not_good_le hS θ u (Real.sqrt_pos.2 hLu))
        by_contra hcon
        refine h₃ T x.1 x.2 u hu1 h (fun v hv hLv ↦ ?_) hx
        by_contra hg
        exact hcon ⟨v, Finset.mem_Icc.2 hv, hLv, hg⟩
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), Real.sq_sqrt hLu.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hu2) hC
      have h3 : C * S.logEpoch u * (u / S.logEpoch u) = C * u := by field_simp
      nlinarith
  have hE1 (T : ℕ) : W (E T) ≤ ENNReal.ofReal (U T / √(L T)) := by
    have h0 := zero_lt_one.trans_le (hL T)
    refine (measure_exists_not_good_le hS θ (U T) (Real.rpow_pos_of_pos h0 _)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.sqrt_eq_rpow]
    norm_num
  set D : ℝ := S.start + 12 * K + 2 * (C * Λ) + 4 * C + 2
  have hQ (T : ℕ) : ∫⁻ x, ((ENNReal.ofReal (S.start + b T √(L T)) +
      ∑ u ∈ Finset.Icc 1 (U T), J T u x + I T x).toNNReal : ℝ≥0∞) ∂W ≤
        ENNReal.ofReal (D * (√(L T) * (1 + Real.log (L T)) ^ 5)) := by
    refine (lintegral_mono fun x ↦ ENNReal.coe_toNNReal_le_self).trans ?_
    have hA := hb T (Real.sqrt_nonneg (L T))
    have hB := hb T (zero_le_one.trans (hL T))
    rw [lintegral_add_right _ (hIm T), lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_finsetSum _ fun u _ ↦ hJm T u,
      lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
    refine (add_le_add (add_le_add le_rfl (Finset.sum_le_card_nsmul _ _ _ (hJ1 T)))
      (mul_le_mul_right (hE1 T) _)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs : 1 ≤ √(L T) := Real.one_le_sqrt.2 (hL T)
    have hsq := Real.mul_self_sqrt (zero_le_one.trans (hL T))
    have hU : (U T : ℝ) ≤ 2 * Real.log (L T) ^ 2 := cast_le_two_mul_log_logEpoch_sq hS (U T)
    have hl0 := hl T
    have hBE : b T (L T) * (U T / √(L T)) = U T * U T * (K * (2 * √(L T) *
        (1 + Real.log (L T)))) := by
      dsimp only [b]
      nth_rw 1 [← hsq]
      field_simp
    rw [hBE]
    dsimp only [b]
    set y := 1 + Real.log (L T)
    have hy1 : 1 ≤ y := by linarith
    replace hU : (U T : ℝ) ≤ 2 * y ^ 2 := by nlinarith
    have hp (i : ℕ) (hi : i ≤ 5) : √(L T) * y ^ i ≤ √(L T) * y ^ 5 := by gcongr
    have hp' (i : ℕ) (hi : i ≤ 5) : y ^ i ≤ √(L T) * y ^ 5 :=
      (le_mul_of_one_le_left (by positivity) hs).trans (hp i hi)
    calc _ ≤ S.start + (2 * y ^ 2) * (K * (2 * √(L T) * y)) + (2 * y ^ 2) *
          (C * Λ + C * (2 * y ^ 2) + 1) + (2 * y ^ 2) * (2 * y ^ 2) * (K * (2 * √(L T) * y)) := by
          gcongr
      _ ≤ _ := by
          have h0 := mul_le_mul_of_nonneg_left (hp' 0 (by simp)) (Nat.cast_nonneg (α := ℝ) S.start)
          linear_combination h0 + 4 * K * hp 3 (by simp) +
            (2 * (C * Λ) + 2) * hp' 2 (by simp) + 4 * C * hp' 4 (by simp)
  have hlim : Tendsto (fun T : ℕ ↦ D * ((1 + Real.log (L T)) ^ 5 / √(L T) *
      (L T / Real.log T))) atTop (𝓝 0) := by
    simpa using (((tendsto_one_add_log_pow_div_sqrt.comp ((tendsto_logEpoch hS).comp
      (tendsto_epochOf hS))).mul (tendsto_logEpoch_epochOf_div_log hS)).const_mul D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hT1 := Real.one_le_log_natCast_of_three_le hT
  refine (ENNReal.div_le_div_right (hQ T) _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by linarith)]
  congr 1
  have hs := Real.sqrt_pos.2 (zero_lt_one.trans_le (hL T))
  field_simp
  rw [Real.sq_sqrt (zero_le_one.trans (hL T))]
  ring

end Incognita.P018
