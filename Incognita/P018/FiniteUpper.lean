/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.BadEventCost
public import Incognita.P018.FinitePlan
import Incognita.P018.UCBRegret

/-! # P018, `thm:finite`(ii): finite classes, arbitrary prior data

The difference `|R_T - v_T| / log T` tends to `0` in probability (`eventually_finite_run_le` for the
upper bound, `lower_finite` for the lower bound), and it is at most a constant plus a term that
tends to `0` in mean.

## Main statements

* `eventually_measure_finite_bad_event_le`, `exists_setLIntegral_finiteRegret_le`: the bad event is
  rare and cheap.
* `eventually_finite_run_le`: the regret outside the bad event.
* `finite_upper` [INC-P018, thm:finite(ii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Finite

variable {Θ α ι : Type*} [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}

omit [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [Nonempty α] [MeasurableSingletonClass α]
  [Finite ι] [MeasurableSingletonClass ι] in
/-- (S4) of a slow schedule, for the stacks of the arms alone. -/
lemma measure_compl_goodStacks_target_le (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T)
    (θ : Θ) : Measure.infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
      (goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T))ᶜ ≤
        ENNReal.ofReal (Real.log T ^ 2)⁻¹ := by
  refine le_trans ?_ (hS.measure_compl_good_le T hT θ)
  rw [← one_mul (Measure.infinitePi _ _), ← measure_univ (μ := sourceMeasure (M.source θ)),
    ← Measure.prod_prod]
  exact measure_mono fun x hx h ↦ hx.2 h.2

omit [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [Nonempty α] [MeasurableSingletonClass α]
  [Finite ι] [MeasurableSingletonClass ι] in
/-- [INC-P018, proof of Theorem `thm:finite`, Step 2] The bad event: the stacks of the arms are not
in the good event, or a log-likelihood ratio of the prior data is at most `-log T`. For `T` large
its probability is at most `2 (log T)^{-2}`, whatever the prior data. -/
lemma eventually_measure_finite_bad_event_le [Finite Θ] (hS : M.IsSlowSchedule S) (θ : Θ) :
    ∀ᶠ T : ℕ in atTop, ∀ {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵)
      [∀ ϑ, IsProbabilityMeasure (P ϑ)],
      (P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
        {x | x.2 ∉ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T)
            (S.maxPulls T) ∨
          ∃ ϑ, priorLogRatio (P θ) (P ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)} ≤
        2 * ENNReal.ofReal (Real.log T ^ 2)⁻¹ := by
  cases nonempty_fintype Θ
  have : Nonempty Θ := ⟨θ⟩
  have hlim : Tendsto (fun T : ℕ ↦ (Fintype.card Θ : ℝ) *
      (Real.log T ^ 2 * Real.exp (-Real.log T))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (Fintype.card Θ : ℝ)
  filter_upwards [hlim.eventually_le_const one_pos, eventually_ge_atTop S.start]
    with T h1 hT 𝒵 _ P _
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL := one_le_log_of_start_le hS hT'
  set A := goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)
  have hsub : {x : 𝒵 × (α → ℕ → ℝ) | x.2 ∉ A ∨
      ∃ ϑ, priorLogRatio (P θ) (P ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)} ⊆
      Set.univ ×ˢ Aᶜ ∪
        ⋃ ϑ, {z | priorLogRatio (P θ) (P ϑ) z ≤ ((-Real.log T : ℝ) : EReal)} ×ˢ Set.univ := by
    rintro x (h | ⟨ϑ, h⟩)
    · exact .inl ⟨trivial, h⟩
    · exact .inr (Set.mem_iUnion.2 ⟨ϑ, h, trivial⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  refine add_le_add ?_ ((measure_iUnion_fintype_le _ _).trans ?_)
  · rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_compl_goodStacks_target_le hS hT' θ
  · simp only [Measure.prod_prod, measure_univ, mul_one]
    refine (Finset.sum_le_sum fun ϑ _ ↦ measure_priorLogRatio_le_le (P θ) (P ϑ) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_inv_comm₀ (by positivity) (by positivity)).2 ?_)
    rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div, le_div_iff₀ (by positivity)]
    linarith

/-- [INC-P018, proof of Theorem `thm:finite`, Steps 1 and 2] For `T` large, outside the bad event,
the regret is at most the realised value, up to `ε log T`, and UCB1 is not played. -/
lemma eventually_finite_run_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵)
      [∀ ϑ, IsProbabilityMeasure (P ϑ)], ∀ x : 𝒵 × (α → ℕ → ℝ),
      ¬ (x.2 ∉ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) ∨
          ∃ ϑ, priorLogRatio (P θ) (P ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)) →
      ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S 0 T (mixtureEvidence P x.1) x.2)) ≤
        M.realisedValue θ T (fun ϑ ↦ priorLogRatio (P θ) (P ϑ) x.1) +
          ENNReal.ofReal (ε * Real.log T) ∧
      ¬ M.PTCFallsBack e S 0 T (mixtureEvidence P x.1) x.2 := by
  obtain ⟨T₁, hT₁⟩ := one_plan hK hM hS hθ
  filter_upwards [eventually_exists_finite_plan hK hM hS hθ hε, eventually_ge_atTop T₁]
    with T hplan hT 𝒵 _ P _ x hx
  push Not at hx
  obtain ⟨n, hn, hs, hcost⟩ := hplan (fun ϑ ↦ priorLogRatio (P θ) (P ϑ) x.1)
    (mixtureEvidence P x.1) (fun ϑ ↦ (hx.2 ϑ).le) (neg_log_card_le_mixtureEvidence P x.1)
    fun ϑ h ↦ priorLogRatio_sub_le_mixtureEvidence P x.1 h
  obtain ⟨hc, hR⟩ := hT₁ e T hT 𝒵 P (mixtureEvidence P) (fun ϑ ↦ inferInstance)
    (isPriorEvidence_mixtureEvidence P) 0 ⟨le_rfl, zero_le_one⟩ x.1 x.2 hx.1 n hn hs
  exact ⟨(ENNReal.ofReal_le_ofReal hR).trans hcost, not_ptcFallsBack_of_ptcCommits hc⟩

/-- [INC-P018, proof of Theorem `thm:finite`, Step 2] The regret on an event of probability at most
`2 (log T)^{-2}` that contains the event that UCB1 is played has a bounded mean. -/
lemma exists_setLIntegral_finiteRegret_le (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    (θ : Θ) : ∃ B : ℝ, ∀ T : ℕ, S.start ≤ T → ∀ {𝒵 : Type*} [MeasurableSpace 𝒵]
      (P : Θ → Measure 𝒵) [∀ ϑ, IsProbabilityMeasure (P ϑ)] (F : Set (𝒵 × (α → ℕ → ℝ))),
      MeasurableSet F → (∀ x, M.PTCFallsBack e S 0 T (mixtureEvidence P x.1) x.2 → x ∈ F) →
      (P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) F ≤
        2 * ENNReal.ofReal (Real.log T ^ 2)⁻¹ →
      ∫⁻ x in F, ENNReal.ofReal
          (onlineRegret (M.target θ) (M.ptcHist e S 0 T (mixtureEvidence P x.1) x.2))
        ∂((P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) ≤
          ENNReal.ofReal B := by
  classical
  obtain ⟨C, hC⟩ := ucb_regret hK M θ
  refine ⟨2 * (2 * Fintype.card α + |C| + 1), fun T hT 𝒵 _ P _ F hF hUF hFm ↦ ?_⟩
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hG := isPriorEvidence_mixtureEvidence P
  have hR : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦
      onlineRegret (M.target θ) (M.ptcHist e S 0 T (mixtureEvidence P x.1) x.2) :=
    (measurable_onlineRegret _ _).comp (measurable_ptcHist e 0 hG)
  have h1 := setIntegral_ptcRegret_le hK hM e hT hG (θ := θ) ⟨le_rfl, zero_le_one⟩
    (fun k hk ↦ hk.le) hC rfl hF hUF
  set W := (P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
  have hp : W.real F / 2 ≤ (Real.log T ^ 2)⁻¹ := by
    have : W.real F ≤ 2 * (Real.log T ^ 2)⁻¹ := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hFm.trans_eq ?_)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    linarith
  have h2 := cost_mul_le hS hT' C (div_nonneg measureReal_nonneg zero_le_two) hp
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (Integrable.of_bound (C := T) hR.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).integrableOn
    rw [Real.norm_of_nonneg (onlineRegret_nonneg _ _)]
    exact onlineRegret_le_natCast θ _
  · exact ae_of_all _ fun x ↦ onlineRegret_nonneg _ _

end Finite

/-- [INC-P018, Theorem `thm:finite`(ii)] Let `Θ` be finite and `(Z_T)` arbitrary prior data. Then
`𝔾_T(ϑ) = log (|Θ|⁻¹ ∑_{ϑ'} (dP^T_{ϑ'}/dP^T_ϑ)(Z_T))` is a prior evidence. With it, the learner
`Plan-Test-Commit` does not depend on `θ`, is consistent, and satisfies
`E_θ|R_T - v_T(Z_T)| / log T → 0` for every `θ ∈ Θ_1`. The integrability comes from
`v_T ≤ H_θ (log T + ∑_ϑ e^{-λ_T(ϑ)})`, where the paper uses second moments. -/
theorem finite_upper {Θ α ι : Type*} [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] :
    (∀ T, IsPriorEvidence (P T) (mixtureEvidence (P T))) ∧
    M.IsConsistentLearner P (M.planTestCommit e S 0 fun T ↦ mixtureEvidence (P T)) ∧
    ∀ θ ∈ M.uniqueOptimal, ∀ v : (T : ℕ) → 𝒵 T → ℝ≥0∞,
      (∀ T z, v T z = M.realisedValue θ T fun ϑ ↦ priorLogRatio (P T θ) (P T ϑ) z) →
      Tendsto (fun T : ℕ ↦
        (∫⁻ x, ((ENNReal.ofReal (onlineRegret (M.target θ) x.2) - v T x.1) +
            (v T x.1 - ENNReal.ofReal (onlineRegret (M.target θ) x.2)))
          ∂(priorGame (P T θ) (M.target θ)
            (M.planTestCommit e S 0 (fun T ↦ mixtureEvidence (P T)) T) T)) /
          ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  have hG : ∀ T, IsPriorEvidence (P T) (mixtureEvidence (P T)) := fun T ↦
    isPriorEvidence_mixtureEvidence (P T)
  have hcons : M.IsConsistentLearner P
      (M.planTestCommit e S 0 fun T ↦ mixtureEvidence (P T)) := by
    refine ptc_consistent hK hM S e ?_ (fun T _ ↦ hG T) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      tendsto_const_nhds
    filter_upwards [eventually_ge_atTop S.start] with T hT
    exact width_le_log hS (by exact_mod_cast hT)
  refine ⟨hG, hcons, fun θ hθ v hv ↦ ?_⟩
  have hlog : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (Real.log T)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_nhds_top.2
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiv {c : ℝ≥0∞} (hc : c ≠ ∞) :
      Tendsto (fun T : ℕ ↦ c / ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div tendsto_const_nhds (.inr ENNReal.top_ne_zero) hlog (.inr hc)
  -- the run on the prior data and the stacks
  let W : (T : ℕ) → Measure (𝒵 T × (α → ℕ → ℝ)) := fun T ↦
    (P T θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
  let R : (T : ℕ) → 𝒵 T × (α → ℕ → ℝ) → ℝ≥0∞ := fun T x ↦ ENNReal.ofReal
    (onlineRegret (M.target θ) (M.ptcHist e S 0 T (mixtureEvidence (P T) x.1) x.2))
  let F : (T : ℕ) → Set (𝒵 T × (α → ℕ → ℝ)) := fun T ↦ toMeasurable (W T)
    {x | x.2 ∉ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) ∨
      ∃ ϑ, priorLogRatio (P T θ) (P T ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)}
  let D : (T : ℕ) → 𝒵 T × (α → ℕ → ℝ) → ℝ≥0∞ := fun T x ↦
    ∑ ϑ, EReal.exp (-priorLogRatio (P T θ) (P T ϑ) x.1)
  have hFm : ∀ T, MeasurableSet (F T) := fun T ↦ measurableSet_toMeasurable _ _
  have hFle : ∀ᶠ T in atTop, W T (F T) ≤ 2 * ENNReal.ofReal (Real.log T ^ 2)⁻¹ := by
    filter_upwards [eventually_measure_finite_bad_event_le hS θ] with T hT
    exact (measure_toMeasurable _).trans_le (hT (P T))
  have hF0 : Tendsto (fun T ↦ W T (F T)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ ↦ zero_le) hFle
    have h := ENNReal.tendsto_ofReal ((tendsto_pow_atTop two_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.ofNat_ne_top)
  have hrun {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop, ∀ x ∉ F T,
      R T x ≤ v T x.1 + ENNReal.ofReal (ε * Real.log T) ∧
        ¬ M.PTCFallsBack e S 0 T (mixtureEvidence (P T) x.1) x.2 := by
    filter_upwards [eventually_finite_run_le hK hM hS e hθ hε] with T hT x hx
    rw [hv]
    exact hT (P T) x fun h ↦ hx (subset_toMeasurable _ _ h)
  obtain ⟨H, hHdef⟩ : ∃ H, H = ENNReal.ofReal
      ((∑ k, gap (M.target θ) k) / (2 * minGap (M.target θ) ^ 2)) := ⟨_, rfl⟩
  have hH : H ≠ ∞ := hHdef ▸ ENNReal.ofReal_ne_top
  have hvle : ∀ T x, v T x.1 ≤ H * (ENNReal.ofReal (Real.log T) + D T x) := fun T x ↦ by
    rw [hv, hHdef]
    exact realisedValue_le_mul_add_sum_exp hK hM hθ _
  -- it is enough to bound the mean on the stacks
  have key : Tendsto (fun T : ℕ ↦ ∫⁻ x, ((R T x - v T x.1) + (v T x.1 - R T x)) /
      ENNReal.ofReal (Real.log T) ∂(W T)) atTop (𝓝 0) := by
    refine tendsto_lintegral_of_tendsto_measure (H := 1 + H)
      (D := fun T x ↦ (H * D T x + (F T).indicator (R T) x) / ENNReal.ofReal (Real.log T))
      (by finiteness) ?_ ?_ fun ε hε ↦ ?_
    · filter_upwards [hrun one_pos, eventually_ge_atTop 3] with T hT h3 x
      have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hL0 : ENNReal.ofReal (Real.log T) ≠ 0 := by simpa using hL
      rw [ENNReal.div_le_iff hL0 ENNReal.ofReal_ne_top, add_mul,
        ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top]
      have h1 : R T x - v T x.1 ≤ ENNReal.ofReal (Real.log T) + (F T).indicator (R T) x := by
        by_cases hx : x ∈ F T
        · rw [Set.indicator_of_mem hx]
          exact tsub_le_self.trans le_add_self
        · have := (hT x hx).1
          rw [one_mul] at this
          exact (tsub_le_iff_left.2 this).trans le_self_add
      calc _ ≤ (ENNReal.ofReal (Real.log T) + (F T).indicator (R T) x) +
            H * (ENNReal.ofReal (Real.log T) + D T x) :=
            add_le_add h1 (tsub_le_self.trans (hvle T x))
        _ = _ := by ring
    · obtain ⟨B, hB⟩ := exists_setLIntegral_finiteRegret_le hK hM hS e θ
      have hDm (T : ℕ) : Measurable (D T) :=
        (measurable_sum_exp_neg (P T) θ).comp measurable_fst
      have hDle (T : ℕ) : ∫⁻ x, D T x ∂(W T) ≤ Fintype.card Θ :=
        (measurePreserving_fst.lintegral_comp (measurable_sum_exp_neg (P T) θ)).trans_le
          (lintegral_sum_exp_neg_le (P T) θ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hdiv (c := H * Fintype.card Θ + ENNReal.ofReal B) (by finiteness))
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hFle, hrun one_pos, eventually_ge_atTop S.start,
        eventually_ge_atTop 3] with T hT hT' hST h3
      have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (by simpa using hL),
        lintegral_add_left ((hDm T).const_mul _), lintegral_const_mul _ (hDm T),
        lintegral_indicator (hFm T)]
      gcongr
      · exact hDle T
      · exact hB T hST (P T) (F T) (hFm T) (fun x hx ↦ by_contra fun h ↦ (hT' x h).2 hx) hT
    · have hlow := hF0.add (lower_finite hK hM hθ hcons hε)
      rw [add_zero] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlow
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hrun hε, eventually_ge_atTop 3] with T hT h3
      have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hL0 : ENNReal.ofReal (Real.log T) ≠ 0 := by simpa using hL
      rw [priorGame_planTestCommit e 0 (G := fun T ↦ mixtureEvidence (P T)) (hG T) θ]
      refine (measure_mono fun x hx ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add_right
        (Measure.le_map_apply (measurable_fst.prodMk
          (measurable_ptcHist e (0 : ℝ) (hG T))).aemeasurable _) _))
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      have h1 := (hT x hcon.1).1
      have h2 : v T x.1 ≤ R T x + ENNReal.ofReal (ε * Real.log T) := by
        rw [hv]
        exact not_lt.1 hcon.2
      refine (Set.mem_ofPred.1 hx).not_ge ?_
      rw [ENNReal.div_le_iff hL0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hε.le]
      rcases le_total (R T x) (v T x.1) with h | h
      · rw [tsub_eq_zero_of_le h, zero_add]
        exact tsub_le_iff_left.2 h2
      · rw [tsub_eq_zero_of_le h, add_zero]
        exact tsub_le_iff_left.2 h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 3] with T h3
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by simpa using hL),
    priorGame_planTestCommit e 0 (G := fun T ↦ mixtureEvidence (P T)) (hG T) θ]
  gcongr
  exact lintegral_map_le _ (measurable_fst.prodMk
    (measurable_ptcHist e (0 : ℝ) (hG T))).aemeasurable

end Incognita.P018
