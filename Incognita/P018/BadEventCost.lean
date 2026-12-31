/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.OneTolerance
public import Incognita.P018.SourceRun
import Incognita.P018.UCBRegret

/-! # P018: the cost of the bad events of `Plan-Test-Commit`

The estimate of the proofs of [INC-P018, thm:main(ii) and thm:pointwise], for any bad event of
probability at most `(log T)^{-2}`.

## Main statements

* `lintegral_posPart_le_of_bad`, `tendsto_lintegral_abs`: the two general estimates.
* `tendsto_lintegral_posPart`: the bad events cost `o(log T)`.
* `eventually_exists_bad_event`: the bad event of `lem:tolerance`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- [INC-P018, proof of Theorem `thm:main`, claim (ii)] **The cost of a bad event.** If
`0 ≤ R ≤ B`, and `R ≤ (v + δ) L` outside the event `F`, then `(R / L - v)_+` is at most `δ` in mean,
up to `∫_F R / L`. The function `v` is not assumed to be measurable. -/
lemma lintegral_posPart_le_of_bad {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω}
    [IsProbabilityMeasure W] {R : Ω → ℝ} (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {B : ℝ}
    (hRB : ∀ x, R x ≤ B) {v : Ω → ℝ≥0∞} (hv : ∀ x, v x ≠ ∞) {δ L A : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L)
    {F : Set Ω} (hF : MeasurableSet F) (hA : ∫ x in F, R x ∂W ≤ A)
    (h : ∀ x ∉ F, ENNReal.ofReal (R x) ≤ (v x + ENNReal.ofReal δ) * ENNReal.ofReal L) :
    ∫⁻ x, ENNReal.ofReal (R x / L - (v x).toReal) ∂W ≤ ENNReal.ofReal (δ + A / L) := by
  have hA0 : 0 ≤ A := (integral_nonneg hR0).trans hA
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal δ + F.indicator (fun x ↦ ENNReal.ofReal (R x / L)) x) ∂W := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans le_add_self
        · rw [Set.indicator_of_notMem hx, add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := h x hx
          rw [← ENNReal.ofReal_toReal (hv x), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ,
            ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
            ← div_le_iff₀ hL] at h
          linarith
    _ = ENNReal.ofReal δ + ENNReal.ofReal ((∫ x in F, R x ∂W) / L) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator hF, ← integral_div, ofReal_integral_eq_lintegral_ofReal]
        · refine ((Integrable.of_bound (C := B) hR.aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)).div_const _).integrableOn
          rw [Real.norm_of_nonneg (hR0 x)]
          exact hRB x
        · exact ae_of_all _ fun x ↦ div_nonneg (hR0 x) hL.le
    _ ≤ _ := by
        rw [ENNReal.ofReal_add hδ (div_nonneg hA0 hL.le)]
        gcongr

/-- [INC-P018, proof of Theorem `thm:main`, claim (iii)] If the positive part of `Y_T` tends to `0`
in mean, if `Y_T ≥ -H`, and if `Y_T ≥ -ε` with probability tending to `1` for every `ε > 0`, then
`Y_T → 0` in mean. No measurability is assumed. -/
lemma tendsto_lintegral_abs {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {W : ∀ T, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (W T)] {Y : ∀ T, Ω T → ℝ} {H : ℝ} (hH : ∀ T x, -H ≤ Y T x)
    (hpos : Tendsto (fun T ↦ ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T)) atTop (𝓝 0))
    (hneg : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ W T {x | Y T x < -ε}) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫⁻ x, ENNReal.ofReal |Y T x| ∂(W T)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hr0' : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hlim : Tendsto (fun T ↦ ∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T) +
      ENNReal.ofReal H * W T {x | Y T x < -r}) atTop (𝓝 0) := by
    simpa using hpos.add (ENNReal.Tendsto.const_mul (hneg r hr0') (.inr ENNReal.ofReal_ne_top))
  have hrη : 0 < η - r := tsub_pos_of_lt hr
  filter_upwards [hlim.eventually_le_const hrη] with T hT
  set s := toMeasurable (W T) {x | Y T x < -r} with hs
  have hsm : MeasurableSet s := measurableSet_toMeasurable _ _
  have hm : Measurable fun x ↦ ENNReal.ofReal r + s.indicator (fun _ ↦ ENNReal.ofReal H) x :=
    (measurable_const.indicator hsm).const_add _
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Y T x) +
        (ENNReal.ofReal r + s.indicator (fun _ ↦ ENNReal.ofReal H) x)) ∂(W T) := by
        refine lintegral_mono fun x ↦ ?_
        rcases le_total 0 (Y T x) with h0 | h0
        · rw [abs_of_nonneg h0]; exact le_self_add
        rw [abs_of_nonpos h0]
        refine le_trans ?_ le_add_self
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          exact (ENNReal.ofReal_le_ofReal (neg_le.1 (hH T x))).trans le_add_self
        · have h1 : -(r : ℝ) ≤ Y T x := not_lt.1 fun h ↦ hx (subset_toMeasurable _ _ h)
          exact (ENNReal.ofReal_le_ofReal (neg_le.1 h1)).trans le_self_add
    _ = (∫⁻ x, ENNReal.ofReal (Y T x) ∂(W T) + ENNReal.ofReal H * W T {x | Y T x < -r}) + r := by
        rw [lintegral_add_right _ hm,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hsm, hs, measure_toMeasurable, ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ (η - r) + r := by gcongr
    _ = η := tsub_add_cancel_of_le hr.le

section Source

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}

omit [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Nonempty α] [MeasurableSingletonClass α]
  [Fintype ι] [MeasurableSingletonClass ι] in
/-- For a slow schedule, `w_T ≤ log T`. -/
lemma width_le_log (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) :
    S.width T ≤ Real.log T := by
  have hL := one_le_log_of_start_le hS hT
  exact (hS.width_le_log_log T hT).trans
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (by linarith))

omit [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Nonempty α] [MeasurableSingletonClass α]
  [Fintype ι] [MeasurableSingletonClass ι] in
/-- [INC-P018, proof of Theorem `thm:main`, claim (ii)] For a slow schedule, the cost of `lem:risk`
of an event of probability `p ≤ (log T)^{-2}` is bounded. -/
lemma cost_mul_le (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) (C : ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ (Real.log T ^ 2)⁻¹) :
    (Fintype.card α * S.maxPulls T + C * Real.log T) * p + 1 ≤
      2 * Fintype.card α + |C| + 1 := by
  have hL := one_le_log_of_start_le hS hT
  have hm : (S.maxPulls T : ℝ) ≤ 2 * Real.log T ^ 2 := by
    have := hS.maxPulls_le T hT
    nlinarith [width_le_log hS hT]
  have h1 : Fintype.card α * S.maxPulls T + C * Real.log T ≤
      (2 * Fintype.card α + |C|) * Real.log T ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
    have h3 : C * Real.log T ≤ |C| * Real.log T ^ 2 :=
      mul_le_mul (le_abs_self C) (by nlinarith) (zero_le_one.trans hL) (abs_nonneg C)
    linarith
  have h4 := mul_le_mul h1 hp hp0 (by positivity)
  rw [mul_assoc (_ + _), mul_inv_cancel₀ (by positivity), mul_one] at h4
  linarith

/-- [INC-P018, proof of Theorem `thm:main`, claim (ii)] **The bad events cost `o(log T)`.** Let the
schedule be slow and `g_T → 0`. If for every `ε > 0` and `T` large there is an event `F` of
probability at most `(log T)^{-2}` outside which the learner does not play UCB1 and
`R_T ≤ (V_T + ε) log T`, then the positive part of `R_T / log T - V_T` tends to `0` in mean. Neither
`F` nor `V_T` is assumed to be measurable. -/
lemma tendsto_lintegral_posPart (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    (e : Fin (Fintype.card α) ≃ α) {g : ℕ → ℝ}
    (hg : ∀ T, g T ∈ Set.Icc (0 : ℝ) 1) (hg0 : Tendsto g atTop (𝓝 0)) (θ : Θ)
    {V : ℕ → Source ι → ℝ≥0∞} (hV : ∀ T s, V T s ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∃ F : Set (SourceSpace ι × (α → ℕ → ℝ)),
      ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) F ≤
          ENNReal.ofReal (Real.log T ^ 2)⁻¹ ∧
      ∀ x ∉ F, ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S (g T) T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2)) ≤
          (V T (sourceData (ρ T) x.1) + ENNReal.ofReal ε) * ENNReal.ofReal (Real.log T) ∧
        ¬ M.PTCFallsBack e S (g T) T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2) :
    Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T - (V T x.1).toReal)
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := ucb_regret hK M θ
  have hgap : ∀ᶠ T in atTop, ∀ k, 0 < gap (M.target θ) k → g T ≤ gap (M.target θ) k :=
    eventually_all.2 fun k ↦ by
      by_cases h : 0 < gap (M.target θ) k
      · filter_upwards [hg0.eventually_le_const h] with T hT _ using hT
      · exact .of_forall fun T h' ↦ (h h').elim
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr2 : 0 < (r : ℝ) / 2 := half_pos (by exact_mod_cast hr0)
  have hlim : Tendsto (fun T : ℕ ↦ (2 * Fintype.card α + |C| + 1) / Real.log T) atTop (𝓝 0) :=
    hlog.const_div_atTop _
  filter_upwards [h (r / 2) hr2, hgap, eventually_ge_atTop S.start,
    hlim.eventually_le_const hr2] with T ⟨F, hFm, hF⟩ hgT hT hDT
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL := one_le_log_of_start_le hS hT'
  set W := (sourceMeasure (M.source θ)).prod
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) with hW
  have hR := measurable_sourceRegret (S := S) hK hM hρ e (g T) hT θ
  have hF' := measurableSet_toMeasurable W F
  have hbad := setIntegral_sourceRegret_le hK hM hρ e (hg T) hT hgT hC hW hF' fun x hx ↦
    subset_toMeasurable W F (by_contra fun h ↦ (hF x h).2 hx)
  have hp : W.real (toMeasurable W F) ≤ (Real.log T ^ 2)⁻¹ := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hFm
  rw [priorGame_sourcePlanTestCommit hK hM hρ e g hT θ, ← hW]
  have hrun := measurable_sourceRun (S := S) hK hM hρ e (g T) hT
  refine (lintegral_map_le _ hrun.aemeasurable).trans ((lintegral_posPart_le_of_bad hR
    (fun x ↦ onlineRegret_nonneg _ _) (fun x ↦ onlineRegret_le_natCast θ _)
    (fun x ↦ hV T (sourceData (ρ T) x.1)) hr2.le (zero_lt_one.trans_le hL) hF'
    (hbad.trans (cost_mul_le hS hT' C measureReal_nonneg hp))
    fun x hx ↦ (hF x fun h ↦ hx (subset_toMeasurable W F h)).1).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal] at hr
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hr.le

/-- [INC-P018, Lemma `lem:tolerance` and (S4)] With a constant tolerance `g`, the complement of the
good event has the properties that `tendsto_lintegral_posPart` asks for. -/
lemma eventually_exists_bad_event (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    (e : Fin (Fintype.card α) ≃ α) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {g ε : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∃ F : Set (SourceSpace ι × (α → ℕ → ℝ)),
      ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) F ≤
          ENNReal.ofReal (Real.log T ^ 2)⁻¹ ∧
      ∀ x ∉ F, ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2)) ≤
          (M.toleranceValue θ g (sizeRatio T (sourceData (ρ T) x.1)) + ENNReal.ofReal ε) *
            ENNReal.ofReal (Real.log T) ∧
        ¬ M.PTCFallsBack e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2 := by
  obtain ⟨T₁, hT₁⟩ := one_tolerance hK hM hS hθ hg (half_pos hε)
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop S.start] with T h1 hT
  refine ⟨_, hS.measure_compl_good_le T (by exact_mod_cast hT) θ, fun x hx ↦ ?_⟩
  rw [Set.notMem_compl_iff] at hx
  obtain ⟨h, hc⟩ := hT₁ e ρ hρ T h1 x.1 hx.1 x.2 hx.2
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  exact ⟨h, not_ptcFallsBack_of_ptcCommits hc⟩

/-- [INC-P018, Lemma `lem:risk`, last claim] for source data and a slow schedule. -/
lemma isConsistentLearner_sourcePlanTestCommit (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hS : M.IsSlowSchedule S)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    (e : Fin (Fintype.card α) ≃ α) {g : ℕ → ℝ} (hg : ∀ T, g T ∈ Set.Icc (0 : ℝ) 1)
    (hg0 : Tendsto g atTop (𝓝 0)) :
    M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) := by
  refine ptc_consistent hK hM S e ?_ (fun T hT ↦ source_prior_evidence hK hM hρ S hT) hg hg0
  filter_upwards [eventually_ge_atTop S.start] with T hT
  exact width_le_log hS (by exact_mod_cast hT)

end Source

end Incognita.P018
