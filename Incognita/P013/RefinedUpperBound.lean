/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.RoundedDecomposition

/-! # P013: the upper bounds for the rounded learners

`refined_upper_bound` [INC-P013, Theorem `thm:refined`(i), (ii); Theorem `thm:fast`(i), (ii)]: for
all random source sizes, the rounded learners pull a suboptimal arm `a` at most
`log T / 𝒦_inf(ν_a, μ⋆)` and at most `E[D_a(N'_a(T) / log T)] log T` times, to first order.

Both parts start from `exists_pulls_div_log_le`. Part (i) (`limsup_pulls_div_log_le_inv`) uses Lemma
`lem:sub-sched`(a) and the lower semicontinuity of `𝒦_inf` in the level. Part (ii) uses Lemma
`lem:sub-sched`(b) when `μ⋆ < 1`; when `μ⋆ = 1`, `𝒦_inf(ν_a, 1) = ∞` (`kInfUpper_one_eq_top`) and
part (i) gives `E N_a(T) = o(log T)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- A law of mean less than `1` has `𝒦_inf(P, 1) = ∞`: the only law on `[0, 1]` of mean at least `1`
is the Dirac mass at `1` (`Incognita.BatchedBandits.integral_id_lt_one_of_klDiv_ne_top`). -/
lemma kInfUpper_one_eq_top {P : ProbabilityMeasure ℝ} (hP1 : (P : Measure ℝ)[id] < 1) :
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P 1 =
      ∞ := by
  refine top_le_iff.1 (le_kInfUpper_iff.2 fun Q hQ hQ1 ↦ top_le_iff.2 ?_)
  by_contra h
  exact hQ1.not_gt (BatchedBandits.integral_id_lt_one_of_klDiv_ne_top
    ⟨inferInstance, mem_unitIntervalLaws_iff.1 hQ⟩ h hP1)

section

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {ν ν' : Kernel α ℝ} {i a : α} {M : ℕ → ℕ} {δ : ℕ → ℝ}
  {N' : ℕ → SourceSpace α → α → ℕ}

/-- [INC-P013, Theorem `thm:refined`(i); Theorem `thm:fast`(i)] The rounded learners pull a
suboptimal arm at most `(1 / 𝒦_inf(ν_a, μ⋆) + o(1)) log T` times in expectation. -/
lemma limsup_pulls_div_log_le_inv (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hi : (ν i)[id] = bestMean ν) (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    (hM : IsRoundedSchedule M δ) (hN' : ∀ T, Measurable (N' T)) (ha : (ν a)[id] < bestMean ν)
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) :
    limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T)) atTop ≤
    (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P
      (bestMean ν))⁻¹ := by
  classical
  have := hν.1
  have := hν'.1
  have hPmem : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (by rw [hP]; exact hν.2 a)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  -- the level `μ⋆ - ε`, with `1/b < 𝒦_ε`
  obtain ⟨ϱ, hϱ, hlsc⟩ := (programme_lsc h𝓕 one_pos zero_le_one rfl).2.2.2.2 P hPmem (bestMean ν)
    b⁻¹ (ENNReal.inv_lt_iff_inv_lt.1 hb)
  have hm0 : 0 < min ϱ (min 1 (bestMean ν - (ν a)[id])) :=
    lt_min hϱ (lt_min one_pos (sub_pos.2 ha))
  have hm1 := min_le_left ϱ (min 1 (bestMean ν - (ν a)[id]))
  have hm2 := (min_le_right ϱ (min 1 (bestMean ν - (ν a)[id]))).trans (min_le_left _ _)
  have hm3 := (min_le_right ϱ (min 1 (bestMean ν - (ν a)[id]))).trans (min_le_right _ _)
  set ε := min ϱ (min 1 (bestMean ν - (ν a)[id])) / 2 with hεdef
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨half_pos hm0, by linarith⟩
  have hεa : ε < bestMean ν - (ν a)[id] := by linarith
  have hbK := hlsc P hPmem (bestMean ν - ε)
    ((unitIpm_self unitW1Class (P : Measure ℝ)).trans_le hϱ.le)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε.1]; linarith)
  obtain ⟨hpath, hK0, hKtop, hsub⟩ :=
    suboptimal_arm_count hK h𝓕 hL hν hν' hi hid hM ha hε hεa hP rfl
  set Kε := kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
    (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν - ε)
  -- `ξ > 0` with `1/b ≤ 𝒦_ε - ξ`
  obtain ⟨y, hby, hyK⟩ := exists_between hbK
  have hy0 : y ≠ 0 := (bot_le.trans_lt hby).ne'
  have hξtop : Kε - y ≠ ∞ := (tsub_le_self.trans_lt hKtop).ne
  have hξ : ENNReal.ofReal (Kε - y).toReal = Kε - y := ENNReal.ofReal_toReal hξtop
  obtain ⟨r, -, T₁, hT₁⟩ := hsub (Kε - y).toReal
    (ENNReal.toReal_pos (tsub_pos_of_lt hyK).ne' hξtop) (by
      rw [hξ]; exact ENNReal.sub_lt_self hKtop.ne hK0.ne' hy0)
  rw [hξ, ENNReal.sub_sub_cancel hKtop.ne hyK.le] at hT₁
  obtain ⟨u, hu, hle⟩ := exists_pulls_div_log_le hK h𝓕 hL hν hν' hi hid hM hN' ha hε hεa
  -- `E 𝓑_T ≤ E 𝓑⁰_T`
  have hB (T : ℕ) : ∫⁻ w, ∫⁻ x, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) ≤
      ∫⁻ w, ∫⁻ ω, (gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) (fun j ↦ ω.2 j a) : ℝ≥0∞)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ∂(seedMeasure α) := by
    refine lintegral_mono fun w ↦ ?_
    have hm := measurable_highPullCount 𝓕 L M δ w a (bestMean ν - ε) T
    rw [lintegral_gameMeasure_eq (hN' T) ν' ν _ T hm]
    refine (lintegral_mono fun ω ↦ ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    obtain ⟨alg, halg⟩ := exists_algorithm_section (seededTransfer 𝓕 L M δ w) (sourceData (N' T) ω)
    rw [lintegral_onlineKernel_eq_arrayMeasure halg T (f := fun h ↦ (highPullCount 𝓕 L M δ w a
      (bestMean ν - ε) (sourceData (N' T) ω, h) : ℝ≥0∞)) (hm.comp measurable_prodMk_left)]
    exact lintegral_mono_ae ((hpath T w _ alg halg).mono fun ω' h ↦ Nat.cast_le.2 h)
  -- the bound of `E 𝓑⁰_T / log T` tends to `1/y`
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun T : ℕ ↦ u T + (ENNReal.ofReal (δ T / Real.log T) / y +
      ENNReal.ofReal (128 / r ^ 3 / Real.log T))) atTop (𝓝 y⁻¹) := by
    have h1 := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (tendsto_rate_div_log hM))
      (b := y) (.inr hy0)
    have h2 := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := 128 / r ^ 3).div_atTop hlog)
    simpa using hu.add (h1.add h2)
  refine ((limsup_le_limsup ?_).trans hlim.limsup_eq.le).trans (ENNReal.inv_le_iff_inv_le.1 hby.le)
  filter_upwards [eventually_ge_atTop T₁, hlog.eventually_gt_atTop 0] with T hT hΛ
  refine (hle T).trans (add_le_add le_rfl ((ENNReal.div_le_div_right ((hB T).trans (hT₁ T hT))
    _).trans_eq ?_))
  rw [ENNReal.add_div, ENNReal.ofReal_div_of_pos hΛ, ENNReal.ofReal_div_of_pos hΛ,
    ENNReal.div_right_comm]

/-- [INC-P013, Theorem `thm:refined`(ii); Theorem `thm:fast`(ii)] For every `ε > 0`, eventually
`E N_a(T) / log T ≤ E[D_a(N'_a(T) / log T)] + ε`. -/
lemma eventually_pulls_div_log_le (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hi : (ν i)[id] = bestMean ν) (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    (hM : IsRoundedSchedule M δ) (hN' : ∀ T, Measurable (N' T)) (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T) ≤
      ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
        ∂(sourceMeasure ν') + ENNReal.ofReal ε := by
  have := hν.1
  rcases (hi ▸ (mean_mem_Icc hν i).2 : bestMean ν ≤ 1).eq_or_lt with hμ | hμ
  · -- `μ⋆ = 1`: the pulls are `o(log T)`
    have h := limsup_pulls_div_log_le_inv hK h𝓕 hL hν hν' hi hid hM hN' ha
      (P := ⟨ν a, inferInstance⟩) rfl
    rw [hμ, kInfUpper_one_eq_top (P := ⟨ν a, inferInstance⟩) (hμ ▸ ha), ENNReal.inv_top] at h
    filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt (ENNReal.ofReal_pos.2 hε))] with T hT
    exact hT.le.trans le_add_self
  obtain ⟨ε₀, hε₀, hsub⟩ := suboptimal_arm_constant hK h𝓕 hL hν hν' hi hid hM ha hμ
    (γ := ε / 8) (by positivity)
  have hε₀' : ε₀ / 2 ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩
  obtain ⟨u, hu, hle⟩ := exists_pulls_div_log_le hK h𝓕 hL hν hν' hi hid hM hN' ha (ε := ε₀ / 2)
    ⟨hε₀'.1, (hε₀'.2.trans (hε₀.2.trans_le (min_le_left _ _))).le⟩
      (hε₀'.2.trans (hε₀.2.trans_le (min_le_right _ _)))
  filter_upwards [hsub _ hε₀' N' hN' (ε / 4) (by positivity),
    hu.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
    with T hT huT hΛ
  simp only [Function.comp_apply] at hΛ
  have hΛ' : ENNReal.ofReal (Real.log T) ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
  refine (hle T).trans ((add_le_add huT.le (ENNReal.div_le_div_right hT _)).trans_eq ?_)
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hΛ' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos hΛ, mul_div_cancel_right₀ _ hΛ.ne', add_left_comm,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

omit [Fintype α] [Nonempty α] [MeasurableSingletonClass α] in
/-- [INC-P013, Theorem `thm:refined`(ii); Theorem `thm:fast`(ii)] If `μ⋆ < 1` and
`N'_a(T) / log T → c` in probability, then `limsup E[D_a(N'_a(T) / log T)] ≤ D_a(c)`: `D_a` is
continuous and nonincreasing on `[0, ∞)`. -/
lemma eventually_lintegral_unitArmConstant_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : ∀ k, 0 < L k)
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (hN' : ∀ T, Measurable (N' T))
    (ha : (ν a)[id] < bestMean ν) (hμ : bestMean ν < 1) {c : ℝ} (hc : 0 ≤ c)
    (hlim : TendstoInMeasure (sourceMeasure ν') (fun (T : ℕ) ω ↦ (N' T ω a : ℝ) / Real.log T)
      atTop fun _ ↦ c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
        ((N' T ω a : ℝ) / Real.log T)) ∂(sourceMeasure ν') ≤
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) + ENNReal.ofReal η := by
  have := hν.1
  have := hν'.1
  set D : ℝ → ℝ := unitArmConstant 𝓕 L ν ν' a
  have hD0 (x : ℝ) : 0 ≤ D x := Real.sInf_nonneg fun y hy ↦ hy.1.le
  obtain ⟨hcont, hanti⟩ := constant_continuous h𝓕 (hL a) (P := ⟨ν a, inferInstance⟩)
    (P' := ⟨ν' a, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hν.2 a))
    (mem_unitIntervalLaws_iff.2 (hν'.2 a)) ha hμ
  change ContinuousOn D _ at hcont
  change AntitoneOn D _ at hanti
  obtain ⟨ϱ, hϱ, hD⟩ := Metric.continuousOn_iff.1 hcont c hc (η / 2) (half_pos hη)
  -- the probability of being at distance at least `ϱ` of `c`
  have hbad := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (D 0))
    (tendstoInMeasure_iff_dist.1 hlim ϱ hϱ) (.inr ENNReal.ofReal_ne_top)
  rw [zero_mul] at hbad
  filter_upwards [hbad.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hη))] with T hT
  set S : Set (SourceSpace α) := {ω | ϱ ≤ dist ((N' T ω a : ℝ) / Real.log T) c}
  have hS : MeasurableSet S := (Set.to_countable
    {n : ℕ | ϱ ≤ dist ((n : ℝ) / Real.log T) c}).measurableSet.preimage
      ((measurable_pi_apply a).comp (hN' T))
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (D c + η / 2) + S.indicator (fun _ ↦ ENNReal.ofReal (D 0)) ω)
        ∂(sourceMeasure ν') := by
        refine lintegral_mono fun ω ↦ ?_
        have hx : 0 ≤ (N' T ω a : ℝ) / Real.log T :=
          div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]
          exact (ENNReal.ofReal_le_ofReal (hanti (Set.mem_Ici.2 le_rfl) hx hx)).trans le_add_self
        · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          have h := hD _ hx (not_le.1 hω)
          rw [Real.dist_eq, abs_lt] at h
          linarith [h.2]
    _ = ENNReal.ofReal (D c + η / 2) + sourceMeasure ν' S * ENNReal.ofReal (D 0) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hS, mul_comm]
    _ ≤ ENNReal.ofReal (D c + η / 2) + ENNReal.ofReal (η / 2) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (add_nonneg (hD0 c) (half_pos hη).le) (half_pos hη).le,
          ← ENNReal.ofReal_add (hD0 c) hη.le]
        congr 1
        ring

end

/-- [INC-P013, Theorem `thm:refined`(i), (ii); Theorem `thm:fast`(i), (ii)] On every instance and
for all random source sizes, the refined learners pull a suboptimal arm at most
`log T / 𝒦_inf(ν_a, μ⋆)` and at most `E[D_a(N'_a(T) / log T)] log T` times, to first order. -/
theorem refined_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ)
    {N' : ℕ → SourceSpace α → α → ℕ} (hN' : ∀ T, Measurable (N' T))
    {a : α} (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) :
    let E : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T)
    limsup E atTop ≤ (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, E T ≤
      ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
        ∂(sourceMeasure ν') + ENNReal.ofReal ε) ∧
    ∀ c : ℝ, 0 ≤ c → TendstoInMeasure (sourceMeasure ν')
      (fun (T : ℕ) ω ↦ (N' T ω a : ℝ) / Real.log T) atTop (fun _ ↦ c) →
      limsup E atTop ≤ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) := by
  intro E
  have h1 := limsup_pulls_div_log_le_inv hK h𝓕 hL hν hν' hi hid hM hN' ha hP
  have h2 (ε : ℝ) (hε : 0 < ε) :=
    eventually_pulls_div_log_le hK h𝓕 hL hν hν' hi hid hM hN' ha hε
  refine ⟨h1, h2, fun c hc hlim ↦ ?_⟩
  rcases (hi ▸ (mean_mem_Icc hν i).2 : bestMean ν ≤ 1).eq_or_lt with hμ | hμ
  · rw [hμ, kInfUpper_one_eq_top (by rw [hP]; exact hμ ▸ ha), ENNReal.inv_top] at h1
    exact h1.trans bot_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη' : (0 : ℝ) < η / 2 := half_pos (NNReal.coe_pos.2 hη)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h2 _ hη', eventually_lintegral_unitArmConstant_le h𝓕 hL hν hν' hN' ha hμ hc hlim
    hη'] with T hT hT'
  refine hT.trans ((add_le_add hT' le_rfl).trans_eq ?_)
  rw [add_assoc, ← ENNReal.ofReal_add hη'.le hη'.le, add_halves, ENNReal.ofReal_coe_nnreal]

end Incognita.P013
