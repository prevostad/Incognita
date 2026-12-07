/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.PriorGame
public import Incognita.P008.LowerBound

/-! # P008, `cor:concentration` and `cor:source`: corollaries of the lower bound

Proofs of the remaining frozen statements of [INC-P008]:
* `abs_integral_posPart_sub_le`: [INC-P008, Lemma `lem:positive-part`](b), the `L¹`-stability of the
  positive part `x ↦ (δ - D x)_+` (item (a) is Mathlib's `max_sub_max_le_max` and
  `abs_max_sub_max_le_abs`).
* `lower_bound_concentrated`: [INC-P008, Corollary `cor:concentration`], the lower bound with the
  positive part inside the expectation under concentration of the source size.
* `source_lower_bound_gt`, `source_lower_bound_le`: [INC-P008, Corollary `cor:source`] (Theorem 2
  of [PMRM26] in the setting of [INC-P003]), deduced from `thm:main` and
  [INC-P003, Lemma `lem:prior-game`(b)] (`Incognita.P003.priorCounts_isSizeRule`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P008

section Helpers

/-- [INC-P008, Lemma `lem:positive-part`(b)] For any probability measure `μ`, integrable
`N : Ω → ℝ`, `δ ∈ ℝ` and `D ≥ 0`,
`|E[(δ - D N)_+] - (δ - D E[N])_+| ≤ D E[|N - E[N]|]`. -/
lemma abs_integral_posPart_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : Integrable N μ) (δ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    |(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * ∫ ω, N ω ∂μ) 0| ≤
      D * ∫ ω, |N ω - ∫ ω', N ω' ∂μ| ∂μ := by
  set m := ∫ ω, N ω ∂μ
  have h1 : Integrable (fun ω ↦ max (δ - D * N ω) 0) μ :=
    ((integrable_const δ).sub (hN.const_mul D)).sup (integrable_const 0)
  have h2 : Integrable (fun ω ↦ D * |N ω - m|) μ :=
    ((hN.sub (integrable_const m)).norm).const_mul D
  calc |(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * m) 0|
      = |∫ ω, (max (δ - D * N ω) 0 - max (δ - D * m) 0) ∂μ| := by
        rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, |max (δ - D * N ω) 0 - max (δ - D * m) 0| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, D * |N ω - m| ∂μ := by
        refine integral_mono (h1.sub (integrable_const _)).abs h2 fun ω ↦ ?_
        calc |max (δ - D * N ω) 0 - max (δ - D * m) 0|
            ≤ |(δ - D * N ω) - (δ - D * m)| := abs_max_sub_max_le_abs _ _ _
          _ = |D * (m - N ω)| := by ring_nf
          _ = D * |N ω - m| := by rw [abs_mul, abs_of_nonneg hD, abs_sub_comm]
    _ = D * ∫ ω, |N ω - m| ∂μ := integral_const_mul D _

/-- Pointwise `ℝ≥0∞` bound for [INC-P008, Corollary `cor:concentration`, Step 1]: for a measurable
`ℕ`-valued random variable `f` with finite expectation under a probability measure `μ`, finite
`K' : ℝ≥0∞` and `l > 0`,
`E[(1 - K' f / l)_+] ≤ (1 - K' E[f] / l)_+ + K' E[|f - E[f]|] / l`. -/
private lemma lintegral_one_sub_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K' : ℝ≥0∞} (hK' : K' ≠ ⊤) {l : ℝ} (hl : 0 < l)
    {f : Ω → ℕ} (hf : Measurable f) (hfin : ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ < ∞) :
    ∫⁻ ω, (1 - K' * ((f ω : ℝ≥0∞) / ENNReal.ofReal l)) ∂μ ≤
      (1 - K' * ((∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) / ENNReal.ofReal l)) +
        ENNReal.ofReal (K'.toReal * ((∫ ω, |(f ω : ℝ) - ∫ ω', (f ω' : ℝ) ∂μ| ∂μ) / l)) := by
  have hNf : Integrable (fun ω ↦ (f ω : ℝ)) μ := by
    refine ⟨(measurable_from_top.comp hf).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      using hfin
  have hlint : ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ = ENNReal.ofReal (∫ ω, (f ω : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hNf (.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  set D := K'.toReal / l
  have hD : 0 ≤ D := div_nonneg ENNReal.toReal_nonneg hl.le
  have hconv : ∀ x : ℝ, 0 ≤ x →
      1 - K' * (ENNReal.ofReal x / ENNReal.ofReal l) = ENNReal.ofReal (max (1 - D * x) 0) := by
    intro x hx
    rw [← ENNReal.ofReal_toReal hK', ← ENNReal.ofReal_div_of_pos hl,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
    have hmul : K'.toReal * (x / l) = D * x := by dsimp only [D]; ring
    rw [hmul]
    rcases le_total (1 - D * x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have h1 : Integrable (fun ω ↦ max (1 - D * (f ω : ℝ)) 0) μ :=
    ((integrable_const 1).sub (hNf.const_mul D)).sup (integrable_const 0)
  have hLHS : ∫⁻ ω, (1 - K' * ((f ω : ℝ≥0∞) / ENNReal.ofReal l)) ∂μ =
      ENNReal.ofReal (∫ ω, max (1 - D * (f ω : ℝ)) 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ le_max_right _ _)]
    refine lintegral_congr fun ω ↦ ?_
    simpa only [ENNReal.ofReal_natCast] using hconv (f ω : ℝ) (Nat.cast_nonneg _)
  have hRHS1 : 1 - K' * ((∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) / ENNReal.ofReal l) =
      ENNReal.ofReal (max (1 - D * ∫ ω, (f ω : ℝ) ∂μ) 0) := by
    rw [hlint]
    exact hconv _ (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  rw [hLHS, hRHS1, ← ENNReal.ofReal_add (le_max_right _ _)
    (mul_nonneg ENNReal.toReal_nonneg (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hl.le))]
  refine ENNReal.ofReal_le_ofReal ?_
  have habs := abs_integral_posPart_sub_le hNf 1 hD
  have hring : D * ∫ ω, |(f ω : ℝ) - ∫ ω', (f ω' : ℝ) ∂μ| ∂μ =
      K'.toReal * ((∫ ω, |(f ω : ℝ) - ∫ ω', (f ω' : ℝ) ∂μ| ∂μ) / l) := by
    dsimp only [D]; ring
  linarith [(abs_sub_le_iff.1 habs).1]

/-- If `aStar` strictly maximises `(ν k)[id]` over a finite type `α`, then
`bestMean ν = (ν aStar)[id]`. -/
private lemma bestMean_eq_of_strict_max {α : Type*} [Finite α] [MeasurableSpace α]
    {ν : Kernel α ℝ} {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id]) :
    bestMean ν = (ν aStar)[id] := by
  have : Nonempty α := ⟨aStar⟩
  refine le_antisymm (ciSup_le fun k ↦ ?_) (integral_id_le_bestMean ν aStar)
  by_cases hk : k = aStar
  · rw [hk]
  · exact (haStar k hk).le

/-- [INC-P008, Corollary `cor:source`, Step 1] The counts of a sequence of prior bandit games form
a source strategy with finite expected sizes under every Markov source kernel `ν'`. -/
private lemma priorCounts_strategy_and_fin {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {ν' : Kernel α ℝ} [IsMarkovKernel ν'] (f : ℕ → ℕ) (g : ℕ → PriorStrategy α) :
    IsSourceStrategy (fun T ↦ (g T).counts (f T)) ∧
      ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, ((g T).counts (f T) ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ := by
  refine ⟨fun T ↦ (P003.priorCounts_isSizeRule hK (g T) (f T)).1, fun T _ k ↦ ?_⟩
  calc ∫⁻ ω, ((g T).counts (f T) ω k : ℝ≥0∞) ∂(sourceMeasure ν')
      ≤ ∫⁻ _, (f T : ℝ≥0∞) ∂(sourceMeasure ν') :=
        lintegral_mono fun ω ↦ Nat.cast_le.2 ((P003.priorCounts_isSizeRule hK (g T) (f T)).2 ω k)
    _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.natCast_lt_top _

end Helpers

/-- [INC-P008, Corollary `cor:concentration`] Under the hypotheses of `thm:main`, assuming
`μ'_a ≠ μ⋆ - L_a` or `limsup_{T → ∞} E_{ν'}[N'^{(T)}_a] / ln T < ∞`, if
`E_{ν'} |N'^{(T)}_a - E_{ν'}[N'^{(T)}_a]| / ln T → 0`, then
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ (1 / 𝒦_a) liminf_{T → ∞} E_{ν'}[(1 - 𝒦'_a N'^{(T)}_a / ln T)_+]`.

Following the paper: when `μ'_a ≥ μ⋆ - L_a`, `𝒦'_a = 0` so the integrand is `1` and `thm:main`(ii)
or (iii) applies directly; when `μ'_a < μ⋆ - L_a`, `lintegral_one_sub_le_add` (`lem:positive-part`)
and `ENNReal.liminf_add_of_right_tendsto_zero` bound the `liminf` by that of `thm:main`(i). -/
theorem lower_bound_concentrated {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν)
    (hbd : (ν' a)[id] ≠ bestMean ν - L a ∨
      limsup (fun T : ℕ ↦
        (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop < ∞)
    (hconc : Tendsto (fun T : ℕ ↦
        (∫ ω, |(ρ T ω a : ℝ) - ∫ ω', (ρ T ω' a : ℝ) ∂(sourceMeasure ν')| ∂(sourceMeasure ν')) /
          Real.log T) atTop (𝓝 0)) :
    (liminf (fun T : ℕ ↦
        ∫⁻ ω, (1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) *
          ((ρ T ω a : ℝ≥0∞) / ENNReal.ofReal (Real.log T))) ∂(sourceMeasure ν')) atTop) /
      dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  obtain ⟨-, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have : IsMarkovKernel ν' := hν'.1
  rcases lt_trichotomy (ν' a)[id] (bestMean ν - L a) with hlt | heq | hgt
  · obtain ⟨-, -, hKp_lt, hmain⟩ := lower_bound_lt hK hL hI hπ hνν' hρ hfin ha hlt
    refine (ENNReal.div_le_div_right ?_ _).trans hmain
    set Kp := dInf unitLaws (ν' a) (bestMean ν - L a)
    let e : ℕ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal (Kp.toReal *
      ((∫ ω, |(ρ T ω a : ℝ) - ∫ ω', (ρ T ω' a : ℝ) ∂(sourceMeasure ν')| ∂(sourceMeasure ν')) /
        Real.log T))
    have he : Tendsto e atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa only [mul_zero] using hconc.const_mul Kp.toReal)
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    have hle : ∀ᶠ T : ℕ in atTop,
        ∫⁻ ω, (1 - Kp * ((ρ T ω a : ℝ≥0∞) / ENNReal.ofReal (Real.log T))) ∂(sourceMeasure ν') ≤
          (1 - Kp * ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T))) +
            e T := by
      filter_upwards [eventually_ge_atTop 1, hlog] with T hT hlogT
      exact lintegral_one_sub_le_add hKp_lt.ne hlogT
        ((measurable_pi_apply a).comp (hρ T).measurable) (hfin T hT a)
    exact (liminf_le_liminf hle).trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he _)
  · obtain ⟨-, hKp0, hmain⟩ := lower_bound_eq hK hL hI hπ hνν' hρ hfin ha heq
    simpa only [hKp0, zero_mul, tsub_zero, lintegral_const, measure_univ, mul_one, liminf_const]
      using hmain (hbd.resolve_left (not_not.2 heq))
  · obtain ⟨-, hKp0, hmain⟩ := lower_bound_gt hK hL hI hπ hνν' hρ hfin ha hgt
    simpa only [hKp0, zero_mul, tsub_zero, lintegral_const, measure_univ, mul_one, liminf_const]
      using hmain

/-- [INC-P008, Corollary `cor:source`(ii)] (Theorem 2(ii) of [PMRM26] in the setting of [INC-P003])
Under the setting of `cor:source`, for every arm `a ≠ aStar` with `μ'_a > μ_{aStar} - L_a`,
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ 1 / 𝒦_inf(ν_a, μ_{aStar})`. -/
theorem source_lower_bound_gt {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α)
    {a : α} (ha : a ≠ aStar)
    (hμ' : (ν aStar)[id] - L a < (ν' a)[id]) :
    1 / dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  have : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨hρ, hfin⟩ := priorCounts_strategy_and_fin hK (ν' := ν') f g
  have hbm := bestMean_eq_of_strict_max haStar
  simpa only [hbm] using
    (lower_bound_gt hK hL (Or.inl rfl) hπ hνν' hρ hfin (by rw [hbm]; exact haStar a ha)
      (by rwa [hbm])).2.2

/-- [INC-P008, Corollary `cor:source`(i)] (Theorem 2(i) of [PMRM26] in the setting of [INC-P003])
Under the setting of `cor:source`, for every arm `a ≠ aStar` with `μ'_a ≤ μ_{aStar} - L_a` and
`limsup_{T → ∞} E_{ν'}[N'^{(T)}_a] / ln T < ∞`,
`liminf_{T → ∞} E[N_a(T)] / ln T ≥`
`liminf_{T → ∞} (1 - 𝒦_inf(ν'_a, μ_{aStar} - L_a) · E_{ν'}[N'^{(T)}_a] / ln T)_+`
`/ 𝒦_inf(ν_a, μ_{aStar})`. -/
theorem source_lower_bound_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α)
    {a : α} (ha : a ≠ aStar)
    (hμ' : (ν' a)[id] ≤ (ν aStar)[id] - L a)
    (hbd : limsup (fun T : ℕ ↦
      (∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
        ENNReal.ofReal (Real.log T)) atTop < ∞) :
    (liminf (fun T : ℕ ↦
        1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) ((ν aStar)[id] - L a) *
          ((∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
            ENNReal.ofReal (Real.log T))) atTop) /
      dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  have : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨hρ, hfin⟩ := priorCounts_strategy_and_fin hK (ν' := ν') f g
  have hbm := bestMean_eq_of_strict_max haStar
  rcases hμ'.lt_or_eq with hlt | heq
  · simpa only [hbm] using
      (lower_bound_lt hK hL (Or.inl rfl) hπ hνν' hρ hfin (by rw [hbm]; exact haStar a ha)
        (by rwa [hbm])).2.2.2
  · obtain ⟨-, hKp0, hmain⟩ := lower_bound_eq hK hL (Or.inl rfl) hπ hνν' hρ hfin
      (by rw [hbm]; exact haStar a ha) (by rwa [hbm])
    rw [hbm] at hKp0 hmain
    simpa only [hKp0, zero_mul, tsub_zero, liminf_const] using hmain hbd

end Incognita.P008
