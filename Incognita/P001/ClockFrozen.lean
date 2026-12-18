/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ClockRestart
public import Incognita.P001.RestartFrozen

/-! # P001, `lem:g-time`: the frozen statement

The frozen statement `Incognita.Statements.P001.clock_brownian` from
`Incognita.P001.restart_clock_brownian` (`Incognita/P001/ClockRestart.lean`), which is stated on
times `t ∈ ℝ` with the exponential identity in set-integral form and the restarted process given
as a measurable vector of continuous paths. This file translates:

* the filtration, the processes and the clocks are read on `ℝ` through `Real.toNNReal`;
* the martingale `exp(∑_k h_k Z_k(t) - ½ ∑_k h_k² C_k(t))` gives the set-integral identity of its
  ratios (`setLIntegral_div_eq_measure_of_martingale`: for a positive martingale `M`, `u ≤ t` and
  `A ∈ ℋ_u`, `∫⁻_A M_t / M_u dP = P(A)`, the measures `M_t · P` and `M_u · P` agreeing on `ℋ_u`);
* the restarted process `Ŷ^s_k(r) = Ŷ_k(C_k(s) + r) - Ŷ_k(C_k(s))` is `Z_k(v_k(r)) - Z_k(s)`, with
  `v_k(r) ≥ s` the time at which the clock `C_k` reaches `C_k(s) + r` (`exists_clock_level`); `v_k`
  is `1 / c₋`-Lipschitz in `r` and a measurable function of `ω` (`{v_k(r) ≤ x}` is
  `{C_k(s) + r ≤ C_k(x)}` for `x ≥ s`), so `Ŷ^s` has continuous paths and is measurable.

## Main statements

* `Incognita.P001.clock_brownian` [INC-P001, Lemma `lem:g-time`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Incognita.P001

section Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Ratios of a positive martingale**: for a martingale `M > 0`, `u ≤ t` and `A ∈ ℋ_u`,
`∫⁻_A M_t / M_u dP = P(A)` (the measures `M_t · P` and `M_u · P` agree on `ℋ_u`, and `1_A / M_u` is
`ℋ_u`-measurable). -/
lemma setLIntegral_div_eq_measure_of_martingale [IsFiniteMeasure P]
    {H : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M H P)
    (hpos : ∀ t ω, 0 < M t ω) {u t : ℝ≥0} (hut : u ≤ t) {A : Set Ω}
    (hA : MeasurableSet[H u] A) :
    ∫⁻ ω in A, ENNReal.ofReal (M t ω / M u ω) ∂P = P A := by
  have hm : ∀ r, Measurable (M r) := fun r ↦ (hM.stronglyMeasurable r).measurable.mono (H.le r)
    le_rfl
  have hA' : MeasurableSet A := H.le u _ hA
  have htrim : (P.withDensity fun ω ↦ ENNReal.ofReal (M t ω)).trim (H.le u) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (M u ω)).trim (H.le u) := by
    refine @Measure.ext _ (H u) _ _ fun B hB ↦ ?_
    have hB' := H.le u B hB
    rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, withDensity_apply _ hB',
      withDensity_apply _ hB',
      ← ofReal_integral_eq_lintegral_ofReal (hM.integrable t).integrableOn
        (ae_of_all _ fun ω ↦ (hpos t ω).le),
      ← ofReal_integral_eq_lintegral_ofReal (hM.integrable u).integrableOn
        (ae_of_all _ fun ω ↦ (hpos u ω).le), hM.setIntegral_eq hut hB]
  set g : Ω → ℝ≥0∞ := A.indicator fun ω ↦ ENNReal.ofReal (M u ω)⁻¹ with hg
  have hgm : Measurable[H u] g :=
    (ENNReal.measurable_ofReal.comp (hM.stronglyMeasurable u).measurable.inv).indicator hA
  have hint : ∀ r, ∫⁻ ω, g ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (M r ω)) =
      ∫⁻ ω, ENNReal.ofReal (M r ω) * g ω ∂P := fun r ↦
    lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp (hm r))
      (hgm.mono (H.le u) le_rfl)
  have h1 : ∫⁻ ω in A, ENNReal.ofReal (M t ω / M u ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (M t ω) * g ω ∂P := by
    rw [← lintegral_indicator hA']
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, hg, Set.indicator_of_mem hω, div_eq_mul_inv,
        ENNReal.ofReal_mul (hpos t ω).le]
    · rw [Set.indicator_of_notMem hω, hg, Set.indicator_of_notMem hω, mul_zero]
  have h2 : ∫⁻ ω, ENNReal.ofReal (M u ω) * g ω ∂P = P A := by
    rw [← setLIntegral_one, ← lintegral_indicator hA']
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, hg, Set.indicator_of_mem hω,
        ← ENNReal.ofReal_mul (hpos u ω).le, mul_inv_cancel₀ (hpos u ω).ne', ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hω, hg, Set.indicator_of_notMem hω, mul_zero]
  rw [h1, ← hint, ← lintegral_trim (H.le u) hgm, htrim, lintegral_trim (H.le u) hgm, hint, h2]

end Martingale

/-- **The time at which a clock reaches a level**: for a clock `c` with slopes at least `c₋ > 0`
after `s`, and `v ≥ s` with `c(v) = c(s) + r`, `v ≤ x` if and only if `x ≥ s` and
`c(s) + r ≤ c(x)`. -/
lemma clock_level_le_iff {c : ℝ → ℝ} {s cm : ℝ} (hcm : 0 < cm)
    (hsl : ∀ u t, s ≤ u → u ≤ t → cm * (t - u) ≤ c t - c u) {v r x : ℝ} (hv : s ≤ v)
    (hvc : c v = c s + r) :
    v ≤ x ↔ s ≤ x ∧ c s + r ≤ c x := by
  refine ⟨fun hx ↦ ⟨hv.trans hx, ?_⟩, fun ⟨hsx, hx⟩ ↦ ?_⟩
  · have := hsl v x hv hx
    have : 0 ≤ cm * (x - v) := mul_nonneg hcm.le (sub_nonneg.2 hx)
    linarith
  · by_contra hlt
    push Not at hlt
    have := hsl x v hsx hlt.le
    have : 0 < cm * (v - x) := mul_pos hcm (sub_pos.2 hlt)
    linarith

/-- **The level times are `1 / c₋`-Lipschitz in the level**: for a clock `c` with slopes at least
`c₋ > 0` after `s`, and `v, v' ≥ s` with `c(v) = c(s) + r`, `c(v') = c(s) + r'`,
`|v - v'| ≤ |r - r'| / c₋`. -/
lemma abs_clock_level_sub_le {c : ℝ → ℝ} {s cm : ℝ} (hcm : 0 < cm)
    (hsl : ∀ u t, s ≤ u → u ≤ t → cm * (t - u) ≤ c t - c u) {v v' r r' : ℝ} (hv : s ≤ v)
    (hv' : s ≤ v') (hvc : c v = c s + r) (hvc' : c v' = c s + r') :
    |v - v'| ≤ |r - r'| / cm := by
  rw [le_div_iff₀ hcm]
  rcases le_total v v' with h | h
  · have := hsl v v' hv h
    have : r' - r ≤ |r - r'| := by rw [abs_sub_comm]; exact le_abs_self _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    linarith
  · have := hsl v' v hv' h
    have : r - r' ≤ |r - r'| := le_abs_self _
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith

/-- [INC-P001, Lemma `lem:g-time`] **Arms read at their own clocks are independent Brownian
motions.** Let `(ℋ_t)_{t ≥ 0}` be a filtration, `Z = (Z_k)_k` and the clocks `C = (C_k)_k` adapted
processes with continuous paths, the clocks with slopes in `[c₋, c₊]`, `c₋ > 0`, and
`exp(∑_k h_k Z_k(t) - ½ ∑_k h_k² C_k(t))` an `(ℋ_t)`-martingale for every `h ∈ ℝ^K`. Let
`Ŷ = Z ∘ C⁻¹`. Then, for every `s ≥ 0`, the processes `Ŷ^s_k(r) = Ŷ_k(C_k(s) + r) - Ŷ_k(C_k(s))`
are `K` independent standard Brownian motions, independent of `ℋ_s`.

The frozen statement `Incognita.Statements.P001.clock_brownian`: `restart_clock_brownian` on times
`t ∈ ℝ` read through `Real.toNNReal`, the exponential identity from the martingales by
`setLIntegral_div_eq_measure_of_martingale`, and `Ŷ^s_k(r) = Z_k(v_k(r)) - Z_k(s)` with `v_k(r)` the
time at which `C_k` reaches `C_k(s) + r` (continuous in `r` by `abs_clock_level_sub_le`, measurable
in `ω` by `clock_level_le_iff`). The hypotheses `Z(0) = C(0) = 0` and `c₋ ≤ c₊` are not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem clock_brownian
    {α : Type*} [Fintype α]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (H : MeasureTheory.Filtration NNReal mΩ) (Z C : NNReal → Ω → α → ℝ)
    (hZa : MeasureTheory.Adapted H Z) (hCa : MeasureTheory.Adapted H C)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (_hZ0 : ∀ ω, Z 0 ω = 0) (_hC0 : ∀ ω, C 0 ω = 0)
    (cminus cplus : ℝ) (hcminus : 0 < cminus) (_hcc : cminus ≤ cplus)
    (hslope : ∀ ω k (u t : NNReal), u ≤ t →
      cminus * ((t : ℝ) - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ cplus * ((t : ℝ) - u))
    (hexp : ∀ h : α → ℝ, MeasureTheory.Martingale
      (fun t ω ↦ Real.exp (∑ k, h k * Z t ω k - 1 / 2 * ∑ k, h k ^ 2 * C t ω k)) H P)
    (Yhat : ℝ → Ω → α → ℝ) (hYhat : ∀ t ω k, Yhat (C t ω k) ω k = Z t ω k)
    (s : NNReal) :
    (∀ k, ProbabilityTheory.IsPreBrownianReal
      (fun r ω ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k) P) ∧
    ProbabilityTheory.iIndepFun
      (fun k ω (r : NNReal) ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k) P ∧
    (∀ ω k, Continuous fun r : NNReal ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k) ∧
    ProbabilityTheory.Indep
      (MeasurableSpace.comap
        (fun ω (r : NNReal) (k : α) ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k)
        inferInstance)
      (H s) P := by
  -- the filtration, the processes and the clocks on times `t ∈ ℝ`
  set ℋ : ℝ → MeasurableSpace Ω := fun t ↦ H t.toNNReal with hℋ
  set Z' : ℝ → Ω → α → ℝ := fun t ↦ Z t.toNNReal with hZ'
  set C' : ℝ → Ω → α → ℝ := fun t ↦ C t.toNNReal with hC'
  have hℋm : Monotone ℋ := fun a b hab ↦ H.mono (Real.toNNReal_le_toNNReal hab)
  have hℋle : ∀ t, ℋ t ≤ mΩ := fun t ↦ H.le _
  have hZm : ∀ t, Measurable[ℋ t] (Z' t) := fun t ↦ hZa _
  have hCm : ∀ t, Measurable[ℋ t] (C' t) := fun t ↦ hCa _
  have hZc' : ∀ ω k, Continuous fun t ↦ Z' t ω k := fun ω k ↦
    (continuous_apply k).comp ((hZc ω).comp continuous_real_toNNReal)
  have hCc' : ∀ ω k, Continuous fun t ↦ C' t ω k := fun ω k ↦
    (continuous_apply k).comp ((hCc ω).comp continuous_real_toNNReal)
  have hslope' : ∀ ω k (u t : ℝ), (s : ℝ) ≤ u → u ≤ t →
      cminus * (t - u) ≤ C' t ω k - C' u ω k ∧ C' t ω k - C' u ω k ≤ cplus * (t - u) := by
    intro ω k u t hu hut
    have hu0 : 0 ≤ u := s.property.trans hu
    have := hslope ω k u.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hut)
    rwa [Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ (hu0.trans hut)] at this
  have hsl : ∀ ω k (u t : ℝ), (s : ℝ) ≤ u → u ≤ t → cminus * (t - u) ≤ C' t ω k - C' u ω k :=
    fun ω k u t hu hut ↦ (hslope' ω k u t hu hut).1
  have hmart : ∀ u t : ℝ, (s : ℝ) ≤ u → u ≤ t → ∀ h : α → ℝ, ∀ A, MeasurableSet[ℋ u] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ k, h k * (Z' t ω k - Z' u ω k) -
        (1 / 2) * ∑ k, h k ^ 2 * (C' t ω k - C' u ω k))) ∂P = P A := by
    intro u t hu hut h A hA
    rw [← setLIntegral_div_eq_measure_of_martingale (hexp h) (fun _ _ ↦ Real.exp_pos _)
      (Real.toNNReal_le_toNNReal hut) hA]
    refine lintegral_congr fun ω ↦ ?_
    rw [← Real.exp_sub]
    congr 2
    simp only [hZ', hC', mul_sub, Finset.sum_sub_distrib]
    ring
  have hCs : ∀ ω k, C' s ω k = C s ω k := fun ω k ↦ by simp only [hC', Real.toNNReal_coe]
  -- the times `v_k(r)` at which the clocks reach the levels `C_k(s) + r`
  have hex : ∀ ω k (r : ℝ≥0), ∃ v, (s : ℝ) ≤ v ∧ C' v ω k = C' s ω k + r := fun ω k r ↦
    exists_clock_level (hCc' ω k) hcminus (hsl ω k) r.property
  choose v hvs hvC using hex
  have hYv : ∀ ω k (r : ℝ≥0), Yhat (C s ω k + r) ω k = Z' (v ω k r) ω k := fun ω k r ↦ by
    rw [← hCs, ← hvC]
    exact hYhat _ ω k
  have hvc : ∀ ω k, Continuous fun r : ℝ≥0 ↦ v ω k r := fun ω k ↦ by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal cminus⁻¹) fun r r' ↦ ?_).continuous
    rw [Real.dist_eq, NNReal.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hcminus.le), inv_mul_eq_div]
    exact abs_clock_level_sub_le hcminus (hsl ω k) (hvs ω k r) (hvs ω k r') (hvC ω k r)
      (hvC ω k r')
  have hYcont : ∀ ω k, Continuous fun r : ℝ≥0 ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k :=
    fun ω k ↦ by
      simp_rw [hYv]
      exact ((hZc' ω k).comp (hvc ω k)).sub continuous_const
  -- measurability of `ω ↦ v_k(r)` and of `ω ↦ Z_k(v_k(r))`
  have hCmeas : ∀ t k, Measurable fun ω ↦ C' t ω k := fun t k ↦
    (measurable_pi_apply k).comp ((hCm t).mono (hℋle t) le_rfl)
  have hvm : ∀ k r, Measurable fun ω ↦ v ω k r := fun k r ↦ by
    refine measurable_of_Iic fun x ↦ ?_
    have hset : (fun ω ↦ v ω k r) ⁻¹' Set.Iic x =
        {ω | (s : ℝ) ≤ x ∧ C' s ω k + r ≤ C' x ω k} := by
      ext ω
      exact clock_level_le_iff hcminus (hsl ω k) (hvs ω k r) (hvC ω k r)
    rw [hset]
    by_cases hx : (s : ℝ) ≤ x
    · simp only [hx, true_and]
      exact measurableSet_le ((hCmeas _ k).add_const _) (hCmeas x k)
    · simp only [hx, false_and, Set.ofPred_false, MeasurableSet.empty]
  have hZv : ∀ k r, Measurable fun ω ↦ Z' (v ω k r) ω k := fun k r ↦ by
    have hu : Measurable (Function.uncurry fun t ω ↦ Z' t ω k) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω ↦ hZc' ω k) fun t ↦
        (measurable_pi_apply k).comp ((hZm t).mono (hℋle t) le_rfl)
    exact hu.comp ((hvm k r).prodMk measurable_id)
  -- the restarted process as a vector of continuous paths
  set Y : Ω → α → C(ℝ≥0, ℝ) := fun ω k ↦
    ⟨fun r ↦ Yhat (C s ω k + r) ω k - Yhat (C s ω k) ω k, hYcont ω k⟩ with hYdef
  have hYm : Measurable Y := measurable_pi_continuousMap_of_eval fun k r ↦ by
    simp only [hYdef, ContinuousMap.coe_mk, hYv, hYhat]
    exact (hZv k r).sub ((measurable_pi_apply k).comp ((hZa s).mono (H.le s) le_rfl))
  have hY : ∀ ω k t, (s : ℝ) ≤ t →
      Y ω k (Real.toNNReal (C' t ω k - C' s ω k)) = Z' t ω k - Z' s ω k := by
    intro ω k t ht
    have h0 : 0 ≤ C' t ω k - C' s ω k :=
      (mul_nonneg hcminus.le (sub_nonneg.2 ht)).trans (hsl ω k s t le_rfl ht)
    simp only [hYdef, ContinuousMap.coe_mk]
    rw [Real.coe_toNNReal _ h0, ← hCs, add_sub_cancel]
    exact congrArg₂ (· - ·) (hYhat _ ω k) (hYhat _ ω k)
  obtain ⟨hlaw, hind⟩ := restart_clock_brownian ℋ hℋm hℋle hZm hCm hZc' hCc' hcminus hslope' hmart
    hYm hY
  obtain ⟨h1, h2⟩ := brownian_of_map_eq_pi hYm hlaw
  refine ⟨h1, h2, hYcont, ?_⟩
  simp only [hℋ, Real.toNNReal_coe] at hind
  rw [← comap_coe_pathVector] at hind
  exact hind

end Incognita.P001
