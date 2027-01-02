/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.Deviations
public import LMLExplore.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P021, lem:moment: an exponential moment of order larger than one

[INC-P021, Lemma `lem:moment`]. `P` is a law on `[0, 1]`, `P̂_n` the empirical law of an i.i.d.
sequence of law `P`, and `Y = sup_{n ≥ 1} n 𝒦_inf(P̂_n, (m(P) - ε)_+)`.

## Main statements

* `evidence_shift` (Step 1, one sample size), `measure_lt_iSup_evidence_le` (Step 2, the tail of
  `(1 + ρ_ε) Y`).
* `divergence_moment`: `E[exp ((1 + ρ_ε/2) Y)] ≤ C_ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits
open Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.P021

/-- For `s < 1`, `sup_{n ≥ 1} n 𝒦_inf(P̂_n, s)` is a measurable function of the sequence. -/
lemma measurable_iSup_dInf_empirical {s : ℝ} (hs : s < 1) :
    Measurable fun y : ℕ → ℝ ↦ ⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s :=
  .iSup fun _ ↦ .iSup fun hn ↦ (measurable_dInf_empirical hn hs).const_mul _

/-- [INC-P021, proof of Lemma `lem:moment`, Step 1] **One sample size**: a law `G` on `[0, 1]` with
a large evidence against `m - ε` has a larger one against `m`. The shift by `ε` saves `2ε²n`: one
half pays for the factor `1 + r`, the other one for `log (n + 1)`. -/
lemma evidence_shift {G : Measure ℝ} (hG : G ∈ unitLaws) {m ε r u : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hr : r = ε ^ 2 / Real.log (1 / ε)) (hm : m < 1)
    (hu : 0 < u) {n : ℕ}
    (h : ENNReal.ofReal u < ENNReal.ofReal (1 + r) * (n * dInf unitLaws G (m - ε))) :
    ENNReal.ofReal (u - Real.log (ε ^ 2)⁻¹ + Real.log (n + 1)) < n * dInf unitLaws G m := by
  have hε0 := hε.1
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith [hε.2])
  have hr0 : 0 < r := by rw [hr]; positivity
  have hfin := BatchedBandits.dInf_unitLaws_ne_top hG (show m - ε < 1 by linarith)
  have hfin' := BatchedBandits.dInf_unitLaws_ne_top hG hm
  have hG01 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hG
  -- the mean of `G` is below the level
  have hmG : G[id] ≤ m - ε := by
    by_contra! hlt
    rw [BatchedBandits.dInf_unitLaws_eq_zero_of_lt_integral hG hlt] at h
    simp at h
  set k := (dInf unitLaws G (m - ε)).toReal with hk
  set K := (dInf unitLaws G m).toReal with hK
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have h1 : u < (1 + r) * (n * k) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).1 h
  have h2 : k + 2 * ε ^ 2 ≤ K := by
    have := ENNReal.toReal_mono hfin'
      (dInf_add_two_mul_sq_le hG hε0.le (by linarith : ε ≤ m - G[id]))
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
      at this
  have h3 : r * k ≤ ε ^ 2 := by
    have h4 : k ≤ Real.log (1 / ε) := by
      refine ENNReal.toReal_le_of_le_ofReal hL.le
        ((BatchedBandits.dInf_unitLaws_le_ofReal_log hG hmG (by linarith)).trans
          (ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_)))
      exact div_le_div₀ zero_le_one (by linarith [hG01.1]) hε0 (by linarith)
    calc r * k ≤ r * Real.log (1 / ε) := mul_le_mul_of_nonneg_left h4 hr0.le
      _ = ε ^ 2 := by rw [hr, div_mul_cancel₀ _ hL.ne']
  have h5 : Real.log (n + 1) ≤ ε ^ 2 * n + Real.log (ε ^ 2)⁻¹ := by
    have h6 := Real.log_le_sub_one_of_pos (show 0 < ε ^ 2 * (n + 1) by positivity)
    rw [Real.log_mul (by positivity) (by positivity)] at h6
    rw [Real.log_inv]
    nlinarith [hε.2]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h8 := mul_le_mul_of_nonneg_left h2 hn
  have h9 := mul_le_mul_of_nonneg_left h3 hn
  have h7 : u - Real.log (ε ^ 2)⁻¹ + Real.log (n + 1) < n * K := by nlinarith
  have hpos : 0 < n * K := by nlinarith [mul_nonneg hn (sq_nonneg ε)]
  rw [← ENNReal.ofReal_toReal hfin', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 h7

/-- [INC-P021, proof of Lemma `lem:moment`, Step 2] **The tail**: with
`Y = sup_{n ≥ 1} n 𝒦_inf(P̂_n, m(P) - ε)`, `ℙ((1 + r) Y > u) ≤ ε⁻² e^{-u}` for `u > 0`. -/
lemma measure_lt_iSup_evidence_le {P : Measure ℝ} (hP : P ∈ unitLaws) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P μ) (hind : iIndepFun X μ) {ε r u : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hr : r = ε ^ 2 / Real.log (1 / ε))
    (hm : P[id] ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u) :
    μ {ω | ENNReal.ofReal u < ENNReal.ofReal (1 + r) * ⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) *
      dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (P[id] - ε)} ≤
        ENNReal.ofReal ((ε ^ 2)⁻¹ * Real.exp (-u)) := by
  have hε0 := hε.1
  have hexp : (ε ^ 2)⁻¹ * Real.exp (-u) = Real.exp (-(u - Real.log (ε ^ 2)⁻¹)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
  rw [hexp]
  rcases lt_or_ge (u - Real.log (ε ^ 2)⁻¹) 0 with h0 | h0
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by linarith)
  · refine (measure_mono_ae ?_).trans (true_mean_evidence hP hm hX hind h0)
    filter_upwards [P000.ae_forall_mem_Icc hP hX] with ω hω h
    have h' : ENNReal.ofReal u < ENNReal.ofReal (1 + r) * ⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) *
      dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (P[id] - ε) := h
    simp only [ENNReal.mul_iSup, lt_iSup_iff] at h'
    obtain ⟨n, hn, h'⟩ := h'
    exact ⟨n, hn, evidence_shift (P000.empirical_mem_unitLaws hn fun i _ ↦ hω i) hε hr hm.2 hu h'⟩

/-- [INC-P021, Lemma `lem:moment`] **An exponential moment of order larger than one**: at a level
`ε` below the true mean, the largest empirical evidence over all the sample sizes has an exponential
moment of order `1 + ρ_ε/2`, at most `C_ε`. -/
theorem divergence_moment {P : Measure ℝ} (hP : P ∈ unitLaws) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) P μ)
    (hind : iIndepFun X μ) {ε r C : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r = ε ^ 2 / Real.log (1 / ε)) (hC : C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r)) :
    ∫⁻ ω, EReal.exp (((1 + r / 2 : ℝ) : EReal) *
        ((⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
          ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (max (P[id] - ε) 0) :
            ℝ≥0∞) : EReal)) ∂μ ≤
      ENNReal.ofReal C := by
  have hε0 := hε.1
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith [hε.2])
  have hr0 : 0 < r := by rw [hr]; positivity
  have hP01 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP
  have hX01 := P000.ae_forall_mem_Icc hP hX
  set Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (max (P[id] - ε) 0) with hY
  change ∫⁻ ω, EReal.exp (((1 + r / 2 : ℝ) : EReal) * (Y ω : EReal)) ∂μ ≤ _
  -- when the evidence vanishes almost surely
  have hzero : (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (max (P[id] - ε) 0) = 0) →
      ∫⁻ ω, EReal.exp (((1 + r / 2 : ℝ) : EReal) * (Y ω : EReal)) ∂μ ≤ ENNReal.ofReal C :=
    fun h ↦ by
    calc _ = ∫⁻ _, 1 ∂μ := lintegral_congr_ae <| h.mono fun ω hω ↦ by
            have h0 : Y ω = 0 :=
              le_antisymm (iSup₂_le fun n hn ↦ by rw [hω n hn, mul_zero]) zero_le
            simp only [h0, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero]
      _ ≤ _ := by
            rw [lintegral_one, measure_univ, ENNReal.one_le_ofReal, hC]
            exact le_add_of_nonneg_right (by positivity)
  rcases le_or_gt P[id] ε with hPε | hPε
  · refine hzero (hX01.mono fun ω hω n hn ↦ ?_)
    rw [max_eq_right (by linarith)]
    exact dInf_unitLaws_zero (P000.empirical_mem_unitLaws hn fun i _ ↦ hω i)
  rw [max_eq_left (by linarith)] at hzero hY
  rcases hP01.2.eq_or_lt with hP1 | hP1
  · -- the samples are all equal to `1`
    have hd : P = Measure.dirac 1 := by
      by_contra hne
      exact (P004.integral_id_lt_one_of_ne_dirac
        (StochasticBandits.unitLaws_subset_semiBoundedLaws hP) hne).ne hP1
    have h1 : ∀ᵐ ω ∂μ, ∀ i, X i ω = 1 := ae_all_iff.2 fun i ↦
      ((hX i).ae_iff (p := fun x ↦ x = 1) (measurableSet_singleton 1).mem).2 (by rw [hd]; simp)
    refine hzero ((h1.and hX01).mono fun ω hω n hn ↦ ?_)
    refine BatchedBandits.dInf_unitLaws_eq_zero_of_lt_integral
      (P000.empirical_mem_unitLaws hn fun i _ ↦ hω.2 i) ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [P000.integral_empirical, hP1]
    simp [hω.1, hn0, hε0]
  have hYm : AEMeasurable Y μ := by
    rw [hY]
    exact (measurable_iSup_dInf_empirical (by linarith)).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun l ↦ (hX l).aemeasurable)
  have htail : ∀ u : ℝ, 0 < u → μ {ω | ENNReal.ofReal u < ENNReal.ofReal (1 + r) * Y ω} ≤
      ENNReal.ofReal ((ε ^ 2)⁻¹ * Real.exp (-u)) := fun u hu ↦ by
    rw [hY]
    exact measure_lt_iSup_evidence_le hP hX hind hε hr ⟨hε0.trans hPε, hP1⟩ hu
  -- the supremum is finite
  have hfin : ∀ᵐ ω ∂μ, Y ω ≠ ∞ := by
    rw [ae_iff]
    have hlim : Filter.Tendsto (fun u : ℝ ↦ ENNReal.ofReal ((ε ^ 2)⁻¹ * Real.exp (-u)))
        Filter.atTop (nhds 0) := by
      have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (ε ^ 2)⁻¹)
      simpa using this
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [Filter.eventually_gt_atTop 0] with u hu
    refine (measure_mono fun ω hω ↦ ?_).trans (htail u hu)
    have hω' : Y ω = ∞ := not_not.1 hω
    have h1r : ENNReal.ofReal (1 + r) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    change _ < ENNReal.ofReal (1 + r) * Y ω
    rw [hω', ENNReal.mul_top h1r]
    exact ENNReal.ofReal_lt_top
  have h1 : ∫⁻ ω, EReal.exp (((1 + r / 2 : ℝ) : EReal) * (Y ω : EReal)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 + r / 2) * (Y ω).toReal)) ∂μ :=
    lintegral_congr_ae (hfin.mono fun ω hω ↦ by
      simp only
      rw [← EReal.coe_ennreal_toReal hω, ← EReal.coe_mul, EReal.exp_coe])
  rw [h1, lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (hYm.ennreal_toReal.const_mul _).exp]
  -- Step 3: a power tail
  set p : ℝ := -((1 + r) / (1 + r / 2)) with hp
  have hp1 : p + 1 = -(r / (2 + r)) := by rw [hp]; field_simp; ring
  refine (lintegral_Ioi_measure_lt_le_of_le_rpow (b := 1) (c := (ε ^ 2)⁻¹) (p := p)
    one_pos (by positivity) (by linarith [show 0 < r / (2 + r) by positivity])
    fun x hx ↦ ?_).trans_eq ?_
  · have hx0 : 0 < x := one_pos.trans hx
    have hu : 0 < (1 + r) / (1 + r / 2) * Real.log x := mul_pos (by positivity) (Real.log_pos hx)
    have h2 : x ^ p = Real.exp (-((1 + r) / (1 + r / 2) * Real.log x)) := by
      rw [Real.rpow_def_of_pos hx0, hp]
      ring_nf
    rw [h2]
    refine (measure_mono_ae (hfin.mono fun ω hω hlt ↦ ?_)).trans (htail _ hu)
    have h3 : Real.log x < (1 + r / 2) * (Y ω).toReal := (Real.log_lt_iff_lt_exp hx0).2 hlt
    change _ < ENNReal.ofReal (1 + r) * Y ω
    rw [← ENNReal.ofReal_toReal hω, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [Real.one_rpow, hp1, hC]
    congr 1
    field_simp
    ring

end Incognita.P021
