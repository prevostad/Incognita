/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Splitting
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-! # P013: the programme of total variation and densities

[INC-P013, proof of Theorem `thm:tv-dual`, Step 3]. Let `σ` be a measure on `[0, 1]` that dominates
`ν_a` and `ν'_a`. A pair of functions `q, q'` bounded above and below bounds the programme from
above under the constraints `∫ q' ≤ ∫ q`, `∫ (q - q')_+ ≤ l ∫ q` and `∫ (y - μ) q ≥ 0`
(`toReal_unitProgramme_le_of_density`).

Unlike in the paper, the masses of `q` and `q'` are free. The constraints do not change when
`(q, q')` is multiplied by a constant, and the cost has the additional term `(x + c) (∫ q - 1)`, at
least `(x + c) log ∫ q`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- When `P ≪ Q ≪ σ` and `KL(P, Q) < ∞`, the divergence is `∫ p (log p - log q) dσ`, with `p`, `q`
the densities of `P` and `Q` with respect to `σ`. -/
lemma integrable_and_integral_mul_log_sub_log {α : Type*} {mα : MeasurableSpace α}
    {P Q σ : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite σ]
    (hQσ : Q ≪ σ) (h : klDiv P Q ≠ ∞) :
    Integrable (fun y ↦ (P.rnDeriv σ y).toReal *
        (Real.log (P.rnDeriv σ y).toReal - Real.log (Q.rnDeriv σ y).toReal)) σ ∧
      ∫ y, (P.rnDeriv σ y).toReal *
        (Real.log (P.rnDeriv σ y).toReal - Real.log (Q.rnDeriv σ y).toReal) ∂σ =
          (klDiv P Q).toReal := by
  obtain ⟨hPQ, hint⟩ := klDiv_ne_top_iff.1 h
  have hPσ := hPQ.trans hQσ
  have hae : (fun y ↦ Real.log (P.rnDeriv σ y).toReal - Real.log (Q.rnDeriv σ y).toReal) =ᵐ[P]
      llr P Q := by
    filter_upwards [TauCeti.llr_add_llr hPQ hPσ] with y hy
    simp only [Pi.add_apply, llr] at hy ⊢
    linarith
  rw [integrable_toReal_rnDeriv_mul_iff hPσ, integral_toReal_rnDeriv_mul hPσ,
    integral_congr_ae hae, toReal_klDiv_of_measure_eq hPQ (by simp)]
  exact ⟨hint.congr hae.symm, rfl⟩

section Density

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {P P' : ProbabilityMeasure ℝ} {q q' : ℝ → ℝ} {ε B : ℝ}

/-- The density of a law `P ≤ σ` is in `[0, 1]`. -/
lemma ae_rnDeriv_mem_Icc (hPσ : (P : Measure ℝ) ≤ σ) :
    ∀ᵐ y ∂σ, ((P : Measure ℝ).rnDeriv σ y).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le hPσ] with y hy
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hy)⟩

omit [IsFiniteMeasure σ] in
/-- The product of an integrable function and of a function with values in `[ε, B]`. -/
lemma integrable_mul_of_mem_Icc {k : ℝ → ℝ} (hk : Integrable k σ) (hq : Measurable q)
    (hqb : ∀ y, q y ∈ Set.Icc ε B) : Integrable (fun y ↦ k y * q y) σ :=
  hk.mul_bdd (c := max |ε| |B|) hq.aestronglyMeasurable
    (.of_forall fun y ↦ abs_le_max_abs_abs (hqb y).1 (hqb y).2)

/-- The integrand `p (log p - log q)` is integrable for a density `p ≤ 1` and `ε ≤ q ≤ B`. -/
lemma integrable_mul_log_sub_log (hPσ : (P : Measure ℝ) ≤ σ) (hq : Measurable q) (hε : 0 < ε)
    (hqb : ∀ y, q y ∈ Set.Icc ε B) :
    Integrable (fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal *
      (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y))) σ := by
  have hp : Integrable (fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal) σ :=
    Measure.integrable_toReal_rnDeriv
  simp only [mul_sub]
  refine Integrable.sub (.of_bound (by fun_prop) 1 ?_) (integrable_mul_of_mem_Icc hp (by fun_prop)
    fun y ↦ ⟨Real.log_le_log hε (hqb y).1, Real.log_le_log (hε.trans_le (hqb y).1) (hqb y).2⟩)
  filter_upwards [ae_rnDeriv_mem_Icc hPσ] with y hy
  rcases hy.1.eq_or_lt with h | h
  · simp [← h]
  · rw [mul_comm]
    exact (Real.abs_log_mul_self_lt _ h hy.2).le

/-- The law with a density `r ∈ [ε, B]` with respect to `σ`, its integrals, and its divergence from
the laws `P ≤ σ`. -/
lemma exists_law_of_density (hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1) {r : ℝ → ℝ} (hr : Measurable r)
    (hε : 0 < ε) (hrb : ∀ y, r y ∈ Set.Icc ε B) (h1 : ∫ y, r y ∂σ = 1) :
    ∃ Q ∈ unitIntervalLaws, (∀ f : ℝ → ℝ, ∫ y, f y ∂(Q : Measure ℝ) = ∫ y, r y * f y ∂σ) ∧
      ∀ P : ProbabilityMeasure ℝ, (P : Measure ℝ) ≤ σ →
        0 ≤ ∫ y, ((P : Measure ℝ).rnDeriv σ y).toReal *
          (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (r y)) ∂σ ∧
        klDiv (P : Measure ℝ) Q = ENNReal.ofReal (∫ y, ((P : Measure ℝ).rnDeriv σ y).toReal *
          (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (r y)) ∂σ) := by
  have hr0 : ∀ y, 0 ≤ r y := fun y ↦ hε.le.trans (hrb y).1
  have hrm : Measurable fun y ↦ ENNReal.ofReal (r y) := by fun_prop
  set Q : Measure ℝ := σ.withDensity fun y ↦ ENNReal.ofReal (r y) with hQ
  have hQσ : Q ≪ σ := withDensity_absolutelyContinuous _ _
  have hprob : IsProbabilityMeasure Q := ⟨by
    rw [hQ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (.of_mem_Icc ε B hr.aemeasurable (.of_forall hrb))
        (.of_forall hr0), h1, ENNReal.ofReal_one]⟩
  refine ⟨⟨Q, hprob⟩, mem_unitIntervalLaws_iff.2 (hQσ.ae_le hσ), fun f ↦ ?_, fun P hPσ ↦ ?_⟩
  · change ∫ y, f y ∂Q = _
    rw [hQ, integral_withDensity_eq_integral_toReal_smul hrm (.of_forall fun y ↦ by simp)]
    simp only [ENNReal.toReal_ofReal (hr0 _), smul_eq_mul]
  · -- `ε P ≤ Q`, so the divergence is finite
    have hle : ε.toNNReal • (P : Measure ℝ) ≤ Q := by
      refine Measure.le_iff.2 fun s hs ↦ ?_
      rw [hQ, withDensity_apply _ hs, smul_apply, ENNReal.smul_def, smul_eq_mul]
      calc _ ≤ (ε.toNNReal : ℝ≥0∞) * σ s := by gcongr
        _ = ∫⁻ _ in s, (ε.toNNReal : ℝ≥0∞) ∂σ := by simp
        _ ≤ _ := lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hrb y).1
    have hfin : klDiv (P : Measure ℝ) Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_le_ofReal_neg_log_of_smul_le (Real.toNNReal_pos.2 hε) hle)
    have h := (integrable_and_integral_mul_log_sub_log hQσ hfin).2
    have hae : ∀ᵐ y ∂σ, (Q.rnDeriv σ y).toReal = r y := by
      filter_upwards [Measure.rnDeriv_withDensity σ hrm] with y hy
      rw [hQ, hy, ENNReal.toReal_ofReal (hr0 y)]
    rw [integral_congr_ae (g := fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal *
      (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (r y)))
      (hae.mono fun y hy ↦ by simp only [hy])] at h
    exact ⟨h ▸ ENNReal.toReal_nonneg, by rw [h]; exact (ENNReal.ofReal_toReal hfin).symm⟩

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 3] A pair of densities `q, q'` of any masses,
under the three constraints, bounds the programme from above: `q` divided by its mass `m`, and `q'`
raised by a constant to the mass `m` then divided by `m`, are the densities of an alternative pair,
and `log m ≤ m - 1`. -/
lemma toReal_unitProgramme_le_of_density {l μ x c : ℝ} (hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1)
    (hPσ : (P : Measure ℝ) ≤ σ) (hP'σ : (P' : Measure ℝ) ≤ σ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hq : Measurable q) (hq' : Measurable q') (hε : 0 < ε) (hqb : ∀ y, q y ∈ Set.Icc ε B)
    (hqb' : ∀ y, q' y ∈ Set.Icc ε B) (h1 : ∫ y, q' y ∂σ ≤ ∫ y, q y ∂σ)
    (h2 : ∫ y, max (q y - q' y) 0 ∂σ ≤ l * ∫ y, q y ∂σ) (h3 : 0 ≤ ∫ y, (y - μ) * q y ∂σ) :
    unitProgramme unitTvClass l P P' μ x c ≠ ∞ ∧ (unitProgramme unitTvClass l P P' μ x c).toReal ≤
      x * ∫ y, ((P : Measure ℝ).rnDeriv σ y).toReal *
          (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y)) ∂σ +
        c * ∫ y, ((P' : Measure ℝ).rnDeriv σ y).toReal *
          (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log (q' y)) ∂σ +
        (x + c) * (∫ y, q y ∂σ - 1) := by
  have hqi : Integrable q σ := .of_mem_Icc ε B hq.aemeasurable (.of_forall hqb)
  have hqi' : Integrable q' σ := .of_mem_Icc ε B hq'.aemeasurable (.of_forall hqb')
  have hS : 0 < σ.real Set.univ := by
    have h := measureReal_mono (μ := σ) (Set.subset_univ Set.univ)
    refine zero_lt_one.trans_le ?_
    rw [← probReal_univ (μ := (P : Measure ℝ))]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hPσ _)
  set m := ∫ y, q y ∂σ with hm
  have hm0 : 0 < m := by
    refine (mul_pos hS hε).trans_le ?_
    have h := integral_mono (integrable_const ε) hqi fun y ↦ (hqb y).1
    simpa using h
  set δ := (m - ∫ y, q' y ∂σ) / σ.real Set.univ with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.2 h1) hS.le
  have hδi : ∫ y, (q' y + δ) ∂σ = m := by
    rw [integral_add hqi' (integrable_const δ), integral_const, smul_eq_mul, hδ,
      mul_div_cancel₀ _ hS.ne', add_sub_cancel]
  -- the alternative pair
  obtain ⟨Q, hQ, hQi, hQK⟩ := exists_law_of_density hσ (r := fun y ↦ q y / m) (by fun_prop)
    (div_pos hε hm0) (B := B / m) (fun y ↦ ⟨by gcongr; exact (hqb y).1, by gcongr; exact (hqb y).2⟩)
    (by rw [integral_div, ← hm, div_self hm0.ne'])
  obtain ⟨Q', hQ', hQi', hQK'⟩ := exists_law_of_density hσ (r := fun y ↦ (q' y + δ) / m)
    (by fun_prop) (div_pos hε hm0) (B := (B + δ) / m)
    (fun y ↦ ⟨by gcongr; linarith [(hqb' y).1], by gcongr; exact (hqb' y).2⟩)
    (by rw [integral_div, hδi, div_self hm0.ne'])
  have hqδ : Integrable (fun y ↦ (q' y + δ) / m) σ := (hqi'.add (integrable_const δ)).div_const m
  have hmax : Integrable (fun y ↦ max (q y - q' y) 0) σ := (hqi.sub hqi').pos_part
  have hl : 0 ≤ l := by
    have h : 0 ≤ ∫ y, max (q y - q' y) 0 ∂σ := integral_nonneg fun y ↦ le_max_right _ _
    exact nonneg_of_mul_nonneg_left (h.trans h2) hm0
  have hpair : (Q, Q') ∈ unitAltPairs unitTvClass l μ := by
    refine ⟨hQ, hQ', ?_, Real.iSup_le (fun f ↦ ?_) hl⟩
    · have h4 : ∫ y, (y - μ) ∂(Q : Measure ℝ) = (∫ y, (y - μ) * q y ∂σ) / m := by
        rw [hQi, ← integral_div]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)
      have hid : Integrable (fun y : ℝ ↦ y) (Q : Measure ℝ) :=
        .of_mem_Icc 0 1 measurable_id.aemeasurable (mem_unitIntervalLaws_iff.1 hQ)
      rw [integral_sub hid (integrable_const μ)] at h4
      have h5 := div_nonneg h3 hm0.le
      simp only [integral_const, probReal_univ, one_smul] at h4
      change μ ≤ ∫ y, y ∂(Q : Measure ℝ)
      linarith
    · obtain ⟨f, hf⟩ := f
      -- `w = r - r'` has integral `0` and positive part at most `(q - q')_+ / m`
      set w : ℝ → ℝ := fun y ↦ (q y - q' y - δ) / m with hw
      have hwi : Integrable w σ := ((hqi.sub hqi').sub (integrable_const δ)).div_const m
      have hw0 : ∫ y, w y ∂σ = 0 := by
        have h : ∀ y, w y = q y / m - (q' y + δ) / m := fun y ↦ by simp only [hw]; ring
        simp only [h]
        rw [integral_sub (hqi.div_const m) hqδ, integral_div, integral_div, hδi, sub_self]
      have hub : ∀ g : ℝ → ℝ, Measurable g → (∀ y ∈ Set.Icc (0 : ℝ) 1, g y ∈ Set.Icc (0 : ℝ) 1) →
          Integrable (fun y ↦ w y * g y) σ ∧ ∫ y, w y * g y ∂σ ≤ l := fun g hg hg1 ↦ by
        have hi : Integrable (fun y ↦ w y * g y) σ := hwi.mul_bdd (c := 1) hg.aestronglyMeasurable
          (hσ.mono fun y hy ↦ abs_le.2 ⟨by linarith [(hg1 y hy).1], (hg1 y hy).2⟩)
        refine ⟨hi, (integral_mono_ae hi (hmax.div_const m) (hσ.mono fun y hy ↦ ?_)).trans ?_⟩
        · have h4 : w y ≤ max (q y - q' y) 0 / m := by
            simp only [hw]
            gcongr
            linarith [le_max_left (q y - q' y) 0]
          have h5 : 0 ≤ max (q y - q' y) 0 / m := div_nonneg (le_max_right _ _) hm0.le
          exact (mul_le_mul_of_nonneg_right h4 (hg1 y hy).1).trans
            (mul_le_of_le_one_right h5 (hg1 y hy).2)
        · rw [integral_div, div_le_iff₀ hm0]
          exact h2
      obtain ⟨hf1, hf2⟩ := hub f hf.1 hf.2
      obtain ⟨-, hf3⟩ := hub (fun y ↦ 1 - f y) (measurable_const.sub hf.1)
        fun y hy ↦ ⟨by linarith [(hf.2 y hy).2], by linarith [(hf.2 y hy).1]⟩
      have hfd : ∫ y, f y ∂(Q : Measure ℝ) - ∫ y, f y ∂(Q' : Measure ℝ) = ∫ y, w y * f y ∂σ := by
        have hb : ∀ᵐ y ∂σ, ‖f y‖ ≤ 1 := hσ.mono fun y hy ↦
          abs_le.2 ⟨by linarith [(hf.2 y hy).1], (hf.2 y hy).2⟩
        rw [hQi, hQi', ← integral_sub ((hqi.div_const m).mul_bdd hf.1.aestronglyMeasurable hb)
          (hqδ.mul_bdd hf.1.aestronglyMeasurable hb)]
        exact integral_congr_ae (.of_forall fun y ↦ by simp only [hw]; ring)
      simp only [mul_sub, mul_one] at hf3
      rw [integral_sub hwi hf1, hw0] at hf3
      change |_ - _| ≤ l
      rw [hfd, abs_le]
      constructor <;> linarith
  -- its cost
  have hp1 : ∀ R : ProbabilityMeasure ℝ, (R : Measure ℝ) ≤ σ →
      Integrable (fun y ↦ ((R : Measure ℝ).rnDeriv σ y).toReal) σ ∧
        ∫ y, ((R : Measure ℝ).rnDeriv σ y).toReal ∂σ = 1 := fun R hR ↦
    ⟨Measure.integrable_toReal_rnDeriv, by
      rw [Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hR), probReal_univ]⟩
  obtain ⟨hpi, hp⟩ := hp1 P hPσ
  obtain ⟨hpi', hp'⟩ := hp1 P' hP'σ
  obtain ⟨hK0, hK⟩ := hQK P hPσ
  obtain ⟨hK0', hK'⟩ := hQK' P' hP'σ
  have hlog : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hL := integrable_mul_log_sub_log hPσ hq hε hqb
  have hL' := integrable_mul_log_sub_log hP'σ hq' hε hqb'
  have hI : ∫ y, ((P : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y / m)) ∂σ =
      ∫ y, ((P : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y)) ∂σ + Real.log m := by
    have h : ∀ y, Real.log (q y / m) = Real.log (q y) - Real.log m := fun y ↦
      Real.log_div (hε.trans_le (hqb y).1).ne' hm0.ne'
    rw [← mul_one (Real.log m), ← hp, ← integral_const_mul, ← integral_add hL (hpi.const_mul _)]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [h]; ring)
  have hI' : ∫ y, ((P' : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log ((q' y + δ) / m)) ∂σ ≤
      ∫ y, ((P' : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log (q' y)) ∂σ + Real.log m := by
    rw [← mul_one (Real.log m), ← hp', ← integral_const_mul, ← integral_add hL' (hpi'.const_mul _)]
    refine integral_mono (integrable_mul_log_sub_log hP'σ (by fun_prop) (div_pos hε hm0)
      (B := (B + δ) / m) fun y ↦ ⟨by gcongr; linarith [(hqb' y).1], by gcongr; exact (hqb' y).2⟩)
      (hL'.add (hpi'.const_mul _)) fun y ↦ ?_
    have h0 : 0 < q' y := hε.trans_le (hqb' y).1
    have h : Real.log (q' y) - Real.log m ≤ Real.log ((q' y + δ) / m) := by
      rw [← Real.log_div h0.ne' hm0.ne']
      exact Real.log_le_log (div_pos h0 hm0) (by gcongr; linarith)
    have h4 := mul_le_mul_of_nonneg_left h
      (ENNReal.toReal_nonneg (a := (P' : Measure ℝ).rnDeriv σ y))
    dsimp only
    linarith
  have h3 := iInf₂_le (f := fun (p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ)
    (_ : p ∈ unitAltPairs unitTvClass l μ) ↦ ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
      ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2) (Q, Q') hpair
  dsimp only at h3
  rw [hK, hK', ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (mul_nonneg hx hK0) (mul_nonneg hc hK0')] at h3
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3, (ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg hx hK0) (mul_nonneg hc hK0')) h3).trans ?_⟩
  rw [hI]
  have h4 := mul_le_mul_of_nonneg_left hI' hc
  have h5 := mul_le_mul_of_nonneg_left hlog (add_nonneg hx hc)
  linarith

end Density

end Incognita.P013
