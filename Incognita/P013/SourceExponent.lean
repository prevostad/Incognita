/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.TvMultipliers

/-! # P013: the source-only exponent of total variation

[INC-P013, Proposition `prop:splitting`(a)]. Let `Λ` be the infimum of `KL(ν'_a, Q')` over the
alternative pairs `(Q, Q')`. It is the limit of `J_a(x, 1)` as `x ↓ 0` and the supremum over the
clipping levels `t` of the divergences `𝒦_inf(ν'_a ∘ T_t⁻¹, μ⋆ - (1 - t) L_a)`, where
`T_t(y) = max(y, t)`.

The upper bound on `Λ` (Step 3 of the paper) does not go through the maximisers of the dual for
`x > 0` and their limit points. `Λ` is the programme at `x = 0`, `c = 1`, which has multipliers
`(λ, η, v)` too (`exists_tvDual_multipliers`). The level `t` comes from them (`exists_clip_level`),
and one pair of densities, with `q' ≈ p' / (1 - λ (T_t - μ_t))`, gives
`Λ ≤ E log (1 - λ (T_t(X') - μ_t))` up to a vanishing error
(`toReal_iInf_klDiv_le_integral_log`). The Donsker–Varadhan inequality concludes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {l μ : ℝ} {P P' : ProbabilityMeasure ℝ}

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 3] The clipping level of a point
`(λ, η, v)` of the polytope at `x = 0`, `c = 1`. -/
lemma exists_clip_level (hl : l ∈ Set.Icc (0 : ℝ) 1) {lam η v : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    (hv : 0 ≤ v) (h1 : 0 ≤ (1 - v - η * l) - lam * (1 - μ) + η)
    (h2 : 0 ≤ (1 - v - η * l) - lam * (1 - μ) + v) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - lam * (1 - (μ - (1 - t) * l)) ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1,
      v + min 0 ((1 - v - η * l) - lam * (y - μ)) ≤ 1 - lam * (max y t - (μ - (1 - t) * l)) := by
  have hηl : 0 ≤ η * l := mul_nonneg hη hl.1
  suffices h : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      v + min 0 ((1 - v - η * l) - lam * (y - μ)) ≤ 1 - lam * (max y t - (μ - (1 - t) * l)) by
    obtain ⟨t, ht, h⟩ := h
    refine ⟨t, ht, ?_, h⟩
    have h3 := h 1 ⟨zero_le_one, le_rfl⟩
    rw [max_eq_left ht.2] at h3
    refine le_trans ?_ h3
    rcases min_cases (0 : ℝ) ((1 - v - η * l) - lam * (1 - μ)) with h4 | h4 <;> rw [h4.1] <;>
      linarith
  rcases hlam.eq_or_lt with rfl | hlam
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y _ ↦ ?_⟩
    have := min_le_right 0 ((1 - v - η * l) - 0 * (y - μ))
    linarith
  -- `A(t₀) = 0`
  set t₀ := μ + (1 - v - η * l) / lam with ht₀
  have hA : lam * t₀ = lam * μ + (1 - v - η * l) := by
    rw [ht₀]
    field_simp
  rcases le_or_gt t₀ 0 with h0 | h0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    rw [max_eq_left hy.1]
    have h3 := min_le_right 0 ((1 - v - η * l) - lam * (y - μ))
    have h4 : lam ≤ η := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hl.1
    linarith
  rcases le_or_gt 1 t₀ with h0' | h0'
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_⟩
    rw [max_eq_right hy.2]
    have h3 := min_le_left 0 ((1 - v - η * l) - lam * (y - μ))
    have h4 := mul_le_mul_of_nonneg_left h0' hlam.le
    linarith
  · refine ⟨t₀, ⟨h0.le, h0'.le⟩, fun y hy ↦ ?_⟩
    have h4 : lam * (1 - t₀) ≤ η := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hl.1
    rcases le_total y t₀ with hy' | hy'
    · rw [max_eq_right hy']
      have h3 := min_le_left 0 ((1 - v - η * l) - lam * (y - μ))
      linarith
    · rw [max_eq_left hy']
      have h3 := min_le_right 0 ((1 - v - η * l) - lam * (y - μ))
      linarith

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 3] The source-only exponent is at most
`E log (1 - λ (T_t(X') - μ_t))`, `μ_t = μ - (1 - t) l`, for some `λ ≥ 0` with `λ (1 - μ_t) ≤ 1` and
some level `t`. The logarithm is regularised by `ζ > 0`, with an error `K ζ`. -/
lemma toReal_iInf_klDiv_le_integral_log (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) (hμ1 : μ < 1) :
    ∃ lam K : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam ∧ 0 ≤ 1 - lam * (1 - (μ - (1 - t) * l)) ∧
      ∀ ζ : ℝ, 0 < ζ → (⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2).toReal ≤
        ∫ y, Real.log (max 0 (1 - lam * (max y t - (μ - (1 - t) * l))) + ζ) ∂(P' : Measure ℝ) +
          K * ζ := by
  -- the dominating measure
  set σ : Measure ℝ := (P : Measure ℝ) + (P' : Measure ℝ) + Measure.dirac 1 with hσdef
  have hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1 :=
    ae_add_measure_iff.2 ⟨ae_add_measure_iff.2 ⟨mem_unitIntervalLaws_iff.1 hP,
      mem_unitIntervalLaws_iff.1 hP'⟩, (ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩⟩
  have hPσ : (P : Measure ℝ) ≤ σ := Measure.le_add_right (Measure.le_add_right le_rfl)
  have hP'σ : (P' : Measure ℝ) ≤ σ := Measure.le_add_right (Measure.le_add_left le_rfl)
  have hσ1 : 0 < σ.real {1} := by
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one ?_)) (measure_ne_top _ _)
    rw [hσdef]
    exact (by simp : (1 : ℝ≥0∞) ≤ Measure.dirac (1 : ℝ) {1}).trans
      (Measure.le_add_left le_rfl _)
  obtain ⟨-, ⟨lam, η, v⟩, ⟨hlam, hη, hv, h1, h2⟩, hL⟩ :=
    exists_tvDual_multipliers (P := P) (P' := P') hσ hPσ hP'σ hσ1 hl hμ1 le_rfl zero_le_one
  have hJ : unitProgramme unitTvClass l P P' μ 0 1 =
      ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 := by
    simp [unitProgramme]
  rw [hJ] at hL
  simp only [zero_add, zero_mul, one_mul] at hlam hη hv h1 h2 hL
  obtain ⟨t, ht, hlt, hclip⟩ := exists_clip_level ⟨hl.1.le, hl.2.le⟩ hlam hη hv h1 h2
  set p' : ℝ → ℝ := fun y ↦ ((P' : Measure ℝ).rnDeriv σ y).toReal with hp'
  set A : ℝ → ℝ := fun y ↦ 1 - v - η * l - lam * (y - μ) with hA
  set W : ℝ → ℝ := fun y ↦ max 0 (1 - lam * (max y t - (μ - (1 - t) * l))) with hW
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦ le_max_left _ _
  have hWm : Measurable W := by fun_prop
  have hAm : Measurable A := by fun_prop
  have hcont : ∀ {k : ℝ → ℝ}, Continuous k → Integrable k σ := fun {k} hk ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hk.continuousOn
    exact .of_bound hk.aestronglyMeasurable M (hσ.mono hM)
  have hKi : Integrable (fun y ↦ |A y| + W y) σ := hcont (by fun_prop)
  refine ⟨lam, ∫ y, (|A y| + W y) ∂σ, t, ht, hlam, hlt, fun ζ hζ ↦ ?_⟩
  -- the pair of densities
  set q' : ℝ → ℝ := fun y ↦ min (p' y) 1 / (W y + ζ) + ζ with hq'
  have hq'm : Measurable q' := by fun_prop
  have hq'b : ∀ y, q' y ∈ Set.Icc ζ (1 / ζ + ζ) := fun y ↦ by
    have h3 : 0 ≤ min (p' y) 1 := le_min ENNReal.toReal_nonneg zero_le_one
    have h4 : min (p' y) 1 / (W y + ζ) ≤ 1 / ζ :=
      div_le_div₀ zero_le_one (min_le_right _ _) hζ (by linarith [hW0 y])
    have h5 : 0 ≤ min (p' y) 1 / (W y + ζ) := div_nonneg h3 (by linarith [hW0 y])
    exact ⟨by linarith, by linarith⟩
  set q : ℝ → ℝ := fun y ↦ if A y < 0 then q' y else ζ with hq
  have hqm : Measurable q := .ite (measurableSet_lt hAm measurable_const) hq'm measurable_const
  have hqb : ∀ y, q y ∈ Set.Icc ζ (1 / ζ + ζ) := fun y ↦ by
    simp only [hq]
    split_ifs
    exacts [hq'b y, ⟨le_rfl, by linarith [div_pos one_pos hζ]⟩]
  have hL' := hL q q' ζ (1 / ζ + ζ) hqm hq'm hζ hqb hq'b
  -- the Lagrangian of this pair
  have hlogm : Measurable fun y ↦ Real.log (W y + ζ) := by fun_prop
  have hlogi : Integrable (fun y ↦ Real.log (W y + ζ)) (P' : Measure ℝ) :=
    (hcont (Continuous.log (by fun_prop) fun y ↦ by linarith [hW0 y])).mono_measure hP'σ
  have hac := Measure.absolutelyContinuous_of_le hP'σ
  have hi1 : Integrable (fun y ↦ p' y * Real.log (W y + ζ)) σ :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 hlogi
  have hi2 : Integrable p' σ := Measure.integrable_toReal_rnDeriv
  have hi3 : Integrable (fun y ↦ (|A y| + W y) * ζ) σ := hKi.mul_const ζ
  have hle : ∀ᵐ y ∂σ, p' y * (Real.log (p' y) - Real.log (q' y)) +
      (A y * q y + v * q' y + η * max (q y - q' y) 0) ≤
        p' y * Real.log (W y + ζ) + p' y + (|A y| + W y) * ζ := by
    filter_upwards [hσ, ae_rnDeriv_mem_Icc hP'σ] with y hy hp1
    have hWζ : 0 < W y + ζ := by linarith [hW0 y]
    have hmin : min (p' y) 1 = p' y := min_eq_left hp1.2
    have hq'y : q' y = p' y / (W y + ζ) + ζ := by simp only [hq', hmin]
    have hq0 : 0 ≤ q' y := hζ.le.trans (hq'b y).1
    -- the logarithm
    have h3 : p' y * (Real.log (p' y) - Real.log (q' y)) ≤ p' y * Real.log (W y + ζ) := by
      rcases hp1.1.eq_or_lt with h | h
      · change 0 = p' y at h
        simp [← h]
      · change 0 < p' y at h
        refine mul_le_mul_of_nonneg_left ?_ h.le
        have h4 : Real.log (p' y / (W y + ζ)) ≤ Real.log (q' y) :=
          Real.log_le_log (div_pos h hWζ) (by rw [hq'y]; linarith)
        rw [Real.log_div h.ne' hWζ.ne'] at h4
        linarith
    -- the linear part
    have h4 : A y * q y + v * q' y + η * max (q y - q' y) 0 ≤ |A y| * ζ + W y * q' y := by
      have h5 : v + min 0 (A y) ≤ W y := (hclip y hy).trans (le_max_right _ _)
      have h6 := mul_le_mul_of_nonneg_right h5 hq0
      have h7 := mul_nonneg (abs_nonneg (A y)) hζ.le
      simp only [hq]
      split_ifs with h8
      · rw [min_eq_right h8.le] at h6
        rw [sub_self, max_self]
        linarith
      · rw [min_eq_left (not_lt.1 h8)] at h6
        rw [max_eq_right (sub_nonpos.2 (hq'b y).1), abs_of_nonneg (not_lt.1 h8)]
        linarith
    have h5 : W y * q' y ≤ p' y + W y * ζ := by
      have h6 : W y * (p' y / (W y + ζ)) ≤ p' y := by
        rw [mul_div_assoc', div_le_iff₀ hWζ]
        nlinarith [mul_nonneg hp1.1 hζ.le]
      rw [hq'y]
      linarith
    linarith
  have hi4 : Integrable (fun y ↦ p' y * (Real.log (p' y) - Real.log (q' y)) +
      (A y * q y + v * q' y + η * max (q y - q' y) 0)) σ := by
    have hqi : Integrable q σ := .of_mem_Icc ζ _ hqm.aemeasurable (.of_forall hqb)
    have hqi' : Integrable q' σ := .of_mem_Icc ζ _ hq'm.aemeasurable (.of_forall hq'b)
    exact (integrable_mul_log_sub_log hP'σ hq'm hζ hq'b).add
      (((integrable_mul_of_mem_Icc (hcont (by fun_prop)) hqm hqb).add (hqi'.const_mul v)).add
        ((hqi.sub hqi').pos_part.const_mul η))
  have h3 := hL'.trans (integral_mono_ae hi4 ((hi1.add hi2).add hi3) hle)
  have h4 : ∫ y, (p' y * Real.log (W y + ζ) + p' y + (|A y| + W y) * ζ) ∂σ =
      ∫ y, Real.log (W y + ζ) ∂(P' : Measure ℝ) + 1 + (∫ y, (|A y| + W y) ∂σ) * ζ := by
    have hi12 : Integrable (fun y ↦ p' y * Real.log (W y + ζ) + p' y) σ := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_mul_const,
      integral_toReal_rnDeriv_mul hac, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have h5 := h3.trans_eq h4
  linarith

/-- The image of a law on `[0, 1]` by the clipping `y ↦ max(y, t)`, `t ∈ [0, 1]`. -/
lemma map_max_mem_unitIntervalLaws {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Q.map fun y ↦ max y t) ∈ unitIntervalLaws ∧
      ((Q.map fun y ↦ max y t : ProbabilityMeasure ℝ) : Measure ℝ)[id] =
        ∫ y, max y t ∂(Q : Measure ℝ) := by
  have hm : Measurable fun y : ℝ ↦ max y t := by fun_prop
  rw [mem_unitIntervalLaws_iff, ProbabilityMeasure.toMeasure_map]
  exact ⟨(ae_map_iff hm.aemeasurable measurableSet_Icc).2 ((mem_unitIntervalLaws_iff.1 hQ).mono
    fun y hy ↦ ⟨le_max_of_le_left hy.1, max_le hy.2 ht.2⟩),
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable⟩

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 2] Clipping is a data processing. -/
lemma kInfUpper_map_max_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y t) (μ - (1 - t) * l) ≤
      ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 := by
  have hm : Measurable fun y : ℝ ↦ max y t := by fun_prop
  refine le_iInf₂ fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := map_max_mem_unitIntervalLaws hp.2.1 ht
  have h3 := integral_id_le_of_unitIpm_le hp.1 hp.2.1 hp.2.2.2 ht
  refine (kInfUpper_le h1 ?_).trans ?_
  · change _ ≤ ((p.2.map fun y ↦ max y t : ProbabilityMeasure ℝ) : Measure ℝ)[id]
    rw [h2]
    linarith [hp.2.2.1]
  · rw [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    exact klDiv_map_le _ _ hm

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 3] The source-only exponent is at most
the divergence at some clipping level. -/
lemma exists_iInf_klDiv_le_kInfUpper (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hP' : P' ∈ unitIntervalLaws)
    (hμ1 : μ < 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 ≤
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y t) (μ - (1 - t) * l) := by
  obtain ⟨lam, K, t, ht, hlam, hlt, hle⟩ := toReal_iInf_klDiv_le_integral_log hl hP' hP' hμ1
  have hm : Measurable fun y : ℝ ↦ max y t := by fun_prop
  refine ⟨t, ht, le_kInfUpper_iff.2 fun Q hQ hQμ ↦ ?_⟩
  have hae := mem_unitIntervalLaws_iff.1 hQ
  rw [ProbabilityMeasure.toMeasure_map]
  by_cases hfin : klDiv ((P' : Measure ℝ).map fun y ↦ max y t) Q = ∞
  · rw [hfin]
    exact le_top
  rw [← ENNReal.toReal_le_toReal (iInf_klDiv_unitAltPairs_lt_top hl.1.le hP' hμ1).ne hfin]
  -- the Donsker–Varadhan inequality, with the regularised logarithm
  have hDV : ∀ ζ : ℝ, 0 < ζ →
      ∫ y, Real.log (max 0 (1 - lam * (max y t - (μ - (1 - t) * l))) + ζ) ∂(P' : Measure ℝ) ≤
        (klDiv ((P' : Measure ℝ).map fun y ↦ max y t) Q).toReal + ζ := by
    intro ζ hζ
    set f : ℝ → ℝ := fun z ↦ Real.log (max 0 (1 - lam * (z - (μ - (1 - t) * l))) + ζ) with hf
    have hpos : ∀ z, 0 < max 0 (1 - lam * (z - (μ - (1 - t) * l))) + ζ := fun z ↦
      add_pos_of_nonneg_of_pos (le_max_left _ _) hζ
    have hfc : Continuous f := Continuous.log (by fun_prop) fun z ↦ (hpos z).ne'
    have hbd : ∀ {k : ℝ → ℝ}, Continuous k → ∀ {R : Measure ℝ} [IsProbabilityMeasure R],
        (∀ᵐ y ∂R, y ∈ Set.Icc (0 : ℝ) 1) → Integrable k R := fun {k} hk R _ hR ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
        hk.continuousOn
      exact .of_bound hk.aestronglyMeasurable M (hR.mono hM)
    have hexp : ∀ z, Real.exp (f z) = max 0 (1 - lam * (z - (μ - (1 - t) * l))) + ζ := fun z ↦
      Real.exp_log (hpos z)
    have hP't : ∀ᵐ y ∂((P' : Measure ℝ).map fun y ↦ max y t), y ∈ Set.Icc (0 : ℝ) 1 := by
      have h := mem_unitIntervalLaws_iff.1 (map_max_mem_unitIntervalLaws hP' ht).1
      rwa [ProbabilityMeasure.toMeasure_map] at h
    have h := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := (P' : Measure ℝ).map fun y ↦ max y t) (ν := (Q : Measure ℝ)) (f := f)
      (hbd hfc hP't) (hbd (by fun_prop) hae)
    rw [ENNReal.ofReal_le_iff_le_toReal hfin, integral_map hm.aemeasurable
      hfc.aestronglyMeasurable] at h
    -- the integral of the exponential is at most `1 + ζ`
    have hQi : Integrable (fun z : ℝ ↦ z) (Q : Measure ℝ) := hbd continuous_id hae
    have h3 : ∫ z, Real.exp (f z) ∂(Q : Measure ℝ) ≤ 1 + ζ := by
      have h4 : ∫ z, Real.exp (f z) ∂(Q : Measure ℝ) =
          ∫ z, ((1 + lam * (μ - (1 - t) * l) + ζ) - lam * z) ∂(Q : Measure ℝ) := by
        refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
        dsimp only
        rw [hexp, max_eq_right]
        · ring
        · nlinarith [mul_le_mul_of_nonneg_left hz.2 hlam]
      rw [h4, integral_sub (integrable_const _) (hQi.const_mul lam), integral_const_mul]
      change μ - (1 - t) * l ≤ ∫ z, z ∂(Q : Measure ℝ) at hQμ
      simp only [integral_const, probReal_univ, one_smul]
      nlinarith [mul_le_mul_of_nonneg_left hQμ hlam]
    have h5 : Real.log (∫ z, Real.exp (f z) ∂(Q : Measure ℝ)) ≤ ζ := by
      have h6 := integral_exp_pos (μ := (Q : Measure ℝ)) (f := f) (hbd (by fun_prop) hae)
      linarith [Real.log_le_sub_one_of_pos h6]
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK : 0 < |K| + 1 := by positivity
  have h1 := hle (ε / (|K| + 1)) (div_pos hε hK)
  have h2 := hDV (ε / (|K| + 1)) (div_pos hε hK)
  have h3 : (|K| + 1) * (ε / (|K| + 1)) = ε := mul_div_cancel₀ _ hK.ne'
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self K) (div_pos hε hK).le
  linarith

/-- [INC-P013, Proposition `prop:splitting`(a)] The source-only exponent `Λ_TV` is the limit of
`J_a(x, 1)` as `x ↓ 0` and a supremum of divergences `𝒦_inf` of clipped source laws; it is positive
exactly when `m^TV < μ⋆`, and `D_a(c) = 0` exactly when `c Λ_TV ≥ 1`. -/
theorem splitting_source_exponent {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) {mTV : ℝ}
    (hmTV : mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
      ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ))) :
    Tendsto (fun x : ℝ ↦ unitProgramme unitTvClass l P P' μ x 1) (𝓝[>] 0) (𝓝 Lam) ∧
    Lam = ⨆ t : Set.Icc (0 : ℝ) 1,
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y (t : ℝ)) (μ - (1 - (t : ℝ)) * l) ∧
    (0 < Lam ↔ mTV < μ) ∧
    ∀ c : ℝ, 0 ≤ c → (unitDriftConstant unitTvClass l P P' μ c = 0 ↔
      1 ≤ ENNReal.ofReal c * Lam) := by
  have h𝓕 : unitTvClass ∈ unitDistanceClasses := .inl rfl
  have hlow : ∀ x c : ℝ, ENNReal.ofReal c * Lam ≤ unitProgramme unitTvClass l P P' μ x c :=
    fun x c ↦ hLam ▸ le_add_self.trans (add_le_unitProgramme unitTvClass l μ P P' x c)
  have hsup : Lam = ⨆ t : Set.Icc (0 : ℝ) 1,
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y (t : ℝ)) (μ - (1 - (t : ℝ)) * l) := by
    refine le_antisymm ?_ (iSup_le fun t ↦ hLam ▸ kInfUpper_map_max_le t.property)
    obtain ⟨t, ht, h⟩ := exists_iInf_klDiv_le_kInfUpper hl hP' hμ1
    exact (hLam ▸ h).trans (le_iSup (fun t : Set.Icc (0 : ℝ) 1 ↦
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
        (P'.map fun y ↦ max y (t : ℝ)) (μ - (1 - (t : ℝ)) * l)) ⟨t, ht⟩)
  refine ⟨tendsto_order.2 ⟨fun b hb ↦ .of_forall fun x ↦ hb.trans_le ?_, fun b hb ↦ ?_⟩, hsup,
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun c hc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa using hlow x 1
  · exact eventually_unitProgramme_lt hP hμ1 one_pos (by simpa [← hLam] using hb)
  · -- if `m^TV ≥ μ⋆`, a law of mean `m^TV` within `L_a` of `ν'_a` gives a pair of cost `0`
    by_contra! hge
    obtain ⟨R, ⟨hR, hRd⟩, hRm⟩ := (tv_max_mean hP' ⟨hl.1.le, hl.2.le⟩).1
    rw [← hmTV] at hRm
    refine h.not_ge ?_
    rw [hLam]
    exact (iInf₂_le (R, P') ⟨hR, hP', hge.trans_eq hRm.symm, hRd⟩).trans_eq (klDiv_self _)
  · obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt (hmTV ▸ h)
    obtain ⟨h1, h2⟩ := map_max_mem_unitIntervalLaws hP' t.property
    rw [hsup]
    refine (kInfUpper_unitIntervalLaws_pos h1 (μ := μ - (1 - (t : ℝ)) * l) ?_ ?_).trans_le
      (le_iSup (fun t : Set.Icc (0 : ℝ) 1 ↦ kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) (P'.map fun y ↦ max y (t : ℝ)) (μ - (1 - (t : ℝ)) * l)) t)
    · rw [h2]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) hl.1.le]
  · by_contra! hlt
    refine ne_of_gt ?_ h
    rcases hc.eq_or_lt with rfl | hc
    · -- `D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`
      obtain ⟨Q, hQ, hQμ, hQK⟩ := exists_klDiv_eq_kInfUpper P hμ1.le
      rw [(gain_criterion h𝓕 hl.1 hP hP' hμ hμ1 rfl hQ hQμ hQK).2.2]
      exact one_div_pos.2 (ENNReal.toReal_pos (kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le).ne'
        (kInfUpper_unitIntervalLaws_lt_top hP hμ1).ne)
    · exact unitDriftConstant_pos hP hμ hμ1 hc (hLam ▸ hlt)
  · refine le_antisymm (le_of_forall_pos_le_add fun x hx ↦ ?_)
      (Real.sInf_nonneg fun y hy ↦ hy.1.le)
    rw [zero_add]
    exact unitDriftConstant_le hx (h.trans (hlow x c))

end Incognita.P013
