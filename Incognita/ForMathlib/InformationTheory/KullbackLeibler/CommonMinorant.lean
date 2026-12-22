/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.Pinsker
public import Statlib.Divergence.TotalVariation.Integral

/-! # A common minorant of two laws close to a third one

Let `P`, `R` be probability measures with `KL(P ‖ R) < ∞`. If two probability measures `S₁`, `S₂`
are close to `R`, in the sense that `KL(R ‖ Sᵢ) ≤ δ` and `KL(P ‖ Sᵢ) ≤ KL(P ‖ R) + δ` with `δ`
small, then some probability measure `κ` satisfies `(1 - η) κ ≤ Sᵢ` for both `i` and
`KL(P ‖ κ) ≤ KL(P ‖ R) + η`: the normalised minimum of the densities of `S₁` and `S₂` with respect
to `R`. No bound on the densities is needed, only finite divergences.

## Main statements

* `Incognita.integral_max_one_sub_exp_neg_llr_le`: `∫ (1 - dS/dR)⁺ dR ≤ η` when
  `KL(R ‖ S) ≤ η² / 4`.
* `Incognita.integral_max_neg_llr_le`: a bound on `∫ (log dS/dR)⁺ dP`, for `P ≪ R`, by the tail of
  `log dP/dR` and `∫ (1 - dS/dR)⁺ dR`.
* `Incognita.exists_smul_le_and_klDiv_le_add`: the common minorant `κ`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Incognita

variable {α : Type*} [MeasurableSpace α]

section OneLaw

variable {P R S : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
  [IsProbabilityMeasure S]

lemma integrable_exp_neg_llr (hRS : R ≪ S) : Integrable (fun x ↦ exp (-llr R S x)) R :=
  (integrable_congr (exp_neg_llr hRS)).2 Measure.integrable_toReal_rnDeriv

lemma integral_exp_neg_llr_le_one (hRS : R ≪ S) : ∫ x, exp (-llr R S x) ∂R ≤ 1 := by
  rw [integral_congr_ae (exp_neg_llr hRS), Measure.integral_toReal_rnDeriv', probReal_univ]
  linarith [measureReal_nonneg (μ := S.singularPart R) (s := Set.univ)]

/-- `exp (-llr R S) • R ≤ S`: the part of `S` that is absolutely continuous with respect to `R`. -/
lemma withDensity_exp_neg_llr_le (hRS : R ≪ S) :
    R.withDensity (fun x ↦ ENNReal.ofReal (exp (-llr R S x))) ≤ S := by
  refine le_of_eq_of_le (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_le S R)
  filter_upwards [exp_neg_llr hRS, Measure.rnDeriv_lt_top S R] with x hx hlt
  rw [hx, ENNReal.ofReal_toReal hlt.ne]

lemma integrable_max_one_sub_exp_neg_llr (hRS : R ≪ S) :
    Integrable (fun x ↦ max (1 - exp (-llr R S x)) 0) R :=
  ((integrable_const 1).sub (integrable_exp_neg_llr hRS)).pos_part

/-- **The deficit of `S` below `R`**: `∫ (1 - dS/dR)⁺ dR ≤ η` when `KL(R ‖ S) ≤ η² / 4`. The
integral is `tvDist R S / 2`, which Pinsker's inequality bounds. -/
lemma integral_max_one_sub_exp_neg_llr_le {η : ℝ} (hη : 0 < η)
    (h : klDiv R S ≤ ENNReal.ofReal (η ^ 2 / 4)) :
    ∫ x, max (1 - exp (-llr R S x)) 0 ∂R ≤ η := by
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hTV := ProbabilityTheory.tvDist_eq_two_mul_integral_max_one_sub_add (μ := S) (ν := R)
  have hP := LMLExplore.tvDist_sq_le_two_mul_toReal_klDiv hne
  have hK := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [tvDist_comm] at hTV
  simp only [probReal_univ] at hTV
  have heq : ∫ x, max (1 - exp (-llr R S x)) 0 ∂R =
      ∫ x, max 0 (1 - (S.rnDeriv R x).toReal) ∂R :=
    integral_congr_ae (by
      filter_upwards [exp_neg_llr (klDiv_ne_top_iff.1 hne).1] with x hx
      rw [hx, max_comm])
  rw [heq]
  nlinarith

/-- **The excess of `log dS/dR` under `P ≪ R`**: for every level `T ≥ 1`,
`∫ (log dS/dR)⁺ dP ≤ ∫_{dP/dR > T} log dP/dR dP + (T + 1) ∫ (1 - dS/dR)⁺ dR`. Where
`dP/dR ≤ T`, `log a ≤ a - 1`; elsewhere `f log a ≤ f log f - f + a` with `f = dP/dR`. -/
lemma integral_max_neg_llr_le (hPR : P ≪ R) (hint : Integrable (llr P R) P) (hRS : R ≪ S)
    {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun x ↦ max (-llr R S x) 0) P ∧ ∫ x, max (-llr R S x) 0 ∂P ≤
      ∫ x in {x | T < (P.rnDeriv R x).toReal}, llr P R x ∂P +
        (T + 1) * ∫ x, max (1 - exp (-llr R S x)) 0 ∂R := by
  set A := {x | T < (P.rnDeriv R x).toReal} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv P R).ennreal_toReal
  have hexp := integrable_exp_neg_llr hRS
  -- the bound under `R`, with the density `f = dP/dR`
  set F : α → ℝ := fun x ↦ (P.rnDeriv R x).toReal * A.indicator (llr P R) x with hF
  set G : α → ℝ := fun x ↦ max (exp (-llr R S x) - 1) 0 with hG
  have hFi : Integrable F R := (integrable_rnDeriv_smul_iff hPR).2 (hint.indicator hAm)
  have hGi : Integrable G R := (hexp.sub (integrable_const 1)).pos_part
  have hpt : ∀ x, (P.rnDeriv R x).toReal * max (-llr R S x) 0 ≤ F x + (T + 1) * G x := by
    intro x
    set f := (P.rnDeriv R x).toReal
    set y := -llr R S x
    have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
    have hG0 : 0 ≤ G x := le_max_right _ _
    have hGy : exp y - 1 ≤ G x := le_max_left _ _
    have hFx : F x = f * A.indicator (llr P R) x := rfl
    by_cases hx : x ∈ A
    · have hfT : T < f := hx
      have hlog : 0 ≤ log f := log_nonneg (hT.trans hfT.le)
      rw [hFx, Set.indicator_of_mem hx, show llr P R x = log f from rfl]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy, mul_zero]
        positivity
      · rw [max_eq_left hy]
        -- `f y ≤ f log f - f + e^y`
        have h1 := add_one_le_exp (y - log f)
        rw [exp_sub, exp_log (by linarith), le_div_iff₀ (by linarith)] at h1
        nlinarith
    · have hfT : f ≤ T := not_lt.1 hx
      rw [hFx, Set.indicator_of_notMem hx, mul_zero, zero_add]
      have h1 : max y 0 ≤ G x := max_le_max (by linarith [add_one_le_exp y]) le_rfl
      calc f * max y 0 ≤ T * G x := mul_le_mul hfT h1 (le_max_right _ _) (by linarith)
        _ ≤ (T + 1) * G x := by nlinarith
  have hmeas : Measurable fun x ↦ max (-llr R S x) 0 :=
    (measurable_llr R S).neg.max measurable_const
  have hi : Integrable (fun x ↦ (P.rnDeriv R x).toReal * max (-llr R S x) 0) R := by
    refine (hFi.add (hGi.const_mul (T + 1))).mono'
      ((Measure.measurable_rnDeriv P R).ennreal_toReal.mul hmeas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
    exact hpt x
  -- `∫ (dS/dR - 1)⁺ dR ≤ ∫ (1 - dS/dR)⁺ dR`, as `∫ dS/dR dR ≤ 1`
  have hGle : ∫ x, G x ∂R ≤ ∫ x, max (1 - exp (-llr R S x)) 0 ∂R := by
    have h1 : ∀ x, G x = (exp (-llr R S x) - 1) + max (1 - exp (-llr R S x)) 0 := fun x ↦ by
      rcases le_total (exp (-llr R S x)) 1 with h | h
      · rw [hG, max_eq_left (sub_nonneg.2 h)]
        simp [h]
      · rw [hG, max_eq_right (sub_nonpos.2 h)]
        simp [h]
    have hsub : Integrable (fun x ↦ exp (-llr R S x) - 1) R := hexp.sub (integrable_const 1)
    simp_rw [h1]
    rw [integral_add hsub (integrable_max_one_sub_exp_neg_llr hRS),
      integral_sub hexp (integrable_const 1)]
    have := integral_exp_neg_llr_le_one hRS
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  refine ⟨(integrable_rnDeriv_smul_iff hPR).1 hi, ?_⟩
  calc ∫ x, max (-llr R S x) 0 ∂P
      = ∫ x, (P.rnDeriv R x).toReal * max (-llr R S x) 0 ∂R := (integral_rnDeriv_smul hPR).symm
    _ ≤ ∫ x, (F x + (T + 1) * G x) ∂R := integral_mono hi (hFi.add (hGi.const_mul _)) hpt
    _ = ∫ x in A, llr P R x ∂P + (T + 1) * ∫ x, G x ∂R := by
        rw [integral_add hFi (hGi.const_mul _), integral_const_mul, ← integral_indicator hAm]
        congr 1
        exact integral_rnDeriv_smul hPR
    _ ≤ _ := by gcongr

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
/-- The tail of `log dP/dR` under `P`: some level `T ≥ 1` has
`∫_{dP/dR > T} log dP/dR dP ≤ η`. -/
lemma exists_setIntegral_llr_le (hint : Integrable (llr P R) P) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 1 ≤ T ∧ ∫ x in {x | T < (P.rnDeriv R x).toReal}, llr P R x ∂P ≤ η := by
  have hlim := tendsto_setIntegral_of_antitone (μ := P) (f := llr P R)
    (s := fun n : ℕ ↦ {x | (n : ℝ) < (P.rnDeriv R x).toReal})
    (fun n ↦ measurableSet_lt measurable_const (Measure.measurable_rnDeriv P R).ennreal_toReal)
    (fun m n hmn x hx ↦ (Nat.cast_le (α := ℝ).2 hmn).trans_lt hx) ⟨0, hint.integrableOn⟩
  have hempty : ⋂ n : ℕ, {x | (n : ℝ) < (P.rnDeriv R x).toReal} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (P.rnDeriv R x).toReal
    exact absurd (Set.mem_iInter.1 hx n) (not_lt.2 hn)
  rw [hempty, setIntegral_empty] at hlim
  obtain ⟨n, hn, hn1⟩ := ((hlim.eventually_le_const hη).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast hn1, hn⟩

end OneLaw

/-- **A common minorant of two laws close to `R`.** Let `KL(P ‖ R) < ∞` and `η > 0`. For some
`δ > 0`, whenever `KL(R ‖ Sᵢ) ≤ δ` and `KL(P ‖ Sᵢ) ≤ KL(P ‖ R) + δ` for `i = 1, 2`, there is a
probability measure `κ` with `(1 - η) κ ≤ S₁`, `(1 - η) κ ≤ S₂` and `KL(P ‖ κ) ≤ KL(P ‖ R) + η`. It
is the measure of density `min(dS₁/dR, dS₂/dR)` with respect to `R`, normalised. -/
lemma exists_smul_le_and_klDiv_le_add {P R : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] (hPR : klDiv P R ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S₁ S₂ : Measure α, IsProbabilityMeasure S₁ → IsProbabilityMeasure S₂ →
      klDiv R S₁ ≤ ENNReal.ofReal δ → klDiv R S₂ ≤ ENNReal.ofReal δ →
      klDiv P S₁ ≤ klDiv P R + ENNReal.ofReal δ → klDiv P S₂ ≤ klDiv P R + ENNReal.ofReal δ →
      ∃ κ : Measure α, IsProbabilityMeasure κ ∧ ENNReal.ofReal (1 - η) • κ ≤ S₁ ∧
        ENNReal.ofReal (1 - η) • κ ≤ S₂ ∧ klDiv P κ ≤ klDiv P R + ENNReal.ofReal η := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hPR
  obtain ⟨T, hT1, hT⟩ := exists_setIntegral_llr_le hint (show 0 < η / 8 by positivity)
  -- the margins
  set τ := min (min (η / 2) (1 / 4)) (η / (8 * (T + 1))) with hτ_def
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hτη : 2 * τ ≤ η := by
    have h : τ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hτ4 : τ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτT : (T + 1) * τ ≤ η / 8 := by
    have h : τ ≤ η / (8 * (T + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨min (τ ^ 2 / 4) (η / 8), lt_min (by positivity) (by positivity),
    fun S₁ S₂ _ _ hR1 hR2 hP1 hP2 ↦ ?_⟩
  -- what each `Sᵢ` satisfies
  have hone : ∀ S : Measure α, IsProbabilityMeasure S →
      klDiv R S ≤ ENNReal.ofReal (min (τ ^ 2 / 4) (η / 8)) →
      klDiv P S ≤ klDiv P R + ENNReal.ofReal (min (τ ^ 2 / 4) (η / 8)) →
      R ≪ S ∧ ∫ x, max (1 - exp (-llr R S x)) 0 ∂R ≤ τ ∧ Integrable (llr R S) P ∧
        ∫ x, llr R S x ∂P ≤ η / 8 ∧ Integrable (fun x ↦ max (-llr R S x) 0) P ∧
        ∫ x, max (-llr R S x) 0 ∂P ≤ η / 4 := by
    intro S _ hRS hPS
    have hRSac : R ≪ S := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRS)).1
    have hdef := integral_max_one_sub_exp_neg_llr_le hτ
      (hRS.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    have hPSne : klDiv P S ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hPR, ENNReal.ofReal_ne_top⟩) hPS
    obtain ⟨hPSac, hPSint⟩ := klDiv_ne_top_iff.1 hPSne
    have hchain : llr R S =ᵐ[P] fun x ↦ llr P S x - llr P R x := by
      filter_upwards [TauCeti.llr_add_llr hac hPSac] with x hx
      rw [← hx, Pi.add_apply]
      ring
    have hLint : ∫ x, llr R S x ∂P ≤ η / 8 := by
      rw [integral_congr_ae hchain, integral_sub hPSint hint,
        ← toReal_klDiv_of_measure_eq hPSac (by simp), ← toReal_klDiv_of_measure_eq hac (by simp)]
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hPR, ENNReal.ofReal_ne_top⟩) hPS
      rw [ENNReal.toReal_add hPR ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
      linarith [min_le_right (τ ^ 2 / 4) (η / 8)]
    obtain ⟨hni, hn⟩ := integral_max_neg_llr_le hac hint hRSac hT1
    refine ⟨hRSac, hdef, (integrable_congr hchain).2 (hPSint.sub hint), hLint, hni, ?_⟩
    have : (T + 1) * ∫ x, max (1 - exp (-llr R S x)) 0 ∂R ≤ (T + 1) * τ := by gcongr
    linarith
  obtain ⟨hac1, hd1, hi1, hI1, hni1, hn1⟩ := hone S₁ ‹_› hR1 hP1
  obtain ⟨hac2, hd2, hi2, hI2, hni2, hn2⟩ := hone S₂ ‹_› hR2 hP2
  -- the minimum `e^{-W}` of the densities, `W = max (llr R S₁) (llr R S₂)`, and its mass `c`
  set W : α → ℝ := fun x ↦ max (llr R S₁ x) (llr R S₂ x) with hW
  have hWm : Measurable W := (measurable_llr R S₁).max (measurable_llr R S₂)
  have hWi : Integrable (fun x ↦ exp (-W x)) R := by
    refine (integrable_exp_neg_llr hac1).mono' hWm.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 (neg_le_neg (le_max_left _ _))
  set c := ∫ x, exp (-W x) ∂R with hc_def
  have hc1 : c ≤ 1 := (integral_mono hWi (integrable_exp_neg_llr hac1) fun x ↦
    exp_le_exp.2 (neg_le_neg (le_max_left _ _))).trans (integral_exp_neg_llr_le_one hac1)
  have hcτ : 1 - 2 * τ ≤ c := by
    have hdi1 := integrable_max_one_sub_exp_neg_llr hac1
    have hdi2 := integrable_max_one_sub_exp_neg_llr hac2
    have hdi : Integrable (fun x ↦ 1 - max (1 - exp (-llr R S₁ x)) 0) R :=
      (integrable_const 1).sub hdi1
    have h : ∫ x, (1 - max (1 - exp (-llr R S₁ x)) 0 - max (1 - exp (-llr R S₂ x)) 0) ∂R ≤ c := by
      refine integral_mono (hdi.sub hdi2) hWi fun x ↦ ?_
      have h1 := le_max_left (1 - exp (-llr R S₁ x)) 0
      have h2 := le_max_left (1 - exp (-llr R S₂ x)) 0
      have h1' := le_max_right (1 - exp (-llr R S₁ x)) 0
      have h2' := le_max_right (1 - exp (-llr R S₂ x)) 0
      rcases max_choice (llr R S₁ x) (llr R S₂ x) with h | h <;> simp only [hW, h] <;> linarith
    rw [integral_sub hdi hdi2, integral_sub (integrable_const 1) hdi1] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith
  have hc0 : 0 < c := by linarith
  -- the minorant
  set g : α → ℝ≥0 := fun x ↦ (exp (-W x) / c).toNNReal with hg
  have hgm : Measurable g := (hWm.neg.exp.div_const c).real_toNNReal
  have hgpos : ∀ x, 0 < exp (-W x) / c := fun x ↦ div_pos (exp_pos _) hc0
  set κ := R.withDensity fun x ↦ (g x : ℝ≥0∞) with hκ
  have hκp : IsProbabilityMeasure κ := ⟨by
    rw [hκ, withDensity_apply _ .univ, setLIntegral_univ]
    change ∫⁻ x, ENNReal.ofReal (exp (-W x) / c) ∂R = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hWi.div_const c) (ae_of_all _ fun x ↦ (hgpos x).le),
      integral_div, div_self hc0.ne', ENNReal.ofReal_one]⟩
  have hcκ : ENNReal.ofReal c • κ = R.withDensity fun x ↦ ENNReal.ofReal (exp (-W x)) := by
    rw [hκ, ← withDensity_smul _ hgm.coe_nnreal_ennreal]
    congr 1
    funext x
    change ENNReal.ofReal c * ENNReal.ofReal (exp (-W x) / c) = _
    rw [← ENNReal.ofReal_mul hc0.le, mul_div_cancel₀ _ hc0.ne']
  have hdom : ∀ S : Measure α, IsProbabilityMeasure S → R ≪ S → (∀ x, llr R S x ≤ W x) →
      ENNReal.ofReal (1 - η) • κ ≤ S := fun S _ hRS hle ↦
    calc ENNReal.ofReal (1 - η) • κ ≤ ENNReal.ofReal c • κ := by
          refine Measure.le_iff'.2 fun s ↦ ?_
          simp only [smul_apply, smul_eq_mul]
          gcongr
          linarith
      _ = _ := hcκ
      _ ≤ R.withDensity fun x ↦ ENNReal.ofReal (exp (-llr R S x)) :=
          withDensity_mono (ae_of_all _ fun x ↦
            ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg (hle x))))
      _ ≤ S := withDensity_exp_neg_llr_le hRS
  refine ⟨κ, hκp, hdom S₁ ‹_› hac1 fun x ↦ le_max_left _ _,
    hdom S₂ ‹_› hac2 fun x ↦ le_max_right _ _, ?_⟩
  -- the divergence: `llr P κ ≤ llr P R + W`
  have hg0 : ∀ x, g x ≠ 0 := fun x ↦ (Real.toNNReal_pos.2 (hgpos x)).ne'
  have hRκ : R ≪ κ := withDensity_absolutelyContinuous' hgm.coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun x ↦ ENNReal.coe_ne_zero.2 (hg0 x))
  have hPκ : P ≪ κ := hac.trans hRκ
  set B : α → ℝ := fun x ↦ llr P R x +
    (llr R S₁ x + llr R S₂ x + (max (-llr R S₁ x) 0 + max (-llr R S₂ x) 0)) with hB
  have hLi : Integrable (fun x ↦ llr R S₁ x + llr R S₂ x) P := hi1.add hi2
  have hNi : Integrable (fun x ↦ max (-llr R S₁ x) 0 + max (-llr R S₂ x) 0) P := hni1.add hni2
  have hLNi : Integrable (fun x ↦ llr R S₁ x + llr R S₂ x +
      (max (-llr R S₁ x) 0 + max (-llr R S₂ x) 0)) P := hLi.add hNi
  have hBi : Integrable B P := hint.add hLNi
  have hle : ∀ᵐ x ∂P, llr P κ x ≤ B x := by
    filter_upwards [TauCeti.llr_add_llr hac hPκ, hac.ae_le (ae_llr_le_neg_log_of_withDensity_le hgm
      (ae_of_all _ hg0) le_rfl)] with x hx hlog
    have h1 : -log (g x) ≤ W x := by
      rw [hg, Real.coe_toNNReal _ (hgpos x).le, log_div (exp_pos _).ne' hc0.ne', log_exp]
      linarith [log_nonpos hc0.le hc1]
    have h2 : W x ≤ llr R S₁ x + llr R S₂ x + (max (-llr R S₁ x) 0 + max (-llr R S₂ x) 0) := by
      have h3 := le_max_left (-llr R S₁ x) 0
      have h4 := le_max_left (-llr R S₂ x) 0
      have h3' := le_max_right (-llr R S₁ x) 0
      have h4' := le_max_right (-llr R S₂ x) 0
      exact max_le (by linarith) (by linarith)
    rw [← hx, Pi.add_apply]
    change llr R κ x ≤ _ at hlog
    simp only [hB]
    linarith
  have hκi := TauCeti.integrable_llr_of_ae_le hPκ hBi hle
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hPκ hκi), ← ENNReal.ofReal_toReal hPR,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le,
    toReal_klDiv_of_measure_eq hPκ (by simp), toReal_klDiv_of_measure_eq hac (by simp)]
  refine ENNReal.ofReal_le_ofReal ((integral_mono_ae hκi hBi hle).trans ?_)
  simp only [hB]
  rw [integral_add hint hLNi, integral_add hLi hNi, integral_add hi1 hi2, integral_add hni1 hni2]
  linarith

end Incognita
