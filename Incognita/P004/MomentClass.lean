/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.StochasticBandits.SemiBounded

/-! # P004, Lemma `lem:class`: the constant does not depend on the moment class

[INC-P004, Lemma `lem:class`]: for `P ∈ ℳ_r = 𝒮_r \ {δ_1}`, `𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)`.

The paper builds the optimal law `G⋆` of the dual formula. The proof here needs no dual: from a
competitor `Q ∈ 𝒮` of mean above `μ` with `KL(P, Q) < ∞`, it keeps the density `g = dQ/dP`, caps
it at `1` below a level `-t`, and moves the lost mass to `1`:
`Q_t = P.withDensity f_t + (1 - ∫ f_t dP) δ_1`, with `f_t = min(1, g)` on `(-∞, -t)` and `g`
elsewhere. Then `Q_t` has the moment of order `r` of `P` (its density is at most `1` below `-t`,
and its rewards are bounded on `[-t, 1]`), a mean at least that of `Q` (mass moves to the right),
and `KL(P, Q_t) ≤ KL(P, Q) + ∫_{x < -t} |log dP/dQ| dP`, which tends to `KL(P, Q)`.

## Main statements

* `Incognita.P004.exists_mem_klDiv_le`: the competitor `Q_t`.
* `Incognita.P004.dInf_moment_eq`: `𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)` for `r ≥ 0` and every `μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter

open scoped ENNReal NNReal Topology

namespace Incognita.P004

open Incognita.StochasticBandits

/-- A function integrable under `P` and bounded on `[-t, 1]` is integrable under `P` with a
density `f` that is `P`-integrable and at most `1` below `-t`, when `P` lives on `(-∞, 1]`. -/
lemma integrable_withDensity_of_le_one {P : Measure ℝ} {f : ℝ → ℝ≥0} (hf : Measurable f)
    (hfint : Integrable (fun x ↦ (f x : ℝ)) P) {t C : ℝ} (hf1 : ∀ x < -t, f x ≤ 1)
    (hP1 : ∀ᵐ x ∂P, x ≤ 1) {h : ℝ → ℝ} (hh : Integrable h P)
    (hC0 : 0 ≤ C) (hC : ∀ x, -t ≤ x → x ≤ 1 → |h x| ≤ C) :
    Integrable h (P.withDensity fun x ↦ (f x : ℝ≥0∞)) := by
  rw [integrable_withDensity_iff_integrable_smul hf]
  refine Integrable.mono' (hh.norm.add (hfint.const_mul C))
    ((hf.coe_nnreal_real.aestronglyMeasurable.smul hh.aestronglyMeasurable)) ?_
  filter_upwards [hP1] with x hx
  simp only [NNReal.smul_def, smul_eq_mul, norm_mul, Real.norm_eq_abs, Pi.add_apply,
    NNReal.abs_eq]
  have hf0 : (0 : ℝ) ≤ f x := (f x).2
  rcases lt_or_ge x (-t) with hxt | hxt
  · have : (f x : ℝ) ≤ 1 := by exact_mod_cast hf1 x hxt
    nlinarith [abs_nonneg (h x), mul_nonneg hC0 hf0]
  · have := hC x hxt hx
    nlinarith [abs_nonneg (h x)]

/-- A probability measure on `ℝ` that is absolutely continuous with respect to `δ_1` is `δ_1`. -/
lemma eq_dirac_one_of_ac {P : Measure ℝ} [IsProbabilityMeasure P] (h : P ≪ Measure.dirac 1) :
    P = Measure.dirac 1 := by
  have hae : ∀ᵐ x ∂P, x = 1 := h.ae_le (by simp [ae_dirac_eq])
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases h1 : (1 : ℝ) ∈ s
  · rw [Set.indicator_of_mem h1, Pi.one_apply, ← prob_compl_eq_zero_iff hs]
    exact measure_mono_null (fun x hx ↦ by rintro rfl; exact hx h1) (ae_iff.mp hae)
  · rw [Set.indicator_of_notMem h1]
    exact measure_mono_null (fun x hx ↦ by rintro rfl; exact h1 hx) (ae_iff.mp hae)

/-- [INC-P004, proof of Lemma `lem:class`, the competitor] Let `r ≥ 0`, `P ∈ ℳ_r` and `Q ∈ 𝒮`
with `KL(P, Q) < ∞`, and `t ∈ ℝ`. The law `Q_t = P.withDensity f_t + (1 - ∫ f_t dP) δ_1`, where
`f_t = min(1, dQ/dP)` on `(-∞, -t)` and `dQ/dP` elsewhere, lies in `ℳ_r`, has a mean at least
that of `Q`, and `KL(P, Q_t) ≤ ∫ log (dP/dQ) dP + ∫_{x < -t} |log (dP/dQ)| dP`. -/
lemma exists_mem_klDiv_le {r : ℝ} (hr : 0 ≤ r) {P : Measure ℝ}
    (hP : P ∈ semiBoundedMomentLaws r \ {Measure.dirac 1}) {Q : Measure ℝ}
    (hQ : Q ∈ semiBoundedLaws) (hPQ : klDiv P Q ≠ ∞) (t : ℝ) :
    ∃ Q' ∈ semiBoundedMomentLaws r \ {Measure.dirac 1}, ∫ x, id x ∂Q ≤ ∫ x, id x ∂Q' ∧
      klDiv P Q' ≤ ENNReal.ofReal (∫ x, llr P Q x ∂P + ∫ x in Set.Iio (-t), |llr P Q x| ∂P) := by
  obtain ⟨⟨⟨hPprob, hP1, hPint⟩, hPr⟩, hPδ⟩ := hP
  obtain ⟨hQprob, hQ1, hQint⟩ := hQ
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hPQ
  set L := llr P Q with hL
  set g : ℝ → ℝ≥0∞ := Q.rnDeriv P with hg
  -- the density `f_t`
  set f : ℝ → ℝ≥0 := fun x ↦ if x < -t then min 1 (g x).toNNReal else (g x).toNNReal with hf_def
  have hfm : Measurable f := Measurable.ite measurableSet_Iio
    (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toNNReal)
    (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  have hfg' : ∀ x, f x ≤ (g x).toNNReal := fun x ↦ by
    simp only [hf_def]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hfg : ∀ x, (f x : ℝ≥0∞) ≤ g x := fun x ↦
    (ENNReal.coe_le_coe.mpr (hfg' x)).trans ENNReal.coe_toNNReal_le_self
  have hf1 : ∀ x < -t, f x ≤ 1 := fun x hx ↦ by
    simp only [hf_def, hx, ite_true]
    exact min_le_left _ _
  have hfint : Integrable (fun x ↦ (f x : ℝ)) P := by
    refine (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P)).mono'
      hfm.coe_nnreal_real.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, NNReal.abs_eq]
    exact (NNReal.coe_le_coe.mpr (hfg' x)).trans_eq (ENNReal.coe_toNNReal_eq_toReal _)
  have hf0 : ∀ᵐ x ∂P, f x ≠ 0 := by
    filter_upwards [Measure.rnDeriv_pos' hac, Measure.rnDeriv_lt_top Q P] with x hpos hlt
    have : (g x).toNNReal ≠ 0 := by
      simp [ENNReal.toNNReal_eq_zero_iff, hpos.ne', hlt.ne, g]
    simp only [hf_def]
    split_ifs
    · exact (lt_min one_pos (pos_iff_ne_zero.mpr this)).ne'
    · exact this
  -- the measure `R = f_t P ≤ Q` and the competitor `Q' = R + (1 - R(ℝ)) δ_1`
  set R := P.withDensity fun x ↦ (f x : ℝ≥0∞) with hR
  have hRQ : R ≤ Q :=
    (withDensity_mono (Eventually.of_forall hfg)).trans (Measure.withDensity_rnDeriv_le Q P)
  have : IsFiniteMeasure R := isFiniteMeasure_of_le Q hRQ
  have hRuniv : R Set.univ ≤ 1 := (Measure.le_iff'.mp hRQ Set.univ).trans_eq measure_univ
  set c : ℝ≥0∞ := 1 - R Set.univ with hc
  have hc_top : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  set Q' := R + c • Measure.dirac (1 : ℝ) with hQ'
  have hQ'prob : IsProbabilityMeasure Q' :=
    ⟨by simp [Q', c, add_tsub_cancel_of_le hRuniv]⟩
  have hRQ' : R ≤ Q' := Measure.le_add_right le_rfl
  have hacR : P ≪ R :=
    withDensity_absolutelyContinuous' hfm.coe_nnreal_ennreal.aemeasurable
      (hf0.mono fun x hx ↦ ENNReal.coe_ne_zero.mpr hx)
  have hacQ' : P ≪ Q' := hacR.trans (Measure.absolutelyContinuous_of_le hRQ')
  -- integrability under `Q'` of the functions bounded on `[-t, 1]`
  have hM : 0 ≤ max t 1 := le_max_of_le_right zero_le_one
  have habs : ∀ x, -t ≤ x → x ≤ 1 → |x| ≤ max t 1 := fun x h1 h2 ↦
    abs_le.mpr ⟨by linarith [le_max_left t 1], h2.trans (le_max_right t 1)⟩
  have hintQ' : ∀ h : ℝ → ℝ, Integrable h P → ∀ C, 0 ≤ C →
      (∀ x, -t ≤ x → x ≤ 1 → |h x| ≤ C) → Integrable h Q' := by
    intro h hh C hC0 hC
    exact integrable_add_measure.mpr
      ⟨integrable_withDensity_of_le_one hfm hfint hf1 hP1 hh hC0 hC,
        (integrable_dirac (by simp)).smul_measure hc_top⟩
  have hidQ' : Integrable id Q' := hintQ' id hPint _ hM habs
  have hidR : Integrable id R := hidQ'.mono_measure hRQ'
  refine ⟨Q', ⟨⟨⟨hQ'prob, ?_, hidQ'⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨(withDensity_absolutelyContinuous P _).ae_le hP1,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Iic).mpr le_rfl) c⟩
  · refine hintQ' _ hPr _ (rpow_nonneg hM r) fun x h1 h2 ↦ ?_
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg x) r)]
    exact rpow_le_rpow (abs_nonneg x) (habs x h1 h2) hr
  · intro h
    exact hPδ (eq_dirac_one_of_ac (Set.mem_singleton_iff.mp h ▸ hacQ'))
  · -- the mean: `∫ (1 - x) dR ≤ ∫ (1 - x) dQ`, and the mass `c` sits at `1`
    have hmono : ∫ x, (1 - x) ∂R ≤ ∫ x, (1 - x) ∂Q :=
      integral_mono_measure hRQ (hQ1.mono fun x hx ↦ by simp only [Pi.zero_apply]; linarith)
        ((integrable_const _).sub hQint)
    have hidR' : Integrable (fun x : ℝ ↦ x) R := hidR
    have hidQ : Integrable (fun x : ℝ ↦ x) Q := hQint
    rw [integral_sub (integrable_const _) hidR', integral_sub (integrable_const _) hidQ] at hmono
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at hmono
    rw [hQ', integral_add_measure hidR ((integrable_dirac (by simp)).smul_measure hc_top),
      integral_smul_measure, integral_dirac]
    have hcr : c.toReal = 1 - R.real Set.univ := by
      rw [hc, ENNReal.toReal_sub_of_le hRuniv ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    simp only [id, smul_eq_mul, mul_one] at hmono ⊢
    rw [hcr]
    linarith
  · -- the relative entropy: `llr P Q' ≤ -log f_t ≤ L + 1_{x < -t} |L|`
    have hle : ∀ᵐ x ∂P, llr P Q' x ≤ L x + (Set.Iio (-t)).indicator (fun x ↦ |L x|) x := by
      filter_upwards [ae_llr_le_neg_log_of_withDensity_le hfm hf0 hRQ', Measure.inv_rnDeriv hac,
        Measure.rnDeriv_pos' hac, Measure.rnDeriv_lt_top Q P] with x hx hinv hpos hlt
      have hgL : -log (g x).toReal = L x := by
        rw [hL, llr_def, hg, ← hinv, Pi.inv_apply, ENNReal.toReal_inv, log_inv, neg_neg]
      refine hx.trans ?_
      by_cases hxt : x < -t
      · rw [Set.indicator_of_mem hxt]
        simp only [hf_def, hxt, ite_true, NNReal.coe_min, NNReal.coe_one,
          ENNReal.coe_toNNReal_eq_toReal]
        rcases le_total (g x).toReal 1 with h1 | h1
        · rw [min_eq_right h1, hgL]
          linarith [abs_nonneg (L x)]
        · rw [min_eq_left h1, log_one, neg_zero]
          linarith [neg_abs_le (L x)]
      · rw [Set.indicator_of_notMem hxt, add_zero]
        simp only [hf_def, hxt, ite_false, ENNReal.coe_toNNReal_eq_toReal]
        exact hgL.le
    have hbound : Integrable (fun x ↦ L x + (Set.Iio (-t)).indicator (fun x ↦ |L x|) x) P :=
      hllr.add (hllr.abs.indicator measurableSet_Iio)
    have hllrQ' : Integrable (llr P Q') P := TauCeti.integrable_llr_of_ae_le hacQ' hbound hle
    rw [klDiv_of_ac_of_integrable hacQ' hllrQ']
    simp only [probReal_univ, add_sub_cancel_right]
    refine ENNReal.ofReal_le_ofReal ((integral_mono_ae hllrQ' hbound hle).trans_eq ?_)
    rw [integral_add hllr (hllr.abs.indicator measurableSet_Iio),
      integral_indicator measurableSet_Iio]

/-- [INC-P004, Lemma `lem:class`] The constant does not depend on the moment class: for `r ≥ 0`,
`P ∈ ℳ_r = 𝒮_r \ {δ_1}` and every level `μ`, `𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)`. The paper takes
`r ≥ 1` and `μ < 1`; neither is needed here. Since `ℳ_r ⊆ 𝒮`, only `≤` needs a proof: the
competitors `Q_t` of `exists_mem_klDiv_le`, with `t → ∞`. -/
theorem dInf_moment_eq {r : ℝ} (hr : 0 ≤ r) {P : Measure ℝ}
    (hP : P ∈ semiBoundedMomentLaws r \ {Measure.dirac 1}) (μ : ℝ) :
    LMLExplore.Bandits.dInf (semiBoundedMomentLaws r \ {Measure.dirac 1}) P μ =
      LMLExplore.Bandits.dInf semiBoundedLaws P μ := by
  refine le_antisymm (LMLExplore.Bandits.le_dInf_iff.mpr fun Q hQ hμQ ↦ ?_)
    (LMLExplore.Bandits.dInf_anti fun Q hQ ↦ hQ.1.1)
  by_cases hPQ : klDiv P Q = ∞
  · rw [hPQ]
    exact le_top
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hPQ
  have := hP.1.1.1
  have := hQ.1
  have hKL : klDiv P Q = ENNReal.ofReal (∫ x, llr P Q x ∂P) := by
    rw [klDiv_of_ac_of_integrable hac hllr]
    simp
  -- the integrals of `|log dP/dQ|` over `(-∞, -n)` tend to `0`
  have hempty : ⋂ n : ℕ, Set.Iio (-(n : ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    have : x < -(n : ℝ) := Set.mem_iInter.mp hx n
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ∫ x in Set.Iio (-(n : ℝ)), |llr P Q x| ∂P) atTop (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (μ := P) (f := fun x ↦ |llr P Q x|)
      (s := fun n : ℕ ↦ Set.Iio (-(n : ℝ))) (fun _ ↦ measurableSet_Iio)
      (fun n m hnm ↦ Set.Iio_subset_Iio (neg_le_neg (Nat.cast_le.mpr hnm)))
      ⟨0, hllr.abs.integrableOn⟩
    simpa [hempty] using this
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ :=
    (htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε by exact_mod_cast hε))).exists
  obtain ⟨Q', hQ', hmean, hKL'⟩ := exists_mem_klDiv_le hr hP hQ hPQ n
  calc LMLExplore.Bandits.dInf _ P μ ≤ klDiv P Q' :=
        LMLExplore.Bandits.dInf_le hQ' (hμQ.trans_le hmean)
    _ ≤ _ := hKL'
    _ ≤ ENNReal.ofReal (∫ x, llr P Q x ∂P) + ENNReal.ofReal ε :=
        ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hn.le))
    _ = klDiv P Q + ε := by rw [hKL, ENNReal.ofReal_coe_nnreal]

end Incognita.P004
