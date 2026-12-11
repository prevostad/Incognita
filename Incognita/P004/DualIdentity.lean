/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.DualMaximiser
public import Incognita.P004.KInf
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P004, Lemma `lem:optimizer`(c): the value of the dual function at a maximiser

For `P ∈ 𝒮`, `m(P) < μ < 1` and a maximiser `λ⋆` of the dual function `L` on `[0, 1/(1 - μ)]`,
the variable `V = log (1 - λ⋆ (X - μ))` is integrable and `E V = 𝒦_inf(P, μ)`: the dual formula
of [HT15, Theorem 2] (the paper's cited node `cite:HT15-thm2`) at a maximiser, proved here.

* `ofReal_integral_log_le_dInf`: weak duality, `E_P log (1 - λ (X - μ)) ≤ 𝒦_inf(P, μ)` for
  `λ ∈ [0, 1/(1 - μ)]` once the argument is positive almost surely and the logarithm integrable
  (the variational formula of the relative entropy, TauCeti's
  `ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv`, with `e^f = 1 - λ (x - μ)`).
* `exists_mem_le_integral_id_klDiv_le`: the competitor `G⋆ = g P + (1 - E_P g) δ_1`,
  `g(x) = 1/(1 - λ (x - μ))`, of [INC-P004, proof of Lemma `lem:class`, Steps 2–4]: a law of `𝒮`
  of mean at least `μ` with `KL(P ‖ G⋆) ≤ E_P log (1 - λ (X - μ))`, under the first-order
  conditions of `dual_maximiser`.
* `dInf_le_ofReal_integral_log`: the reverse inequality, after a mixture of `G⋆` with `δ_1`.
* `Incognita.P004.dual_log_integrable` ([INC-P004, Lemma `lem:optimizer`(c)]).

The paper takes the identity `max L = 𝒦_inf(P, μ)` from [HT15, Theorem 2]; here both inequalities
are proved at the given maximiser, from `dual_maximiser` alone, so no existence of a maximiser,
continuity or concavity of `L` is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set LMLExplore.Bandits

open scoped ENNReal NNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- Weak duality: for `P ∈ 𝒮`, `λ ≥ 0` with `λ (1 - μ) ≤ 1`, the argument `1 - λ (x - μ)` positive
`P`-almost surely and its logarithm integrable, `E_P log (1 - λ (X - μ)) ≤ 𝒦_inf(P, μ)`. For a
competitor `G ∈ 𝒮` of mean `> μ`, the variational formula with `f = log (1 - λ (x - μ))` gives
`KL(P ‖ G) ≥ E_P f - E_G[1_{f > -∞} e^f - 1] ≥ E_P f + λ (m(G) - μ)`. -/
lemma ofReal_integral_log_le_dInf (hP : P ∈ semiBoundedLaws) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam * (1 - μ) ≤ 1) (hpos : ∀ᵐ x ∂P, 0 < 1 - lam * (x - μ))
    (hi : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P) :
    ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) ≤ dInf semiBoundedLaws P μ := by
  have := hP.1
  refine le_dInf_iff.mpr fun G hG hGm ↦ ?_
  have := hG.1
  set s : Set ℝ := {x | 0 < 1 - lam * (x - μ)} with hs
  have hsm : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have hind : s.indicator (fun x ↦ Real.exp (Real.log (1 - lam * (x - μ)))) =
      s.indicator (fun x ↦ 1 - lam * (x - μ)) :=
    indicator_congr fun x hx ↦ Real.exp_log hx
  have hGi : Integrable (fun x : ℝ ↦ x) G := hG.2.2
  have hlin : Integrable (fun x ↦ 1 - lam * (x - μ)) G :=
    (integrable_const 1).sub ((hGi.sub (integrable_const μ)).const_mul lam)
  have hie : Integrable (s.indicator fun x ↦ Real.exp (Real.log (1 - lam * (x - μ)))) G := by
    rw [hind]
    exact hlin.indicator hsm
  have hDV := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := P) (ν := G) (s := s) hpos hi hie
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  have h1 : ∫ x, (s.indicator (fun x ↦ Real.exp (Real.log (1 - lam * (x - μ)))) x - 1) ∂G ≤
      ∫ x, (1 - lam * (x - μ) - 1) ∂G := by
    refine integral_mono_ae (hie.sub (integrable_const 1)) (hlin.sub (integrable_const 1)) ?_
    filter_upwards [hG.2.1] with x hx
    rw [hind]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs]
      have := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl0 hx
      linarith
  have h2 : ∫ x, (1 - lam * (x - μ) - 1) ∂G = -(lam * (∫ x, x ∂G - μ)) := by
    have : (fun x : ℝ ↦ 1 - lam * (x - μ) - 1) = fun x ↦ -(lam * (x - μ)) := by
      funext x
      ring
    rw [this, integral_neg, integral_const_mul, integral_sub hGi (integrable_const μ),
      integral_const, probReal_univ, one_smul]
  have h3 : 0 ≤ lam * (∫ x, x ∂G - μ) := mul_nonneg hl0 (by
    have : μ < ∫ x, id x ∂G := hGm
    simp only [id] at this
    linarith)
  linarith

/-- [INC-P004, proof of Lemma `lem:class`, Steps 2–4: the law `G⋆`] Let `P ∈ 𝒮`, `μ < 1` and
`λ > 0` with `λ (1 - μ) ≤ 1`, such that `1 - λ (x - μ) > 0` `P`-almost surely,
`c = E_P[1/(1 - λ (X - μ))] ≤ 1`, with `c = 1` when `λ (1 - μ) < 1`, and the logarithm
`log (1 - λ (x - μ))` is integrable (the conclusions of `dual_maximiser`). Then the law
`G⋆ = g P + (1 - c) δ_1`, `g(x) = 1/(1 - λ (x - μ))`, belongs to `𝒮`, has mean at least `μ`
(it is `μ + (1 - c)(1 - μ - 1/λ) = μ`), and `KL(P ‖ G⋆) ≤ E_P log (1 - λ (X - μ))`, since
`dP/dG⋆ ≤ 1/g`. -/
lemma exists_mem_le_integral_id_klDiv_le (hP : P ∈ semiBoundedLaws) {lam : ℝ} (hl : 0 < lam)
    (hl1 : lam * (1 - μ) ≤ 1) (hpos : ∀ᵐ x ∂P, 0 < 1 - lam * (x - μ))
    (hc : ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P ≤ 1)
    (hc1 : lam * (1 - μ) < 1 → ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P = 1)
    (hi : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P) :
    ∃ Q ∈ semiBoundedLaws, μ ≤ Q[id] ∧
      klDiv P Q ≤ ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) := by
  have := hP.1
  set C := ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P with hC
  have hCtop : C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  set g : ℝ → ℝ := fun x ↦ (1 - lam * (x - μ))⁻¹ with hg
  have hgm : Measurable g := by
    simp only [hg]
    fun_prop
  have hg0 : ∀ᵐ x ∂P, 0 < g x := by
    filter_upwards [hpos] with x hx
    exact inv_pos.mpr hx
  have hgC : ∫⁻ x, ENNReal.ofReal (g x) ∂P = C :=
    lintegral_congr_ae (by
      filter_upwards [hpos] with x hx
      exact ENNReal.ofReal_inv_of_pos hx)
  have hgi : Integrable g P :=
    ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hg0.mono fun _ hx ↦ hx.le)).mpr
      (hgC ▸ hc.trans_lt ENNReal.one_lt_top)⟩
  have hgint : ∫ x, g x ∂P = C.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (hg0.mono fun _ hx ↦ hx.le) hgm.aestronglyMeasurable,
      hgC]
  -- the measure `G⋆ = g P + (1 - c) δ_1`
  set fN : ℝ → ℝ≥0 := fun x ↦ (g x).toNNReal with hfN
  have hfNm : Measurable fN := hgm.real_toNNReal
  set R := P.withDensity (fun x ↦ (fN x : ℝ≥0∞)) with hR
  have hRuniv : R univ = C := by
    rw [hR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hgC]
    rfl
  set Q := R + (1 - C) • Measure.dirac (1 : ℝ) with hQ
  have hQuniv : Q univ = 1 := by
    rw [hQ, add_apply, smul_apply, hRuniv, measure_univ, smul_eq_mul, mul_one,
      add_tsub_cancel_of_le hc]
  have hQprob : IsProbabilityMeasure Q := ⟨hQuniv⟩
  have hw : 1 - C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  -- `(x - μ) g(x) = (g(x) - 1)/λ` where `g` is finite
  have hxg : ∀ᵐ x ∂P, fN x • x = (g x - 1) / lam + μ * g x := by
    filter_upwards [hpos] with x hx
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_pos.mpr hx).le]
    simp only [hg]
    field_simp
    ring
  have hxgi : Integrable (fun x ↦ fN x • x) P :=
    (((hgi.sub (integrable_const 1)).div_const lam).add (hgi.const_mul μ)).congr
      (hxg.mono fun x hx ↦ hx.symm)
  have hRi : Integrable id R := (integrable_withDensity_iff_integrable_smul hfNm).mpr hxgi
  have hdi : Integrable id ((1 - C) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure hw
  have hQS : Q ∈ semiBoundedLaws := by
    refine ⟨hQprob, ?_, hRi.add_measure hdi⟩
    rw [hQ, ae_add_measure_iff]
    exact ⟨(withDensity_absolutelyContinuous P _).ae_le hP.2.1,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Iic).2 le_rfl) _⟩
  refine ⟨Q, hQS, ?_, ?_⟩
  · -- the mean is `μ`
    have hA : Integrable (fun x ↦ (g x - 1) / lam) P := (hgi.sub (integrable_const 1)).div_const lam
    have hB : Integrable (fun x ↦ μ * g x) P := hgi.const_mul μ
    have hmean : Q[id] = (C.toReal - 1) / lam + μ * C.toReal + (1 - C.toReal) := by
      rw [hQ, integral_add_measure hRi hdi, integral_smul_measure, integral_dirac, hR,
        integral_withDensity_eq_integral_smul hfNm]
      simp only [id]
      rw [integral_congr_ae hxg,
        integral_add hA hB,
        integral_div, integral_sub hgi (integrable_const 1), integral_const_mul, hgint,
        ENNReal.toReal_sub_of_le hc ENNReal.one_ne_top]
      simp
    rw [hmean]
    rcases hl1.lt_or_eq with h | h
    · rw [hc1 h, ENNReal.toReal_one]
      simp
    · have hlam : 1 / lam = 1 - μ := by
        field_simp
        linarith
      have hCle : C.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (hc.trans_eq ENNReal.ofReal_one.symm)
      have : (C.toReal - 1) / lam = (C.toReal - 1) * (1 - μ) := by
        rw [← hlam]
        ring
      rw [this]
      nlinarith
  · -- the relative entropy: `dP/dG⋆ ≤ 1/g`
    have hfN0 : ∀ᵐ x ∂P, fN x ≠ 0 := by
      filter_upwards [hg0] with x hx
      simp only [hfN, ne_eq, Real.toNNReal_eq_zero, not_le]
      exact hx
    have hRQ : R ≤ Q := Measure.le_add_right le_rfl
    have hPQ : P ≪ Q := (withDensity_absolutelyContinuous' hfNm.coe_nnreal_ennreal.aemeasurable
      (hfN0.mono fun x hx ↦ ENNReal.coe_ne_zero.mpr hx)).trans
      (Measure.absolutelyContinuous_of_le hRQ)
    have hllr : ∀ᵐ x ∂P, llr P Q x ≤ Real.log (1 - lam * (x - μ)) := by
      filter_upwards [ae_llr_le_neg_log_of_withDensity_le hfNm hfN0 hRQ, hg0] with x hx hxg
      rw [hfN, Real.coe_toNNReal _ hxg.le, hg, Real.log_inv, neg_neg] at hx
      exact hx
    have hintQ : Integrable (llr P Q) P := TauCeti.integrable_llr_of_ae_le hPQ hi hllr
    rw [klDiv_of_ac_of_integrable hPQ hintQ]
    simp only [probReal_univ, add_sub_cancel_right]
    exact ENNReal.ofReal_le_ofReal (integral_mono_ae hintQ hi hllr)

/-- The reverse of weak duality at a point satisfying the first-order conditions of
`dual_maximiser`: `𝒦_inf(P, μ) ≤ E_P log (1 - λ (X - μ))`, by the law `G⋆` of
`exists_mem_le_integral_id_klDiv_le` mixed with `δ_1` (mean `> μ`, cost `log (1/(1 - u))`). -/
lemma dInf_le_ofReal_integral_log (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {lam : ℝ}
    (hl : 0 < lam) (hl1 : lam * (1 - μ) ≤ 1) (hpos : ∀ᵐ x ∂P, 0 < 1 - lam * (x - μ))
    (hc : ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P ≤ 1)
    (hc1 : lam * (1 - μ) < 1 → ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P = 1)
    (hi : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P) :
    dInf semiBoundedLaws P μ ≤ ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) := by
  have := hP.1
  obtain ⟨Q, hQ, hQm, hkl⟩ := exists_mem_le_integral_id_klDiv_le hP hl hl1 hpos hc hc1 hi
  have := hQ.1
  have hδ := dirac_mem_semiBoundedLaws (le_refl (1 : ℝ))
  refine le_of_forall_le_add_neg_log one_pos fun u hu0 _ hu1 ↦ ?_
  have hmean : μ < ((1 - u) • Q + u • Measure.dirac (1 : ℝ))[id] := by
    rw [integral_id_smul_add_smul hQ hδ hu1.le, integral_dirac, id]
    have hu : (0 : ℝ) < u := hu0
    have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast hu1.le
    nlinarith [mul_pos hu (sub_pos.mpr hμ), mul_nonneg (sub_nonneg.mpr hu1') (sub_nonneg.mpr hQm)]
  calc dInf semiBoundedLaws P μ ≤ klDiv P ((1 - u) • Q + u • Measure.dirac (1 : ℝ)) :=
        dInf_le (smul_add_smul_mem_semiBoundedLaws hQ hδ hu1.le) hmean
    _ ≤ klDiv P Q + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)) :=
        klDiv_smul_add_smul_le_add _ hu1
    _ ≤ _ := by gcongr

/-- [INC-P004, Lemma `lem:optimizer`(c)] Let `P ∈ 𝒮` and `m(P) < μ < 1`, `λ_max = 1/(1-μ)` and
`L(λ) = E_P log (1 - λ (X - μ))`. For every maximiser `λ⋆` of `L` on `[0, λ_max]`, the variable
`V = log (1 - λ⋆ (X - μ))`, for `X ∼ P`, satisfies `E e^{-V} ≤ 1`, is integrable, and
`E V = 𝒦_inf(P, μ)`.

`L` is `dualObjective P μ`, a maximiser is any `λ⋆ ∈ [0, λ_max]` with `L(λ) ≤ L(λ⋆)` on
`[0, λ_max]`, `V` uses `Real.log` and `𝒦_inf(P, μ)` enters through `ENNReal.toReal`. The identity
`E V = 𝒦_inf(P, μ)` is proved at `λ⋆` (`ofReal_integral_log_le_dInf`,
`dInf_le_ofReal_integral_log`) instead of being taken from [HT15, Theorem 2]. -/
theorem dual_log_integrable {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {lamStar : ℝ}
    (hmem : lamStar ∈ Set.Icc 0 (1 / (1 - μ)))
    (hmax : ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
      Incognita.StochasticBandits.dualObjective P μ lam ≤
        Incognita.StochasticBandits.dualObjective P μ lamStar) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-Real.log (1 - lamStar * (x - μ)))) ∂P ≤ 1 ∧
      MeasureTheory.Integrable (fun x ↦ Real.log (1 - lamStar * (x - μ))) P ∧
      ∫ x, Real.log (1 - lamStar * (x - μ)) ∂P =
        (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have hstar1 : lamStar * (1 - μ) ≤ 1 := (le_div_iff₀ h1μ).mp hmem.2
  obtain ⟨hpos, hle1, hae, hint⟩ := dual_maximiser hP hPμ hμ hmem hmax
  -- `E e^{-V} = E_P[1/(1 - λ⋆ (X - μ))] ≤ 1`
  have hexp : ∫⁻ x, ENNReal.ofReal (Real.exp (-Real.log (1 - lamStar * (x - μ)))) ∂P =
      ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [Real.exp_neg, Real.exp_log hx, ENNReal.ofReal_inv_of_pos hx]
  have h1 := hexp ▸ hle1
  -- `V` is integrable: `|V| ≤ λ⋆ |X - μ| + e^{-V}`
  have hei : Integrable (fun x ↦ Real.exp (-Real.log (1 - lamStar * (x - μ)))) P :=
    ⟨(Measurable.aestronglyMeasurable (by fun_prop)),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (h1.trans_lt ENNReal.one_lt_top)⟩
  have hV : Integrable (fun x ↦ Real.log (1 - lamStar * (x - μ))) P := by
    refine Integrable.mono' (((integrable_abs_sub hP μ).const_mul lamStar).add hei)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hae] with x hx
    rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
    have h3 : 0 ≤ lamStar * |x - μ| := mul_nonneg hmem.1 (abs_nonneg _)
    have h4 := Real.exp_pos (-Real.log (1 - lamStar * (x - μ)))
    constructor
    · have := Real.add_one_le_exp (-Real.log (1 - lamStar * (x - μ)))
      linarith
    · have h5 := Real.log_le_sub_one_of_pos hx
      have h6 : -(lamStar * (x - μ)) ≤ lamStar * |x - μ| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hmem.1
      linarith
  -- `E V = 𝒦_inf(P, μ)`
  have hV0 : 0 ≤ ∫ x, Real.log (1 - lamStar * (x - μ)) ∂P := by
    have h := hmax 0 ⟨le_rfl, by positivity⟩
    rw [dualObjective_zero, dualObjective_eq_integral hae hV] at h
    exact_mod_cast h
  have heq : dInf semiBoundedLaws P μ =
      ENNReal.ofReal (∫ x, Real.log (1 - lamStar * (x - μ)) ∂P) :=
    le_antisymm (dInf_le_ofReal_integral_log hP hμ hpos hstar1 hae hle1
      (fun h ↦ hint ((lt_div_iff₀ h1μ).mpr h)) hV)
      (ofReal_integral_log_le_dInf hP hmem.1 hstar1 hae hV)
  refine ⟨h1, hV, ?_⟩
  rw [heq, ENNReal.toReal_ofReal hV0]

end Incognita.P004
