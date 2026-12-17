/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.LargestAtom
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P005, `lem:weak`: weak duality

Proof of the frozen statement `Incognita.Statements.P005.weak_duality` ([INC-P005, Lemma
`lem:weak`]): for a law `R`, `Q ∈ 𝒢` with `KL(R, Q) < ∞` and `λ ∈ Λ`, the positive part of
`log h_λ` is `R`-integrable and `E_R log h_λ(Y) ≤ KL(R, Q)`.

Both parts come from the variational formula of the relative entropy (TauCeti's
`ofReal_integral_sub_integral_exp_sub_one_le_klDiv` and its version on a set,
`ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv`) and from
`∫ h_λ dQ = 1 + λ₂ ∫ φ_κ dQ ≤ 1` (`integral_kurtDualIntegrand_le_one`), instead of the paper's
density `ρ = dR/dQ` and Jensen's inequality (the same argument: the variational formula is the
Jensen step written for every test function).

* The positive part (`lintegral_ofReal_log_kurtDualIntegrand_le`): for the truncations
  `g_n = min ((log h_λ)⁺) n`, bounded, `∫ g_n dR ≤ KL(R, Q) + ∫ (e^{g_n} - 1) dQ ≤ KL(R, Q) + 1`,
  since `e^{g_n} - 1 ≤ h_λ`; monotone convergence gives `∫ (log h_λ)⁺ dR ≤ KL(R, Q) + 1`.
* The inequality: if the negative part has an infinite integral, the objective is `-∞`.
  Otherwise `h_λ > 0` `R`-almost everywhere, `log h_λ` is `R`-integrable, and the variational
  formula on `{h_λ > 0}` gives `E_R log h_λ ≤ KL(R, Q) + ∫ (1_{h_λ > 0} h_λ - 1) dQ ≤ KL(R, Q)`.
-/

@[expose] public section

open MeasureTheory InformationTheory Set

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `h_λ` is continuous. -/
lemma continuous_kurtDualIntegrand (κ : ℝ) (lam : ℝ × ℝ) :
    Continuous (kurtDualIntegrand κ lam) := by
  unfold kurtDualIntegrand kurtQuartic
  fun_prop

/-- `h_λ` is integrable against a law of `𝒢` (a polynomial of degree `4`). -/
lemma integrable_kurtDualIntegrand {κ : ℝ} {Q : Measure ℝ} (hQ : Q ∈ normalisedKurtosisLaws κ)
    (lam : ℝ × ℝ) : Integrable (kurtDualIntegrand κ lam) Q := by
  obtain ⟨hprob, h4, -, -⟩ := hQ
  have h1 : Integrable (fun y : ℝ ↦ y) Q := by
    simpa using integrable_sub_pow h4 0 (k := 1) (by norm_num)
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) Q := by
    simpa using integrable_sub_pow h4 0 (k := 2) (by norm_num)
  have hφ : Integrable (kurtQuartic κ) Q :=
    (h4.sub (h2.const_mul (2 * κ))).add (integrable_const κ)
  exact ((integrable_const 1).add (h1.const_mul lam.1)).add (hφ.const_mul lam.2)

/-- For `Q ∈ 𝒢` and `λ₂ ≥ 0`, `∫ h_λ dQ = 1 + λ₁ · 0 + λ₂ ∫ φ_κ dQ ≤ 1`. -/
lemma integral_kurtDualIntegrand_le_one {κ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ normalisedKurtosisLaws κ) {lam : ℝ × ℝ} (hl : 0 ≤ lam.2) :
    ∫ y, kurtDualIntegrand κ lam y ∂Q ≤ 1 := by
  obtain ⟨hprob, h4, hmean, hφle⟩ := hQ
  have h1 : Integrable (fun y : ℝ ↦ y) Q := by
    simpa using integrable_sub_pow h4 0 (k := 1) (by norm_num)
  have hφ : Integrable (kurtQuartic κ) Q := by
    have h2 : Integrable (fun y : ℝ ↦ y ^ 2) Q := by
      simpa using integrable_sub_pow h4 0 (k := 2) (by norm_num)
    exact (h4.sub (h2.const_mul (2 * κ))).add (integrable_const κ)
  have : ∫ y, kurtDualIntegrand κ lam y ∂Q =
      1 + lam.1 * ∫ y, y ∂Q + lam.2 * ∫ y, kurtQuartic κ y ∂Q := by
    have ha : Integrable (fun y : ℝ ↦ 1 + lam.1 * y) Q := (integrable_const 1).add (h1.const_mul _)
    simp only [kurtDualIntegrand]
    rw [integral_add ha (hφ.const_mul lam.2), integral_add (integrable_const 1) (h1.const_mul _),
      integral_const_mul, integral_const_mul]
    simp
  rw [this, hmean]
  nlinarith

/-- For `a ∈ ℝ`, `(a)⁺ = sup_n min (a⁺) n` in `ℝ≥0∞`. -/
lemma ofReal_eq_iSup_min (a : ℝ) :
    ENNReal.ofReal a = ⨆ n : ℕ, ENNReal.ofReal (min (max a 0) (n : ℝ)) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge (max a 0)
    refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
    rw [min_eq_left hn]
    exact le_max_left _ _
  · rw [ENNReal.ofReal_le_ofReal_iff']
    rcases le_total a 0 with ha | ha
    · right
      rw [max_eq_right ha]
      exact min_le_left _ _
    · left
      exact (min_le_left _ _).trans (max_eq_left ha).le

/-- [INC-P005, Lemma `lem:weak`, the positive part] For a law `R`, `Q ∈ 𝒢` and `λ ∈ Λ`,
`∫ (log h_λ)⁺ dR ≤ KL(R, Q) + 1`: the variational formula for the truncations
`g_n = min ((log h_λ)⁺) n`, with `e^{g_n} - 1 ≤ h_λ` and `∫ h_λ dQ ≤ 1`, then monotone
convergence. -/
lemma lintegral_ofReal_log_kurtDualIntegrand_le {κ : ℝ} (R : Measure ℝ) [IsProbabilityMeasure R]
    {Q : Measure ℝ} (hQ : Q ∈ normalisedKurtosisLaws κ) {lam : ℝ × ℝ}
    (hlam : lam ∈ kurtDualSet κ) :
    ∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂R ≤ klDiv R Q + 1 := by
  have := hQ.1
  set H := kurtDualIntegrand κ lam with hH
  have hHm : Measurable H := (continuous_kurtDualIntegrand κ lam).measurable
  set g : ℕ → ℝ → ℝ := fun n y ↦ min (max (Real.log (H y)) 0) n with hg
  have hgm (n : ℕ) : Measurable (g n) := by
    simp only [hg]
    fun_prop
  have hg0 (n : ℕ) (y : ℝ) : 0 ≤ g n y := le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hgn (n : ℕ) (y : ℝ) : g n y ≤ n := min_le_right _ _
  have hgi (n : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] : Integrable (g n) ν :=
    Integrable.of_bound (hgm n).aestronglyMeasurable n (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n y)]
      exact hgn n y)
  have hegi (n : ℕ) : Integrable (fun y ↦ Real.exp (g n y)) Q :=
    Integrable.of_bound (by fun_prop) (Real.exp n) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (hgn n y))
  -- `e^{g_n} - 1 ≤ h_λ`
  have hexp (n : ℕ) (y : ℝ) : Real.exp (g n y) - 1 ≤ H y := by
    have hHy : 0 ≤ H y := hlam.2 y
    rcases hHy.eq_or_lt with h0 | hpos
    · have : g n y = 0 := by simp [hg, ← h0]
      rw [this, Real.exp_zero]
      linarith
    have : Real.exp (g n y) ≤ Real.exp (max (Real.log (H y)) 0) :=
      Real.exp_le_exp.2 (min_le_left _ _)
    rcases le_total (Real.log (H y)) 0 with hl | hl
    · rw [max_eq_right hl, Real.exp_zero] at this
      linarith
    · rw [max_eq_left hl, Real.exp_log hpos] at this
      linarith
  have hHi := integrable_kurtDualIntegrand hQ lam
  have hH1 := integral_kurtDualIntegrand_le_one hQ hlam.1
  -- the variational formula for `g_n`
  have hn (n : ℕ) : ∫⁻ y, ENNReal.ofReal (g n y) ∂R ≤ klDiv R Q + 1 := by
    have hDV := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv (μ := R) (ν := Q)
      (hgi n) (hegi n)
    have hle : ∫ y, (Real.exp (g n y) - 1) ∂Q ≤ 1 :=
      (integral_mono ((hegi n).sub (integrable_const 1)) hHi (hexp n)).trans hH1
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (.of_forall (hg0 n))]
    calc ENNReal.ofReal (∫ y, g n y ∂R)
        ≤ ENNReal.ofReal ((∫ y, g n y ∂R - ∫ y, (Real.exp (g n y) - 1) ∂Q) + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ y, g n y ∂R - ∫ y, (Real.exp (g n y) - 1) ∂Q) + ENNReal.ofReal 1 :=
          ENNReal.ofReal_add_le
      _ ≤ klDiv R Q + 1 := by
          rw [ENNReal.ofReal_one]
          gcongr
  -- monotone convergence
  have hmono : Monotone fun n y ↦ ENNReal.ofReal (g n y) := fun n m hnm y ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm))
  calc ∫⁻ y, ENNReal.ofReal (Real.log (H y)) ∂R
      = ∫⁻ y, ⨆ n : ℕ, ENNReal.ofReal (g n y) ∂R := by
        congr 1
        funext y
        exact ofReal_eq_iSup_min _
    _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (g n y) ∂R :=
        lintegral_iSup (fun n ↦ (hgm n).ennreal_ofReal) hmono
    _ ≤ klDiv R Q + 1 := iSup_le hn

/-- [INC-P005, Lemma `lem:weak`] Let `κ > 1`, `R` the law of `Y`, `Q ∈ 𝒢` with `KL(R, Q) < ∞`, and
`λ ∈ Λ`. Then the positive part of `log h_λ(Y)` is `R`-integrable, and
`E_R log h_λ(Y) ≤ KL(R, Q)`.

The positive part is `lintegral_ofReal_log_kurtDualIntegrand_le`. If the negative part has an
infinite integral, the objective is `-∞`; otherwise `h_λ > 0` `R`-almost everywhere, `log h_λ` is
`R`-integrable, and the variational formula on `{h_λ > 0}` (TauCeti's
`ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv`) gives
`E_R log h_λ ≤ KL(R, Q) + ∫ (1_{h_λ > 0} h_λ - 1) dQ ≤ KL(R, Q)`. The hypothesis `κ > 1` is not
used. -/
@[nolint unusedArguments]
theorem weak_duality {κ : ℝ} (_hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R]
    {Q : MeasureTheory.Measure ℝ} (hQ : Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ)
    (hRQ : InformationTheory.klDiv R Q < ⊤)
    {lam : ℝ × ℝ} (hlam : lam ∈ Incognita.StochasticBandits.kurtDualSet κ) :
    ∫⁻ y, ENNReal.ofReal
        (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤ ∧
      Incognita.StochasticBandits.kurtDualObjective κ R lam ≤
        ((InformationTheory.klDiv R Q : ENNReal) : EReal) := by
  have := hQ.1
  set H := kurtDualIntegrand κ lam with hH
  have hHm : Measurable H := (continuous_kurtDualIntegrand κ lam).measurable
  have hA : ∫⁻ y, ENNReal.ofReal (Real.log (H y)) ∂R < ⊤ :=
    (lintegral_ofReal_log_kurtDualIntegrand_le R hQ hlam).trans_lt
      (ENNReal.add_lt_top.2 ⟨hRQ, ENNReal.one_lt_top⟩)
  refine ⟨hA, ?_⟩
  set B := ∫⁻ y, (if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y))) ∂R with hB_def
  have hobj : kurtDualObjective κ R lam =
      ((∫⁻ y, ENNReal.ofReal (Real.log (H y)) ∂R : ℝ≥0∞) : EReal) - (B : EReal) := rfl
  rw [hobj]
  by_cases hB : B = ∞
  · rw [hB, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  -- `h_λ > 0` almost everywhere, and `log h_λ` is integrable
  have hBm : Measurable fun y ↦ if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y)) :=
    Measurable.ite (measurableSet_le hHm measurable_const) measurable_const (by fun_prop)
  have hpos : ∀ᵐ y ∂R, 0 < H y := by
    filter_upwards [ae_lt_top' hBm.aemeasurable hB] with y hy
    by_contra hle
    rw [ite_eq_left (not_lt.1 hle)] at hy
    exact lt_irrefl _ hy
  have hB' : B = ∫⁻ y, ENNReal.ofReal (-Real.log (H y)) ∂R :=
    lintegral_congr_ae (by
      filter_upwards [hpos] with y hy
      rw [ite_eq_right (not_le.2 hy)])
  have hfm : Measurable fun y ↦ Real.log (H y) := by fun_prop
  have hf : Integrable (fun y ↦ Real.log (H y)) R := by
    have hmax (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
    have hp : Integrable (fun y ↦ max (Real.log (H y)) 0) R :=
      ⟨(hfm.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ le_max_right _ _)).2 (by
          refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y ↦ ?_)) hA
          exact hmax _)⟩
    have hn : Integrable (fun y ↦ max (-Real.log (H y)) 0) R :=
      ⟨(hfm.neg.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ le_max_right _ _)).2 (by
          refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y ↦ ?_))
            (hB' ▸ lt_top_iff_ne_top.2 hB)
          exact hmax _)⟩
    refine (hp.sub hn).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]
    exact max_zero_sub_max_neg_zero_eq_self _
  -- the variational formula on `{h_λ > 0}`
  set s : Set ℝ := {y | 0 < H y} with hs
  have hsm : MeasurableSet s := measurableSet_lt measurable_const hHm
  have hind : s.indicator (fun y ↦ Real.exp (Real.log (H y))) = s.indicator H :=
    indicator_congr fun y hy ↦ Real.exp_log hy
  have hHi := integrable_kurtDualIntegrand hQ lam
  have hie : Integrable (s.indicator fun y ↦ Real.exp (Real.log (H y))) Q := by
    rw [hind]
    exact hHi.indicator hsm
  have hDV := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := R) (ν := Q) (s := s) hpos hf hie
  have hle : ∫ y, (s.indicator (fun y ↦ Real.exp (Real.log (H y))) y - 1) ∂Q ≤ 0 := by
    rw [hind]
    have h1 := integral_kurtDualIntegrand_le_one hQ hlam.1
    have hmono : ∫ y, (s.indicator H y - 1) ∂Q ≤ ∫ y, (H y - 1) ∂Q :=
      integral_mono ((hHi.indicator hsm).sub (integrable_const 1)) (hHi.sub (integrable_const 1))
        fun y ↦ by
          by_cases hy : y ∈ s
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy]
            linarith [hlam.2 y]
    rw [integral_sub hHi (integrable_const 1), integral_const, probReal_univ, one_smul] at hmono
    linarith
  have hKL : ENNReal.ofReal (∫ y, Real.log (H y) ∂R) ≤ klDiv R Q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hDV
  -- the objective is `E_R log h_λ`
  have hBne : ∫⁻ y, ENNReal.ofReal (-Real.log (H y)) ∂R ≠ ∞ := hB' ▸ hB
  rw [hB', ← EReal.coe_ennreal_toReal hA.ne, ← EReal.coe_ennreal_toReal hBne, ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  calc ((∫ y, Real.log (H y) ∂R : ℝ) : EReal)
      ≤ ((max (∫ y, Real.log (H y) ∂R) 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (le_max_left _ _)
    _ = ((ENNReal.ofReal (∫ y, Real.log (H y) ∂R) : ℝ≥0∞) : EReal) := EReal.coe_ennreal_ofReal.symm
    _ ≤ ((klDiv R Q : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hKL

end Incognita.P005
