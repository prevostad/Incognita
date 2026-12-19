/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.FiniteSupport
public import Incognita.P005.NormalisedCompact

/-! # P005, `lem:alllaws`: duality for every law

Proof of the frozen statement `Incognita.Statements.P005.duality_all_laws` ([INC-P005, Lemma
`lem:alllaws`]). Write `C = 2 + (1 + κ)/(κ (κ - 1))` and `G(y) = log C + 4 log (1 + |y|)`, so that
`log h_λ ≤ G` on `ℝ` for every `λ ∈ Λ` (`log_kurtDualIntegrand_le`, from `lem:lambda`(d)).

* Step 1, `E_R log (1 + |Y|) = ∞`: an interior `λ` has `h_λ(y) ≥ δ (1 + |y|)`
  (`exists_mul_le_kurtDualIntegrand`), so the positive part of `E_R log h_λ` is infinite and its
  negative part finite; weak duality (`lem:weak`) then gives `KL(R, Q) = ∞` for every `Q ∈ 𝒢`.
* When `G` is `R`-integrable, `E_R log h_λ = E_R G - ∫⁻ D_λ dR` for `λ ∈ Λ`, with
  `D_λ = G - log h_λ ∈ [0, ∞]` (`kurtDualObjective_eq_sub`). `D` is jointly lower semicontinuous
  in `(λ, y)` (`lowerSemicontinuous_ofReal_sub_log`), so Fatou's lemma makes `λ ↦ ∫⁻ D_λ dR` lower
  semicontinuous (Step 2, the paper's Fatou argument for `G - f_n ≥ 0`).
* Step 3: instead of the empirical laws of an i.i.d. sample, Varadarajan's theorem and Skorokhod's
  representation, the proof uses the deterministic quantisations `R_n = R ∘ q_n⁻¹` of `R`, where
  `q_n(y) → y` takes finitely many values and `|q_n(y)| ≤ |y| + 1` (`exists_quantizer`): `R_n`
  converges weakly to `R` (`tendsto_map_quantizer`), and the coupling of Skorokhod's theorem is
  `(q_n(Y), Y)` on the space of `R` itself. `lem:finite` gives `λ_n ∈ Λ` with
  `𝒦_𝒢(R_n) = E_{R_n} log h_{λ_n}` (`exists_kurtDualObjective_eq_of_finite`); along a subsequence
  `λ_n → λ̄`, and the lower semicontinuity of `𝒦_𝒢` (`lem:lsc`) and Fatou's lemma give
  `𝒦_𝒢(R) ≤ E_R log h_{λ̄}`.
* Step 4 is the paper's: concavity of `log` along the segment from a maximiser to an interior point.
-/

@[expose] public section

open MeasureTheory InformationTheory Set Filter Topology

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-! ### The dominating function and the lower semicontinuous integrand -/

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 2] For `λ ∈ Λ`,
`log h_λ(y) ≤ log C + 4 log (1 + |y|)` with `C = 2 + (1 + κ)/(κ (κ - 1))`: `lem:lambda`(d) and
`1 + y⁴ ≤ (1 + |y|)⁴`. -/
lemma log_kurtDualIntegrand_le {κ : ℝ} (hκ : 1 < κ) {lam : ℝ × ℝ} (hlam : lam ∈ kurtDualSet κ)
    (y : ℝ) :
    Real.log (kurtDualIntegrand κ lam y) ≤
      Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|) := by
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have hC : 1 < 2 + (1 + κ) / (κ * (κ - 1)) := by
    have : 0 < (1 + κ) / (κ * (κ - 1)) := div_pos (by linarith) hb
    linarith
  have hG : 0 ≤ Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|) :=
    add_nonneg (Real.log_nonneg hC.le)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg y])))
  rcases (hlam.2 y).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact hG
  have hle := kurtDualIntegrand_div_le hκ hlam y
  rw [div_le_iff₀ (by positivity)] at hle
  have h4 : 1 + y ^ 4 ≤ (1 + |y|) ^ 4 := by
    have := abs_nonneg y
    nlinarith [sq_abs y, pow_le_pow_left₀ (abs_nonneg y) (le_refl _) 4, sq_nonneg (|y|),
      pow_nonneg this 3]
  calc Real.log (kurtDualIntegrand κ lam y)
      ≤ Real.log ((2 + (1 + κ) / (κ * (κ - 1))) * (1 + |y|) ^ 4) :=
        Real.log_le_log hpos (hle.trans (mul_le_mul_of_nonneg_left h4 (by linarith)))
    _ = _ := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        push_cast
        ring

/-- The integrand `(g, t) ↦ (g - log t)⁺` (`∞` for `t ≤ 0`) is lower semicontinuous on `ℝ × ℝ`.
With `g = G(y)` and `t = h_λ(y)`, it is `D_λ(y) = G(y) - log h_λ(y)` of Step 2 of the proof of
[INC-P005, Lemma `lem:alllaws`]. -/
lemma lowerSemicontinuous_ofReal_sub_log :
    LowerSemicontinuous fun p : ℝ × ℝ ↦
      if p.2 ≤ 0 then ∞ else ENNReal.ofReal (p.1 - Real.log p.2) := by
  rintro ⟨g₀, t₀⟩ a ha
  by_cases ht : t₀ ≤ 0
  · have ha' : a ≠ ∞ := by simp only [ht, ↓reduceIte] at ha; exact ha.ne
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (g₀, t₀), g₀ - 1 < p.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (sub_one_lt g₀))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (g₀, t₀), p.2 < Real.exp (g₀ - 1 - a.toReal) :=
      continuous_snd.continuousAt.eventually
        (gt_mem_nhds (ht.trans_lt (Real.exp_pos _)))
    filter_upwards [h1, h2] with p hp1 hp2
    split_ifs with hp
    · exact lt_top_iff_ne_top.2 ha'
    · change a < _
      rw [ENNReal.lt_ofReal_iff_toReal_lt ha']
      have := Real.log_lt_log (not_le.1 hp) hp2
      rw [Real.log_exp] at this
      linarith
  · rw [not_le] at ht
    have hev : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - Real.log p.2)) =ᶠ[𝓝 (g₀, t₀)]
        fun p : ℝ × ℝ ↦ if p.2 ≤ 0 then ∞ else ENNReal.ofReal (p.1 - Real.log p.2) := by
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds ht)] with p hp
      simp only [not_le.2 hp, ↓reduceIte]
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - Real.log p.2)) (g₀, t₀) :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_fst.sub (continuousAt_snd.log ht.ne'))
    exact (hc.congr hev).lowerSemicontinuousAt a ha

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 2] Let `G ≥ log h_λ` be nonnegative and
`ν`-integrable. Then `E_ν log h_λ = E_ν G - ∫⁻ D_λ dν` in `EReal`, where
`D_λ = G - log h_λ ∈ [0, ∞]` (`∞` where `h_λ ≤ 0`): pointwise,
`(log h_λ)⁺ + D_λ = G + (log h_λ)⁻`. -/
lemma kurtDualObjective_eq_sub {κ : ℝ} (ν : Measure ℝ) {lam : ℝ × ℝ} {G : ℝ → ℝ}
    (hGm : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    (hGle : ∀ y, Real.log (kurtDualIntegrand κ lam y) ≤ G y) (hGi : Integrable G ν) :
    kurtDualObjective κ ν lam = ((ENNReal.ofReal (∫ y, G y ∂ν) : ℝ≥0∞) : EReal) -
      ((∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
        ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam y))) ∂ν : ℝ≥0∞) : EReal) := by
  set H := kurtDualIntegrand κ lam with hH
  have hHm : Measurable H := (continuous_kurtDualIntegrand κ lam).measurable
  set A := ∫⁻ y, ENNReal.ofReal (Real.log (H y)) ∂ν with hA_def
  set B := ∫⁻ y, (if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y))) ∂ν with hB_def
  set L := ∫⁻ y, (if H y ≤ 0 then ∞ else ENNReal.ofReal (G y - Real.log (H y))) ∂ν with hL_def
  set c := ENNReal.ofReal (∫ y, G y ∂ν) with hc_def
  have hpt : ∀ y, ENNReal.ofReal (Real.log (H y)) +
      (if H y ≤ 0 then ∞ else ENNReal.ofReal (G y - Real.log (H y))) =
      ENNReal.ofReal (G y) + (if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y))) := by
    intro y
    by_cases h : H y ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases le_total 0 (Real.log (H y)) with hx | hx
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx), add_zero,
          ← ENNReal.ofReal_add hx (sub_nonneg.2 (hGle y))]
        congr 1
        ring
      · rw [ENNReal.ofReal_of_nonpos hx, zero_add, ← ENNReal.ofReal_add (hG0 y) (neg_nonneg.2 hx),
          sub_eq_add_neg]
  have hsum : A + L = c + B := by
    rw [hA_def, hL_def, ← lintegral_add_left (by fun_prop), lintegral_congr hpt,
      lintegral_add_left hGm.ennreal_ofReal, hc_def,
      ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)]
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hA : A ≠ ∞ := by
    refine ne_top_of_le_ne_top hc ?_
    rw [hc_def, ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)]
    exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hGle y)
  change (A : EReal) - (B : EReal) = (c : EReal) - (L : EReal)
  by_cases hB : B = ∞
  · have hL : L = ∞ := by
      by_contra hL
      have : A + L ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA, hL⟩
      rw [hsum, hB, add_top] at this
      exact this rfl
    rw [hB, hL, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
  · have hL : L ≠ ∞ := by
      intro hL
      have : c + B ≠ ∞ := ENNReal.add_ne_top.2 ⟨hc, hB⟩
      rw [← hsum, hL, add_top] at this
      exact this rfl
    rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
      ← EReal.coe_ennreal_toReal hc, ← EReal.coe_ennreal_toReal hL, ← EReal.coe_sub,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hA hL, ENNReal.toReal_add hc hB] at this
    linarith

/-- Under the hypotheses of `kurtDualObjective_eq_sub`, for `x ∈ [0, ∞]`:
`x ≤ E_ν log h_λ` if and only if `x + ∫⁻ D_λ dν ≤ E_ν G`. -/
lemma coe_le_kurtDualObjective_iff {κ : ℝ} (ν : Measure ℝ) {lam : ℝ × ℝ} {G : ℝ → ℝ}
    (hGm : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    (hGle : ∀ y, Real.log (kurtDualIntegrand κ lam y) ≤ G y) (hGi : Integrable G ν)
    (x : ℝ≥0∞) :
    (x : EReal) ≤ kurtDualObjective κ ν lam ↔
      x + ∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
        ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam y))) ∂ν ≤
        ENNReal.ofReal (∫ y, G y ∂ν) := by
  rw [kurtDualObjective_eq_sub ν hGm hG0 hGle hGi]
  set L := ∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
    ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam y))) ∂ν
  by_cases hL : L = ∞
  · rw [hL, EReal.coe_ennreal_top, EReal.sub_top, add_top, top_le_iff]
    exact ⟨fun h ↦ absurd (le_bot_iff.1 h) (EReal.coe_ennreal_ne_bot x),
      fun h ↦ absurd h ENNReal.ofReal_ne_top⟩
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ennreal_ne_bot _))
      (Or.inl (fun h ↦ hL (EReal.coe_ennreal_eq_top_iff.1 h))), ← EReal.coe_ennreal_add,
      EReal.coe_ennreal_le_coe_ennreal_iff]

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 2] For a continuous `G`, `λ ↦ ∫⁻ D_λ dν` is lower
semicontinuous on `ℝ × ℝ`: `D_λ(y)` is lower semicontinuous in `λ`
(`lowerSemicontinuous_ofReal_sub_log`), and Fatou's lemma. -/
lemma lowerSemicontinuous_lintegral_sub_log {κ : ℝ} (ν : Measure ℝ) {G : ℝ → ℝ}
    (hGc : Continuous G) :
    LowerSemicontinuous fun lam : ℝ × ℝ ↦ ∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
      ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam y))) ∂ν := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro lam
  have hmeas (lam' : ℝ × ℝ) : Measurable fun y ↦ (if kurtDualIntegrand κ lam' y ≤ 0 then ∞ else
      ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam' y))) := by
    have hHm : Measurable (kurtDualIntegrand κ lam') :=
      (continuous_kurtDualIntegrand κ lam').measurable
    exact Measurable.ite (measurableSet_le hHm measurable_const) measurable_const
      (hGc.measurable.sub hHm.log).ennreal_ofReal
  refine (lintegral_mono fun y ↦ ?_).trans (lintegral_liminf_le hmeas)
  have hc : Continuous fun lam' : ℝ × ℝ ↦ (G y, kurtDualIntegrand κ lam' y) := by
    unfold kurtDualIntegrand
    fun_prop
  exact (lowerSemicontinuous_ofReal_sub_log.comp hc).le_liminf lam

/-- If `E_ν log (1 + |Y|) < ∞`, then `log (1 + |y|)` is `ν`-integrable. -/
lemma integrable_log_one_add_abs {ν : Measure ℝ}
    (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν < ⊤) :
    Integrable (fun y ↦ Real.log (1 + |y|)) ν :=
  ⟨(by fun_prop : Measurable fun y : ℝ ↦ Real.log (1 + |y|)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y ↦ Real.log_nonneg (by linarith [abs_nonneg y]))).2 hν⟩

/-- The dominating function `G(y) = log C + 4 log (1 + |y|)` is continuous, nonnegative, and
`ν`-integrable when `E_ν log (1 + |Y|) < ∞`. -/
lemma dominating_properties {κ : ℝ} (hκ : 1 < κ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν < ⊤) :
    Continuous (fun y ↦ Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|)) ∧
      (∀ y, 0 ≤ Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|)) ∧
      Integrable (fun y ↦ Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|)) ν := by
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have hC : 1 ≤ 2 + (1 + κ) / (κ * (κ - 1)) := by
    have : 0 < (1 + κ) / (κ * (κ - 1)) := div_pos (by linarith) hb
    linarith
  refine ⟨continuous_const.add (continuous_const.mul
      ((by fun_prop : Continuous fun y : ℝ ↦ 1 + |y|).log fun y ↦ by positivity)),
    fun y ↦ add_nonneg (Real.log_nonneg hC)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg y]))),
    (integrable_const _).add ((integrable_log_one_add_abs hν).const_mul 4)⟩

/-- Where both parts of `E_ν log h_λ` are finite, `h_λ > 0` `ν`-almost everywhere, `log h_λ` is
`ν`-integrable and `E_ν log h_λ` is its Bochner integral. -/
lemma kurtDualObjective_eq_integral {κ : ℝ} (ν : Measure ℝ) {lam : ℝ × ℝ}
    (hA : ∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂ν ≠ ∞)
    (hB : ∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (kurtDualIntegrand κ lam y))) ∂ν ≠ ∞) :
    (∀ᵐ y ∂ν, 0 < kurtDualIntegrand κ lam y) ∧
      Integrable (fun y ↦ Real.log (kurtDualIntegrand κ lam y)) ν ∧
      kurtDualObjective κ ν lam = ((∫ y, Real.log (kurtDualIntegrand κ lam y) ∂ν : ℝ) : EReal) := by
  set H := kurtDualIntegrand κ lam with hH
  have hHm : Measurable H := (continuous_kurtDualIntegrand κ lam).measurable
  have hBm : Measurable fun y ↦ if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y)) :=
    Measurable.ite (measurableSet_le hHm measurable_const) measurable_const (by fun_prop)
  have hpos : ∀ᵐ y ∂ν, 0 < H y := by
    filter_upwards [ae_lt_top' hBm.aemeasurable hB] with y hy
    by_contra hle
    rw [ite_eq_left (not_lt.1 hle)] at hy
    exact lt_irrefl _ hy
  have hB' : ∫⁻ y, (if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y))) ∂ν =
      ∫⁻ y, ENNReal.ofReal (-Real.log (H y)) ∂ν :=
    lintegral_congr_ae (by
      filter_upwards [hpos] with y hy
      rw [ite_eq_right (not_le.2 hy)])
  have hfm : Measurable fun y ↦ Real.log (H y) := by fun_prop
  have hmax (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have hf : Integrable (fun y ↦ Real.log (H y)) ν := by
    have hp : Integrable (fun y ↦ max (Real.log (H y)) 0) ν :=
      ⟨(hfm.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ le_max_right _ _)).2 (by
          refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y ↦ ?_)) (lt_top_iff_ne_top.2 hA)
          exact hmax _)⟩
    have hn : Integrable (fun y ↦ max (-Real.log (H y)) 0) ν :=
      ⟨(hfm.neg.max measurable_const).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ le_max_right _ _)).2 (by
          refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y ↦ ?_))
            (hB' ▸ lt_top_iff_ne_top.2 hB)
          exact hmax _)⟩
    refine (hp.sub hn).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]
    exact max_zero_sub_max_neg_zero_eq_self _
  refine ⟨hpos, hf, ?_⟩
  have hBne : ∫⁻ y, ENNReal.ofReal (-Real.log (H y)) ∂ν ≠ ∞ := hB' ▸ hB
  change ((∫⁻ y, ENNReal.ofReal (Real.log (H y)) ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (if H y ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (H y))) ∂ν : ℝ≥0∞) : EReal) = _
  rw [hB', ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hBne, ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 2] If `E_ν log (1 + |Y|) < ∞`, the positive part
of `log h_λ` is `ν`-integrable for every `λ ∈ Λ`: it is at most `G`. -/
lemma lintegral_ofReal_log_lt_top {κ : ℝ} (hκ : 1 < κ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν < ⊤) {lam : ℝ × ℝ}
    (hlam : lam ∈ kurtDualSet κ) :
    ∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂ν < ⊤ := by
  obtain ⟨-, hG0, hGi⟩ := dominating_properties hκ ν hν
  refine lt_of_le_of_lt (lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (log_kurtDualIntegrand_le hκ hlam y)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)]
  exact ENNReal.ofReal_lt_top

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 2] If `E_ν log (1 + |Y|) < ∞`, then
`λ ↦ E_ν log h_λ(Y)` is upper semicontinuous on `Λ`: on `Λ` it is `E_ν G - ∫⁻ D_λ dν`
(`kurtDualObjective_eq_sub`), and `λ ↦ ∫⁻ D_λ dν` is lower semicontinuous
(`lowerSemicontinuous_lintegral_sub_log`). -/
lemma upperSemicontinuousOn_kurtDualObjective {κ : ℝ} (hκ : 1 < κ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν < ⊤) :
    UpperSemicontinuousOn (kurtDualObjective κ ν) (kurtDualSet κ) := by
  obtain ⟨hGc, hG0, hGi⟩ := dominating_properties hκ ν hν
  set c := ENNReal.ofReal (∫ y, Real.log (2 + (1 + κ) / (κ * (κ - 1))) +
    4 * Real.log (1 + |y|) ∂ν) with hc_def
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hg : Continuous fun x : ℝ≥0∞ ↦ (c : EReal) - (x : EReal) := by
    rw [← EReal.coe_ennreal_toReal hc]
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    simp_rw [sub_eq_add_neg]
    exact (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _))).comp
      (f := fun x : ℝ≥0∞ ↦ (((c.toReal : ℝ) : EReal), -(x : EReal)))
      (continuous_const.prodMk (continuous_neg.comp continuous_coe_ennreal_ereal)).continuousAt
  have hanti : Antitone fun x : ℝ≥0∞ ↦ (c : EReal) - (x : EReal) := fun x y hxy ↦
    EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 hxy)
  have hU := hg.comp_lowerSemicontinuous_antitone
    (lowerSemicontinuous_lintegral_sub_log (κ := κ) ν hGc) hanti
  intro lam hlam
  refine (UpperSemicontinuousAt.upperSemicontinuousWithinAt _ (hU lam)).congr_of_eventuallyEq
    hlam ?_
  filter_upwards [self_mem_nhdsWithin] with lam' hlam'
  exact (kurtDualObjective_eq_sub ν hGc.measurable hG0
    (log_kurtDualIntegrand_le hκ hlam') hGi).symm

/-! ### Step 1: the case `E_R log (1 + |Y|) = ∞` -/

/-- For `λ ∈ int Λ`, `h_λ(y) ≥ δ (1 + |y|)` on `ℝ` for some `δ > 0`: `h_λ ≥ ε` (`lem:lambda`(c)) and
`h_λ(y) ≥ (λ₂/2)(1 + y⁴)` for large `|y|`. -/
lemma exists_mul_le_kurtDualIntegrand {κ : ℝ} (hκ : 1 < κ) {lam : ℝ × ℝ}
    (hlam : lam ∈ interior (kurtDualSet κ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, δ * (1 + |y|) ≤ kurtDualIntegrand κ lam y := by
  obtain ⟨h2, ε, hε, hεle⟩ := le_kurtDualIntegrand_of_mem_interior hlam
  obtain ⟨R₀, hR₀, hR⟩ := exists_half_snd_mul_le_kurtDualIntegrand hκ h2
  refine ⟨min (lam.2 / 4) (ε / (1 + R₀)), by positivity, fun y ↦ ?_⟩
  have hy0 := abs_nonneg y
  rcases le_or_gt R₀ |y| with hy | hy
  · have h1 : 1 + |y| ≤ 2 * (1 + y ^ 4) := by
      have : y ^ 4 = |y| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [this]
      nlinarith [sq_nonneg (|y| ^ 2 - 1), sq_nonneg (|y| - 1)]
    calc min (lam.2 / 4) (ε / (1 + R₀)) * (1 + |y|) ≤ lam.2 / 4 * (1 + |y|) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ lam.2 / 4 * (2 * (1 + y ^ 4)) := by gcongr
      _ = lam.2 / 2 * (1 + y ^ 4) := by ring
      _ ≤ _ := hR y hy
  · calc min (lam.2 / 4) (ε / (1 + R₀)) * (1 + |y|) ≤ ε / (1 + R₀) * (1 + |y|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ε / (1 + R₀) * (1 + R₀) := by gcongr
      _ = ε := by field_simp
      _ ≤ _ := hεle y

/-- For `λ ∈ int Λ`, the negative part of `log h_λ` is bounded (`h_λ ≥ ε > 0`, `lem:lambda`(c)), so
its integral against a finite measure is finite. -/
lemma lintegral_neg_log_ne_top {κ : ℝ} (ν : Measure ℝ) [IsFiniteMeasure ν] {lam : ℝ × ℝ}
    (hlam : lam ∈ interior (kurtDualSet κ)) :
    ∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (kurtDualIntegrand κ lam y))) ∂ν ≠ ⊤ := by
  obtain ⟨-, ε, hε, hεle⟩ := le_kurtDualIntegrand_of_mem_interior hlam
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := -Real.log ε))
    (measure_ne_top ν univ)) ?_
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (-Real.log ε) ∂ν := lintegral_mono fun y ↦ by
        simp only [not_le.2 (hε.trans_le (hεle y)), ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hε (hεle y)))
    _ = _ := lintegral_const _

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 1] If `E_ν log (1 + |Y|) = ∞` and `λ ∈ int Λ`,
then the positive part of `E_ν log h_λ` is infinite and its negative part finite:
`E_ν log h_λ = ∞`. -/
lemma kurtDualObjective_eq_top {κ : ℝ} (hκ : 1 < κ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν = ⊤) {lam : ℝ × ℝ}
    (hlam : lam ∈ interior (kurtDualSet κ)) :
    ∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂ν = ⊤ ∧
      kurtDualObjective κ ν lam = ⊤ := by
  obtain ⟨δ, hδ, hle⟩ := exists_mul_le_kurtDualIntegrand hκ hlam
  have hA : ∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂ν = ⊤ := by
    have hpt (y : ℝ) : ENNReal.ofReal (Real.log (1 + |y|)) ≤
        ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) + ENNReal.ofReal (-Real.log δ) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have := Real.log_le_log (by positivity) (hle y)
      rw [Real.log_mul hδ.ne' (by positivity)] at this
      linarith
    have h := lintegral_mono (μ := ν) hpt
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hν,
      top_le_iff] at h
    by_contra hne
    exact ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩ h
  have hB := lintegral_neg_log_ne_top ν hlam
  refine ⟨hA, ?_⟩
  unfold kurtDualObjective
  rw [hA, ← EReal.coe_ennreal_toReal hB, EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- [INC-P005, Lemma `lem:alllaws`, Step 1] If `E_R log (1 + |Y|) = ∞`, then
`𝒦_𝒢(R) = ∞ = sup_{λ ∈ int Λ} E_R log h_λ(Y)`: an interior `λ` has `E_R log h_λ = ∞`
(`kurtDualObjective_eq_top`), and weak duality (`lem:weak`) forbids `KL(R, Q) < ∞` for `Q ∈ 𝒢`. -/
lemma normalisedKinf_eq_top {κ : ℝ} (hκ : 1 < κ) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R = ⊤) :
    normalisedKinf κ R = ⊤ ∧
      ⨆ lam ∈ interior (kurtDualSet κ), kurtDualObjective κ R lam = ⊤ := by
  obtain ⟨lam0, hlam0⟩ := interior_kurtDualSet_nonempty hκ
  obtain ⟨hA, hObj⟩ := kurtDualObjective_eq_top hκ R hR hlam0
  refine ⟨iInf₂_eq_top.2 fun Q hQ ↦ ?_, top_le_iff.1 (hObj ▸
    le_iSup₂ (f := fun lam _ ↦ kurtDualObjective κ R lam) lam0 hlam0)⟩
  by_contra hne
  have := (weak_duality hκ R hQ (lt_top_iff_ne_top.2 hne) (interior_subset hlam0)).1
  rw [hA] at this
  exact lt_irrefl _ this

/-! ### Weak duality and Step 4 -/

/-- [INC-P005, Lemma `lem:weak`] `E_R log h_λ(Y) ≤ 𝒦_𝒢(R)` for every `λ ∈ Λ`: weak duality at an
optimal `Q ∈ 𝒢` (`exists_klDiv_eq_normalisedKinf`). -/
lemma kurtDualObjective_le_normalisedKinf {κ : ℝ} (hκ : 1 < κ) (R : Measure ℝ)
    [IsProbabilityMeasure R] {lam : ℝ × ℝ} (hlam : lam ∈ kurtDualSet κ) :
    kurtDualObjective κ R lam ≤ ((normalisedKinf κ R : ℝ≥0∞) : EReal) := by
  obtain ⟨Q, hQ, hKL⟩ := exists_klDiv_eq_normalisedKinf hκ R
  by_cases hK : normalisedKinf κ R = ⊤
  · rw [hK, EReal.coe_ennreal_top]
    exact le_top
  rw [← hKL]
  exact (weak_duality hκ R hQ (hKL ▸ lt_top_iff_ne_top.2 hK) hlam).2

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 4] If `E_ν log (1 + |Y|) < ∞`, `λ⋆ ∈ Λ` has
`E_ν log h_{λ⋆} = k` and `E_ν log h_λ ≤ k` on `Λ`, then `sup_{λ ∈ int Λ} E_ν log h_λ = k`: for an
interior `λ⁰` and `t ∈ (0, 1)`, `λ_t = t λ⁰ + (1 - t) λ⋆ ∈ int Λ` and, `h` being affine in `λ` and
`log` concave, `E_ν log h_{λ_t} ≥ t E_ν log h_{λ⁰} + (1 - t) k`; let `t → 0`. -/
lemma iSup_interior_kurtDualObjective_eq {κ : ℝ} (hκ : 1 < κ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂ν < ⊤)
    {lamStar : ℝ × ℝ} (hlamStar : lamStar ∈ kurtDualSet κ) {k : ℝ}
    (hk : kurtDualObjective κ ν lamStar = k)
    (hle : ∀ lam ∈ kurtDualSet κ, kurtDualObjective κ ν lam ≤ k) :
    ⨆ lam ∈ interior (kurtDualSet κ), kurtDualObjective κ ν lam = k := by
  refine le_antisymm (iSup₂_le fun lam hlam ↦ hle lam (interior_subset hlam)) ?_
  obtain ⟨lam0, hlam0⟩ := interior_kurtDualSet_nonempty hκ
  have hint : ∀ lam ∈ interior (kurtDualSet κ),
      Integrable (fun y ↦ Real.log (kurtDualIntegrand κ lam y)) ν ∧
        kurtDualObjective κ ν lam = ((∫ y, Real.log (kurtDualIntegrand κ lam y) ∂ν : ℝ) : EReal) :=
    fun lam hlam ↦ (kurtDualObjective_eq_integral ν
      (lintegral_ofReal_log_lt_top hκ ν hν (interior_subset hlam)).ne
      (lintegral_neg_log_ne_top ν hlam)).2
  have hBstar : ∫⁻ y, (if kurtDualIntegrand κ lamStar y ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (kurtDualIntegrand κ lamStar y))) ∂ν ≠ ⊤ := by
    intro hB
    unfold kurtDualObjective at hk
    rw [hB, EReal.coe_ennreal_top, EReal.sub_top] at hk
    exact EReal.bot_ne_coe k hk
  obtain ⟨hposS, hiS, heS⟩ := kurtDualObjective_eq_integral ν
    (lintegral_ofReal_log_lt_top hκ ν hν hlamStar).ne hBstar
  rw [heS, EReal.coe_eq_coe_iff] at hk
  obtain ⟨hi0, -⟩ := hint lam0 hlam0
  obtain ⟨-, ε0, hε0, hε0le⟩ := le_kurtDualIntegrand_of_mem_interior hlam0
  set a0 := ∫ y, Real.log (kurtDualIntegrand κ lam0 y) ∂ν
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ((t * a0 + (1 - t) * k : ℝ) : EReal) ≤
      ⨆ lam ∈ interior (kurtDualSet κ), kurtDualObjective κ ν lam := by
    rintro t ⟨ht0, ht1⟩
    have hmem : t • lam0 + (1 - t) • lamStar ∈ interior (kurtDualSet κ) :=
      (convex_kurtDualSet κ).combo_interior_self_mem_interior hlam0 hlamStar ht0 (by linarith)
        (by ring)
    obtain ⟨hit, het⟩ := hint _ hmem
    refine le_trans ?_ (le_iSup₂ (f := fun lam _ ↦ kurtDualObjective κ ν lam) _ hmem)
    rw [het, EReal.coe_le_coe_iff, ← hk, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi0.const_mul t) (hiS.const_mul (1 - t))]
    refine integral_mono_ae ((hi0.const_mul t).add (hiS.const_mul _)) hit ?_
    filter_upwards [hposS] with y hy
    have h0 : 0 < kurtDualIntegrand κ lam0 y := hε0.trans_le (hε0le y)
    have hcomb : kurtDualIntegrand κ (t • lam0 + (1 - t) • lamStar) y =
        t * kurtDualIntegrand κ lam0 y + (1 - t) * kurtDualIntegrand κ lamStar y := by
      simp only [kurtDualIntegrand, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [hcomb]
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 h0)
      (mem_Ioi.2 hy) ht0.le (by linarith) (by ring)
  have htend : Tendsto (fun t : ℝ ↦ ((t * a0 + (1 - t) * k : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (k : EReal)) := by
    have hc : Continuous fun t : ℝ ↦ t * a0 + (1 - t) * k := by fun_prop
    have := (continuous_coe_real_ereal.comp hc).tendsto 0
    simp only [Function.comp_def, zero_mul, sub_zero, one_mul, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hbound t ht)

/-! ### Step 3: approximation by finitely supported laws -/

/-- The quantisations `q_n(y) = ⌊(n + 1) z⌋ / (n + 1)`, `z = max (-n) (min n y)`: measurable, with
finitely many values, `q_n(y) → y`, and `|q_n(y)| ≤ |y| + 1`. -/
lemma exists_quantizer : ∃ q : ℕ → ℝ → ℝ, (∀ n, Measurable (q n)) ∧ (∀ n, (range (q n)).Finite) ∧
    (∀ y, Tendsto (fun n ↦ q n y) atTop (𝓝 y)) ∧ ∀ n y, |q n y| ≤ |y| + 1 := by
  refine ⟨fun n y ↦ ⌊((n : ℝ) + 1) * max (-(n : ℝ)) (min (n : ℝ) y)⌋ / ((n : ℝ) + 1),
    fun n ↦ ?_, fun n ↦ ?_, fun y ↦ ?_, fun n y ↦ ?_⟩
  · have hm : Measurable fun y : ℝ ↦ ((n : ℝ) + 1) * max (-(n : ℝ)) (min (n : ℝ) y) := by
      fun_prop
    exact ((measurable_of_countable fun m : ℤ ↦ (m : ℝ)).comp
      (Int.measurable_floor.comp hm)).div_const _
  · set N : ℤ := ((n : ℤ) + 1) * n
    refine ((Set.finite_Icc (-N) N).image fun m : ℤ ↦ (m : ℝ) / ((n : ℝ) + 1)).subset ?_
    rintro _ ⟨y, rfl⟩
    have hN : ((N : ℤ) : ℝ) = ((n : ℝ) + 1) * n := by push_cast [N]; ring
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · refine (Int.floor_intCast (-N)).ge.trans (Int.floor_mono ?_)
      rw [Int.cast_neg, hN]
      nlinarith [le_max_left (-(n : ℝ)) (min (n : ℝ) y)]
    · refine (Int.floor_mono ?_).trans (Int.floor_intCast N).le
      rw [hN]
      nlinarith [max_le (neg_le_self hn) (min_le_left (n : ℝ) y)]
  · have hlow : Tendsto (fun n : ℕ ↦ y - 1 / ((n : ℝ) + 1)) atTop (𝓝 y) := by
      have := (tendsto_const_nhds (x := y)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with n hn
      have hn' : |y| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      have hz : max (-(n : ℝ)) (min (n : ℝ) y) = y := by
        rw [min_eq_right (le_of_abs_le hn'), max_eq_right (neg_le_of_abs_le hn')]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hz]
      first
      | rw [le_div_iff₀ hpos, sub_mul, one_div, inv_mul_cancel₀ hpos.ne', mul_comm]
        exact (Int.sub_one_lt_floor _).le
      | rw [div_le_iff₀ hpos, mul_comm]
        exact Int.floor_le _
  · set z := max (-(n : ℝ)) (min (n : ℝ) y)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hz1 : z ≤ |y| :=
      max_le (by linarith [abs_nonneg y]) ((min_le_right _ _).trans (le_abs_self y))
    have hz2 : -|y| ≤ z := le_max_of_le_right (le_min (by linarith [abs_nonneg y]) (neg_abs_le y))
    have hq1 : (⌊((n : ℝ) + 1) * z⌋ : ℝ) / ((n : ℝ) + 1) ≤ z := by
      rw [div_le_iff₀ hpos, mul_comm]
      exact Int.floor_le _
    have hq2 : z - 1 ≤ (⌊((n : ℝ) + 1) * z⌋ : ℝ) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hpos]
      have := Int.sub_one_lt_floor (((n : ℝ) + 1) * z)
      nlinarith
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The quantised laws `R ∘ q_n⁻¹` converge weakly to `R` when `q_n → id` pointwise: dominated
convergence for each bounded continuous `f`. -/
lemma tendsto_map_quantizer (R : ProbabilityMeasure ℝ) {q : ℕ → ℝ → ℝ}
    (hqm : ∀ n, Measurable (q n)) (hq : ∀ y, Tendsto (fun n ↦ q n y) atTop (𝓝 y)) :
    Tendsto (fun n ↦ R.map (q n)) atTop (𝓝 R) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [ProbabilityMeasure.toMeasure_map]
  have h (n : ℕ) : ∫ x, f x ∂((R : Measure ℝ).map (q n)) = ∫ y, f (q n y) ∂(R : Measure ℝ) :=
    integral_map (hqm n).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [h]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hqm n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun y ↦ f.norm_coe_le_norm _)
    (ae_of_all _ fun y ↦ (f.continuous.tendsto y).comp (hq y))

/-- [INC-P005, Lemma `lem:finite`, in terms of the objective] For a law `R` carried by a finite set,
some `λ ∈ Λ` has `E_R log h_λ = 𝒦_𝒢(R)`. -/
lemma exists_kurtDualObjective_eq_of_finite {κ : ℝ} (hκ : 1 < κ) (R : Measure ℝ)
    [IsProbabilityMeasure R] (hR : ∃ S : Finset ℝ, R (↑S)ᶜ = 0) :
    ∃ lam ∈ kurtDualSet κ, kurtDualObjective κ R lam = ((normalisedKinf κ R : ℝ≥0∞) : EReal) := by
  classical
  obtain ⟨S, hS⟩ := hR
  -- the atoms of `R`, as in `normalisedKinf_finite_support`
  set T := S.filter (fun b ↦ R {b} ≠ 0) with hT_def
  have hT : R (↑T)ᶜ = 0 := by
    refine measure_mono_null (t := (↑S)ᶜ ∪ ↑(S.filter fun b ↦ R {b} = 0)) ?_
      (measure_union_null hS ?_)
    · intro u hu
      by_cases huS : u ∈ S
      · right
        simp only [hT_def, Finset.coe_filter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and,
          not_not] at hu
        simp [huS, hu huS]
      · exact Or.inl huS
    · rw [← sum_measure_singleton]
      exact Finset.sum_eq_zero fun b hb ↦ (Finset.mem_filter.1 hb).2
  have hRT : R = ∑ b ∈ T, ENNReal.ofReal (R {b}).toReal • Measure.dirac b := by
    ext s hs
    rw [← measure_inter_add_sdiff s T.measurableSet,
      measure_mono_null (Set.sdiff_subset_compl _ _) hT, add_zero,
      show s ∩ ↑T = ↑(T.filter (· ∈ s)) by ext; simp [and_comm], ← sum_measure_singleton,
      FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top R _), smul_apply, Measure.dirac_apply,
      smul_eq_mul]
    by_cases hb : b ∈ s <;> simp [hb]
  have hw : ∀ b ∈ T, 0 < (R {b}).toReal := fun b hb ↦
    ENNReal.toReal_pos (Finset.mem_filter.1 hb).2 (measure_ne_top R _)
  have hw1 : ∑ b ∈ T, (R {b}).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun b _ ↦ measure_ne_top R _, sum_measure_singleton,
      prob_compl_eq_zero_iff T.measurableSet |>.1 hT, ENNReal.toReal_one]
  -- the atoms listed by `Fin T.card`
  set e := T.equivFin.symm
  set y : Fin T.card → ℝ := fun j ↦ (e j : ℝ) with hy_def
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : ℝ → M), ∑ b ∈ T, g b = ∑ j, g (y j) :=
    fun g ↦ (Finset.sum_coe_sort T g).symm.trans (e.sum_comp (fun b : T ↦ g b)).symm
  set p : Fin T.card → ℝ := fun j ↦ (R {y j}).toReal with hp_def
  have hp : ∀ j, 0 < p j := fun j ↦ hw _ (e j).property
  have hRy : R = ∑ j, ENNReal.ofReal (p j) • Measure.dirac (y j) := by
    conv_lhs => rw [hRT]
    exact hsum _
  set Φ : ℝ × ℝ → EReal := fun lam ↦ ∑ j, ((p j : ℝ) : EReal) *
    (if 0 < kurtDualIntegrand κ lam (y j) then
      ((Real.log (kurtDualIntegrand κ lam (y j)) : ℝ) : EReal) else ⊥) with hΦ
  obtain ⟨hG, -⟩ := finite_duality hκ y hy p hp ((hsum fun b ↦ (R {b}).toReal).symm.trans hw1) R
    hRy Φ fun _ ↦ rfl
  obtain ⟨lam, hlam, hval⟩ := hG.1
  have hpos : ∀ j, 0 < kurtDualIntegrand κ lam (y j) := by
    intro j
    by_contra hj
    rw [phi_eq_bot (Φ := Φ) hp (fun _ ↦ rfl) j (not_lt.1 hj)] at hval
    exact EReal.coe_ennreal_ne_bot _ hval.symm
  refine ⟨lam, hlam, ?_⟩
  rw [← hval, phi_eq_coe (Φ := Φ) (fun _ ↦ rfl) hpos]
  conv_lhs => rw [hRy]
  exact kurtDualObjective_sum_dirac hp hpos

/-- In `[0, ∞]`: if `a ≤ liminf u` (in the form `a' < a ⇒ a' < u_n` eventually), `b ≤ liminf v`,
`w_n → c` and `u_n + v_n ≤ w_n`, then `a + b ≤ c`. -/
lemma add_le_of_eventually {u v w : ℕ → ℝ≥0∞} {a b c : ℝ≥0∞}
    (ha : ∀ a' < a, ∀ᶠ n in atTop, a' < u n) (hb : b ≤ liminf v atTop)
    (hw : Tendsto w atTop (𝓝 c)) (h : ∀ n, u n + v n ≤ w n) : a + b ≤ c := by
  have hb' : ∀ b' < b, ∀ᶠ n in atTop, b' < v n := fun b' hb' ↦
    eventually_lt_of_lt_liminf (hb'.trans_le hb)
  have key : ∀ s, (∀ᶠ n in atTop, s ≤ w n) → s ≤ c := fun s hs ↦ ge_of_tendsto hw hs
  by_contra! hlt
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_add] at hlt
    obtain ⟨b', hcb', hb'b⟩ := exists_between hlt
    exact (key b' ((hb' b' hb'b).mono fun n hn ↦ hn.le.trans (le_add_self.trans (h n)))).not_gt
      hcb'
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [add_zero] at hlt
    obtain ⟨a', hca', ha'a⟩ := exists_between hlt
    exact (key a' ((ha a' ha'a).mono fun n hn ↦ hn.le.trans (le_self_add.trans (h n)))).not_gt
      hca'
  obtain ⟨a', ha'a, b', hb'b, hc⟩ := ENNReal.exists_lt_add_of_lt_add hlt ha0 hb0
  exact (key _ (((ha a' ha'a).and (hb' b' hb'b)).mono fun n hn ↦
    (add_le_add hn.1.le hn.2.le).trans (h n))).not_gt hc

/-- [INC-P005, proof of Lemma `lem:alllaws`, Step 3] If `E_R log (1 + |Y|) < ∞`, then
`𝒦_𝒢(R) ≤ E_R log h_{λ̄}` for some `λ̄ ∈ Λ`. With `R_n = R ∘ q_n⁻¹` (`exists_quantizer`),
`lem:finite` gives `λ_n ∈ Λ` with `𝒦_𝒢(R_n) + ∫⁻ D_{λ_n} ∘ q_n dR = E_R (G ∘ q_n)`
(`exists_kurtDualObjective_eq_of_finite`, `coe_le_kurtDualObjective_iff`); along a subsequence
`λ_n → λ̄`; `𝒦_𝒢(R) ≤ liminf 𝒦_𝒢(R_n)` (`lem:lsc`, `tendsto_map_quantizer`),
`∫⁻ D_{λ̄} dR ≤ liminf ∫⁻ D_{λ_n} ∘ q_n dR` (Fatou, `lowerSemicontinuous_ofReal_sub_log`) and
`E_R (G ∘ q_n) → E_R G` (dominated convergence), so `𝒦_𝒢(R) + ∫⁻ D_{λ̄} dR ≤ E_R G`. -/
lemma exists_le_kurtDualObjective {κ : ℝ} (hκ : 1 < κ) (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤) :
    ∃ lamBar ∈ kurtDualSet κ,
      ((normalisedKinf κ R : ℝ≥0∞) : EReal) ≤ kurtDualObjective κ R lamBar := by
  obtain ⟨q, hqm, hqf, hqt, hqb⟩ := exists_quantizer
  obtain ⟨hGc, hG0, hGi⟩ := dominating_properties hκ R hR
  set G : ℝ → ℝ := fun y ↦ Real.log (2 + (1 + κ) / (κ * (κ - 1))) + 4 * Real.log (1 + |y|)
    with hG_def
  -- `G ∘ q_n` is dominated by `G + 4 log 2`
  have hGq (n : ℕ) (y : ℝ) : G (q n y) ≤ G y + 4 * Real.log 2 := by
    have : Real.log (1 + |q n y|) ≤ Real.log 2 + Real.log (1 + |y|) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith [hqb n y, abs_nonneg y])
    simp only [hG_def]
    linarith
  have hbd (n : ℕ) : ∀ᵐ y ∂R, ‖G (q n y)‖ ≤ G y + 4 * Real.log 2 := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
    exact hGq n y
  have hGqi (n : ℕ) : Integrable (fun y ↦ G (q n y)) R :=
    Integrable.mono' (hGi.add (integrable_const _))
      (hGc.measurable.comp (hqm n)).aestronglyMeasurable (hbd n)
  have hGt : Tendsto (fun n ↦ ∫ y, G (q n y) ∂R) atTop (𝓝 (∫ y, G y ∂R)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ G y + 4 * Real.log 2)
      (fun n ↦ (hGqi n).aestronglyMeasurable) (hGi.add (integrable_const _)) hbd
      (ae_of_all _ fun y ↦ (hGc.tendsto y).comp (hqt y))
  -- the quantised laws and their dual maximisers
  have hprob (n : ℕ) : IsProbabilityMeasure (R.map (q n)) :=
    (Measure.isProbabilityMeasure_map_iff (hqm n).aemeasurable).2 inferInstance
  have hsupp (n : ℕ) : ∃ S : Finset ℝ, R.map (q n) (↑S)ᶜ = 0 := by
    refine ⟨(hqf n).toFinset, ?_⟩
    rw [Measure.map_apply (hqm n) (hqf n).toFinset.measurableSet.compl]
    convert measure_empty (μ := R)
    ext y
    simp
  choose lam hlam hlamK using fun n ↦
    @exists_kurtDualObjective_eq_of_finite κ hκ (R.map (q n)) (hprob n) (hsupp n)
  have hDm (lam' : ℝ × ℝ) : Measurable fun y ↦ (if kurtDualIntegrand κ lam' y ≤ 0 then ∞ else
      ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lam' y))) := by
    have hHm : Measurable (kurtDualIntegrand κ lam') :=
      (continuous_kurtDualIntegrand κ lam').measurable
    exact Measurable.ite (measurableSet_le hHm measurable_const) measurable_const
      (hGc.measurable.sub hHm.log).ennreal_ofReal
  have hn (n : ℕ) : normalisedKinf κ (R.map (q n)) +
      ∫⁻ y, (if kurtDualIntegrand κ (lam n) (q n y) ≤ 0 then ∞ else
        ENNReal.ofReal (G (q n y) - Real.log (kurtDualIntegrand κ (lam n) (q n y)))) ∂R ≤
      ENNReal.ofReal (∫ y, G (q n y) ∂R) := by
    have hGin : Integrable G (R.map (q n)) :=
      (integrable_map_measure hGc.aestronglyMeasurable (hqm n).aemeasurable).2 (hGqi n)
    have := (coe_le_kurtDualObjective_iff (R.map (q n)) hGc.measurable hG0
      (log_kurtDualIntegrand_le hκ (hlam n)) hGin _).1 (hlamK n).ge
    rwa [lintegral_map (hDm _) (hqm n),
      integral_map (hqm n).aemeasurable hGc.aestronglyMeasurable] at this
  -- a convergent subsequence of the maximisers
  obtain ⟨lamBar, hlamBar, φ, hφ, hφt⟩ := (dual_set hκ).1.tendsto_subseq hlam
  refine ⟨lamBar, hlamBar, ?_⟩
  rw [coe_le_kurtDualObjective_iff R hGc.measurable hG0 (log_kurtDualIntegrand_le hκ hlamBar) hGi]
  -- Fatou's lemma along the coupling `(q_n(Y), Y)`
  have hlsc : LowerSemicontinuous fun p : (ℝ × ℝ) × ℝ ↦
      if kurtDualIntegrand κ p.1 p.2 ≤ 0 then ∞ else
        ENNReal.ofReal (G p.2 - Real.log (kurtDualIntegrand κ p.1 p.2)) := by
    have hc : Continuous fun p : (ℝ × ℝ) × ℝ ↦ (G p.2, kurtDualIntegrand κ p.1 p.2) := by
      refine (hGc.comp continuous_snd).prodMk ?_
      unfold kurtDualIntegrand kurtQuartic
      fun_prop
    exact lowerSemicontinuous_ofReal_sub_log.comp hc
  have hfatou : ∫⁻ y, (if kurtDualIntegrand κ lamBar y ≤ 0 then ∞ else
      ENNReal.ofReal (G y - Real.log (kurtDualIntegrand κ lamBar y))) ∂R ≤
      liminf (fun n ↦ ∫⁻ y, (if kurtDualIntegrand κ (lam (φ n)) (q (φ n) y) ≤ 0 then ∞ else
        ENNReal.ofReal (G (q (φ n) y) -
          Real.log (kurtDualIntegrand κ (lam (φ n)) (q (φ n) y)))) ∂R) atTop := by
    refine (lintegral_mono fun y ↦ ?_).trans
      (lintegral_liminf_le fun n ↦ (hDm (lam (φ n))).comp (hqm (φ n)))
    have htend : Tendsto (fun n ↦ (lam (φ n), q (φ n) y)) atTop (𝓝 (lamBar, y)) :=
      hφt.prodMk_nhds ((hqt y).comp hφ.tendsto_atTop)
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    exact le_liminf_of_le (by isBoundedDefault)
      ((htend.eventually (hlsc _ a ha)).mono fun n hn ↦ hn.le)
  -- the lower semicontinuity of `𝒦_𝒢` (`lem:lsc`)
  have hK : ∀ a < normalisedKinf κ R, ∀ᶠ n in atTop, a < normalisedKinf κ (R.map (q (φ n))) := by
    intro a ha
    have hw := tendsto_map_quantizer ⟨R, inferInstance⟩ hqm hqt
    exact (hw.comp hφ.tendsto_atTop).eventually
      (lowerSemicontinuous_normalisedKinf hκ ⟨R, inferInstance⟩ a ha)
  exact add_le_of_eventually hK hfatou
    ((ENNReal.continuous_ofReal.tendsto _).comp (hGt.comp hφ.tendsto_atTop)) fun n ↦ hn (φ n)

/-! ### The frozen statements -/

/-- [INC-P005, Lemma `lem:alllaws`] Let `κ > 1` and `R` be the law of `Y`. If
`E_R log (1 + |Y|) = ∞`, then `𝒦_𝒢(R) = ∞ = sup_{λ ∈ int Λ} E_R log h_λ(Y)`. Otherwise
`E_R log h_λ(Y) ∈ [-∞, ∞)` is well defined for every `λ ∈ Λ`, the map `λ ↦ E_R log h_λ(Y)` is
upper semicontinuous on `Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} E_R log h_λ(Y) = sup_{λ ∈ int Λ} E_R log h_λ(Y) < ∞`.

Step 1 is `normalisedKinf_eq_top`; Step 2 is `lintegral_ofReal_log_lt_top` and
`upperSemicontinuousOn_kurtDualObjective`; Step 3 is `exists_le_kurtDualObjective`, with the
quantisations of `R` in place of its empirical laws; weak duality (`lem:weak`) is
`kurtDualObjective_le_normalisedKinf`; Step 4 is `iSup_interior_kurtDualObjective_eq`. -/
theorem duality_all_laws {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R] :
    (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R = ⊤ →
        Incognita.StochasticBandits.normalisedKinf κ R = ⊤ ∧
          ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam = ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤ →
        (∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ,
          ∫⁻ y, ENNReal.ofReal
            (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤) ∧
        UpperSemicontinuousOn (Incognita.StochasticBandits.kurtDualObjective κ R)
          (Incognita.StochasticBandits.kurtDualSet κ) ∧
        IsGreatest (Incognita.StochasticBandits.kurtDualObjective κ R ''
            Incognita.StochasticBandits.kurtDualSet κ)
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam =
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤) := by
  refine ⟨normalisedKinf_eq_top hκ R, fun hR ↦ ?_⟩
  obtain ⟨lamBar, hlamBar, hge⟩ := exists_le_kurtDualObjective hκ R hR
  have hle (lam : ℝ × ℝ) (hlam : lam ∈ kurtDualSet κ) :
      kurtDualObjective κ R lam ≤ ((normalisedKinf κ R : ℝ≥0∞) : EReal) :=
    kurtDualObjective_le_normalisedKinf hκ R hlam
  have heq : kurtDualObjective κ R lamBar = ((normalisedKinf κ R : ℝ≥0∞) : EReal) :=
    le_antisymm (hle _ hlamBar) hge
  have hfin : normalisedKinf κ R ≠ ⊤ := by
    intro htop
    have hA := lintegral_ofReal_log_lt_top hκ R hR hlamBar
    have hobj : kurtDualObjective κ R lamBar ≤
        ((∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lamBar y)) ∂R : ℝ≥0∞) : EReal) := by
      unfold kurtDualObjective
      exact (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_eq (sub_zero _)
    rw [heq, htop, EReal.coe_ennreal_top, top_le_iff, EReal.coe_ennreal_eq_top_iff] at hobj
    exact hA.ne hobj
  have hk : ((normalisedKinf κ R : ℝ≥0∞) : EReal) = (((normalisedKinf κ R).toReal : ℝ) : EReal) :=
    (EReal.coe_ennreal_toReal hfin).symm
  refine ⟨fun lam hlam ↦ lintegral_ofReal_log_lt_top hκ R hR hlam,
    upperSemicontinuousOn_kurtDualObjective hκ R hR, ⟨⟨lamBar, hlamBar, heq⟩, ?_⟩, ?_,
    lt_top_iff_ne_top.2 hfin⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    exact hle lam hlam
  · rw [hk]
    exact iSup_interior_kurtDualObjective_eq hκ R hR hlamBar (heq.trans hk)
      fun lam hlam ↦ (hle lam hlam).trans hk.le

/-- [INC-P005, Proposition `prop:dual`(iv)] Let `κ > 1` and let `R` be a law (of a random variable
`Y`). If `E_R log (1 + |Y|) = ∞`, then `𝒦_𝒢(R) = ∞ = sup_{λ ∈ int Λ} E_R log h_λ(Y)`. Otherwise
`E_R log h_λ(Y) ∈ [-∞, ∞)` is well defined for every `λ ∈ Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} E_R log h_λ(Y) = sup_{λ ∈ int Λ} E_R log h_λ(Y) < ∞`: `lem:alllaws`
(`duality_all_laws`) without the upper semicontinuity. -/
theorem normalisedKinf_dual {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R] :
    (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R = ⊤ →
        Incognita.StochasticBandits.normalisedKinf κ R = ⊤ ∧
          ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam = ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤ →
        (∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ,
          ∫⁻ y, ENNReal.ofReal
            (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤) ∧
        IsGreatest (Incognita.StochasticBandits.kurtDualObjective κ R ''
            Incognita.StochasticBandits.kurtDualSet κ)
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam =
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤) := by
  obtain ⟨h1, h2⟩ := duality_all_laws hκ R
  refine ⟨h1, fun hR ↦ ?_⟩
  obtain ⟨ha, -, hb, hc, hd⟩ := h2 hR
  exact ⟨ha, hb, hc, hd⟩

/-- [INC-P005, Proposition `prop:dual`(v), (`eq:dual`)] Let `κ > 1`. For every law `P` and real `μ`,
`𝒦(P, μ) = inf_{c > μ} inf_{s > 0} sup_{λ ∈ int Λ} E_P log h_λ((X - c)/s)`: `prop:dual`(i)
(`kinf_eq_normalised`), then `prop:dual`(iv) (`normalisedKinf_dual`, both cases) for
`R = τ_{c,s} P`. -/
theorem kinf_dual {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ : ENNReal) :
        EReal) =
      ⨅ c ∈ Set.Ioi μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
          Incognita.StochasticBandits.kurtDualObjective κ (P.map fun x ↦ (x - c) / s) lam := by
  have hmono : Monotone fun x : ℝ≥0∞ ↦ (x : EReal) := fun _ _ h ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  have hcoeR (f : ℝ → ℝ≥0∞) : ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) :=
    Monotone.map_iInf_of_continuousAt continuous_coe_ennreal_ereal.continuousAt hmono
      EReal.coe_ennreal_top
  have hcoeP (p : Prop) (f : p → ℝ≥0∞) : ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) :=
    Monotone.map_iInf_of_continuousAt continuous_coe_ennreal_ereal.continuousAt hmono
      EReal.coe_ennreal_top
  rw [(kinf_eq_normalised hκ P μ).2.1]
  simp only [hcoeR, hcoeP]
  refine iInf_congr fun c ↦ iInf_congr fun _ ↦ iInf_congr fun s ↦ iInf_congr fun _ ↦ ?_
  have : IsProbabilityMeasure (P.map fun x ↦ (x - c) / s) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rcases (le_top : ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂(P.map fun x ↦ (x - c) / s) ≤ ⊤)
    |>.eq_or_lt with h | h
  · obtain ⟨h1, h2⟩ := (normalisedKinf_dual hκ _).1 h
    rw [h1, h2, EReal.coe_ennreal_top]
  · exact ((normalisedKinf_dual hκ _).2 h).2.2.1.symm

end Incognita.P005
