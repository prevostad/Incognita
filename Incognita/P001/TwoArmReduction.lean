/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.CameronMartin
public import Incognita.StochasticBandits.TwoArmData
public import Mathlib.Probability.Independence.Integration

/-! # P001, `lem:K2-gauss`(i) and `lem:K2-cost`: integrating the common mean

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_reduction_integral` and
`Incognita.Statements.P001.twoArm_cost`, as in the paper's Steps 1 and 2 of `lem:K2-gauss`. For a
strong model `(P, U, Y)` with the two arms `Fin 2`, `ℚ⁰` is the law of the data `(U, Y)`.

* **Cameron–Martin on `𝒦_o`** (`map_drift_apply_of_obsSigma`): for `E ∈ 𝒦_o`, the law of the data
  under the local means `h` gives `E` the mass `∫_E ℓ_h(o) dℚ⁰`. The law of the data is
  `Unif ⊗ 𝕎 ⊗ 𝕎` (`map_data_eq`); on each arm, the path `y + h_k (· ∧ o_k)` has the law
  `exp(h_k y(o_k) - h_k² o_k / 2) · 𝕎` (`TauCeti.map_add_mul_min_wienerMeasure`, from Tau Ceti's
  Girsanov theorem), and it agrees with the drifted path `h_k s + y(s)` on `[0, o_k]`, which is all
  that an event of `𝒦_o` sees (`mem_iff_of_obsSigma`).
* **The Gaussian integral in the common mean** (`exists_lintegral_obsLikelihood`, Step 1): the
  exponent of `ℓ_{(m+v, m-v)}(o)` is quadratic in `m`, and
  `∫ e^{-a m² + b m + c} dm = √(π/a) e^{b²/(4a) + c}` (`lintegral_ofReal_exp_quadratic`).
* **The proper prior** (`priorLaw_eq_setLIntegral`, the first claim of Step 2): for `λ > 0` and
  `E ∈ 𝒦_o`, `ℙ_v(E) = ∫_E exp(2v U^λ(o) - 2v² I^λ(o)) dℚ`, `ℚ = ℙ_0`; this gives `lem:K2-cost`.

## Main statements

* `Incognita.P001.twoArm_reduction_integral` [INC-P001, Lemma `lem:K2-gauss`(i)].
* `Incognita.P001.twoArm_cost` [INC-P001, Lemma `lem:K2-cost`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm

section ObsSigma

/-- The value `x.2 k s` of a path of the data is measurable. -/
lemma measurable_data_eval (k : Fin 2) (s : ℝ≥0) :
    Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ x.2 k s :=
  ((continuous_eval_const s).measurable.comp (measurable_pi_apply k)).comp measurable_snd

/-- `𝒦_o` is coarser than the σ-field of the data space. -/
lemma obsSigma_le (o : Fin 2 → ℝ≥0) :
    obsSigma o ≤ (inferInstance : MeasurableSpace (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))) :=
  sup_le measurable_fst.comap_le
    (iSup_le fun k ↦ iSup₂_le fun s _ ↦ (measurable_data_eval k s).comap_le)

/-- The value `x.2 k s` at `s ≤ o_k` is `𝒦_o`-measurable. -/
lemma measurable_obsSigma_eval {o : Fin 2 → ℝ≥0} {k : Fin 2} {s : ℝ≥0} (hs : s ≤ o k) :
    Measurable[obsSigma o] fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ x.2 k s :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup_of_le k (le_iSup₂_of_le s hs le_rfl)))

/-- An event of `𝒦_o` sees only `ζ` and the paths on `[0, o_k]`. -/
lemma mem_iff_of_obsSigma {o : Fin 2 → ℝ≥0} {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))}
    (hE : MeasurableSet[obsSigma o] E) {x x' : ℝ × (Fin 2 → C(ℝ≥0, ℝ))} (h1 : x.1 = x'.1)
    (h2 : ∀ k, ∀ s ≤ o k, x.2 k s = x'.2 k s) : x ∈ E ↔ x' ∈ E := by
  let R : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ × ((p : Σ k : Fin 2, Iic (o k)) → ℝ) :=
    fun x ↦ (x.1, fun p ↦ x.2 p.1 p.2)
  have hR : Measurable[MeasurableSpace.comap R inferInstance] R := comap_measurable R
  have hle : obsSigma o ≤ MeasurableSpace.comap R inferInstance := by
    refine sup_le (measurable_fst.comp hR).comap_le (iSup_le fun k ↦ iSup₂_le fun s hs ↦ ?_)
    exact (((measurable_pi_apply ⟨k, ⟨s, hs⟩⟩).comp measurable_snd).comp hR).comap_le
  obtain ⟨B, -, rfl⟩ := hle E hE
  have : R x = R x' := Prod.ext h1 (funext fun p ↦ h2 p.1 p.2 p.2.property)
  simp only [mem_preimage, this]

end ObsSigma

section CameronMartin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- The law of the data of a strong model is `Unif ⊗ 𝕎 ⊗ 𝕎`: `ζ` is independent of the paths, and
the paths are independent Brownian motions. -/
lemma map_data_eq (hP : LimitGame.IsStrongModel (Fin 2) P U Y) :
    P.map (fun ω ↦ (U ω, Y ω)) =
      (P.map U).prod (Measure.pi fun _ : Fin 2 ↦ TauCeti.wienerMeasure) := by
  have := hP.isProbabilityMeasure
  rw [(indepFun_iff_map_prod_eq_prod_map_map hP.measurable_U.aemeasurable
    hP.measurable_Y.aemeasurable).1 hP.indep]
  congr 1
  have hY : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hP.measurable_Y
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hY k).aemeasurable).1 hP.iIndep]
  congr with k : 1
  exact (hP.brownian k).map_eq_wienerMeasure

/-- The path `t ↦ y(t) + h (t ∧ T)` is measurable in `y`. -/
lemma measurable_add_mul_min (h : ℝ) (T : ℝ≥0) :
    Measurable fun y : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ y t + h * ((min t T : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ (continuous_eval_const t).measurable.add_const _

/-- The likelihood `ℓ_h(o)` is measurable in the paths. -/
lemma measurable_ofReal_obsLikelihood (h : Fin 2 → ℝ) (o : Fin 2 → ℝ≥0) :
    Measurable fun y : Fin 2 → C(ℝ≥0, ℝ) ↦ ENNReal.ofReal (obsLikelihood h o y) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum _ fun k _ ↦
    (((continuous_eval_const _).measurable.comp (measurable_pi_apply k)).const_mul _).sub_const _))

/-- **Cameron–Martin for the two arms**: under `𝕎 ⊗ 𝕎`, the paths `y_k + h_k (· ∧ o_k)` have the
law `ℓ_h(o) · (𝕎 ⊗ 𝕎)`. -/
lemma pi_map_add_mul_min (h : Fin 2 → ℝ) (o : Fin 2 → ℝ≥0) :
    (Measure.pi fun _ : Fin 2 ↦ TauCeti.wienerMeasure).map (fun y k ↦
        (⟨fun t ↦ y k t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ))) =
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.wienerMeasure).withDensity fun y ↦
        ENNReal.ofReal (obsLikelihood h o y) := by
  rw [Measure.pi_map_pi fun k ↦ (measurable_add_mul_min (h k) (o k)).aemeasurable]
  simp only [TauCeti.map_add_mul_min_wienerMeasure]
  set f : Fin 2 → C(ℝ≥0, ℝ) → ℝ≥0∞ :=
    fun k y ↦ ENNReal.ofReal (Real.exp (h k * y (o k) - h k ^ 2 * (o k : ℝ) / 2)) with hf
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_eval_const (o k)).measurable.const_mul _).sub_const _))
  have hlik : ∀ y : Fin 2 → C(ℝ≥0, ℝ), ENNReal.ofReal (obsLikelihood h o y) = ∏ k, f k (y k) := by
    intro y
    rw [obsLikelihood, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hind : (Set.pi univ s).indicator (fun y ↦ ENNReal.ofReal (obsLikelihood h o y)) =
      fun y ↦ ∏ k, (s k).indicator (f k) (y k) := by
    ext y
    by_cases hy : y ∈ Set.pi univ s
    · rw [indicator_of_mem hy, hlik]
      exact Finset.prod_congr rfl fun k _ ↦ (indicator_of_mem (hy k (mem_univ k)) _).symm
    · rw [indicator_of_notMem hy]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hy
      obtain ⟨k, hk⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
  have hmeas : ∀ k, Measurable ((s k).indicator (f k)) := fun k ↦ (hfm k).indicator (hs k)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := Measure.pi fun _ : Fin 2 ↦ TauCeti.wienerMeasure) Finset.univ
    (fun k (y : Fin 2 → C(ℝ≥0, ℝ)) ↦ (s k).indicator (f k) (y k))
    (iIndepFun_pi fun k ↦ (hmeas k).aemeasurable) fun k ↦ (hmeas k).comp (measurable_pi_apply k)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), hind, hprod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [withDensity_apply _ (hs k), ← lintegral_indicator (hs k),
    ← (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.wienerMeasure) k).lintegral_comp
      (hmeas k)]

/-- **Cameron–Martin on `𝒦_o`** [INC-P001, Appendix `sec:K2-red`, Data and observation points]:
for a strong model and `E ∈ 𝒦_o`, the law of the data under the local means `h` gives `E` the mass
`∫_E ℓ_h(o) dℚ⁰`, `ℚ⁰` the law of the data under `h = 0`. -/
lemma map_drift_apply_of_obsSigma (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (h : Fin 2 → ℝ)
    {o : Fin 2 → ℝ≥0} {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))} (hE : MeasurableSet[obsSigma o] E) :
    (P.map fun ω ↦ (U ω, LimitGame.drift (Fin 2) h (Y ω))) E =
      ∫⁻ x in E, ENNReal.ofReal (obsLikelihood h o x.2) ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  have hEm : MeasurableSet E := obsSigma_le o E hE
  have hdata : Measurable fun ω ↦ (U ω, Y ω) := hP.measurable_U.prodMk hP.measurable_Y
  set G : (Fin 2 → C(ℝ≥0, ℝ)) → Fin 2 → C(ℝ≥0, ℝ) := fun y k ↦
    ⟨fun t ↦ y k t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ with hG
  have hGm : Measurable G :=
    measurable_pi_iff.2 fun k ↦ (measurable_add_mul_min (h k) (o k)).comp (measurable_pi_apply k)
  have hdriftm : Measurable (LimitGame.drift (Fin 2) h) :=
    measurable_pi_iff.2 fun k ↦ ContinuousMap.measurable_iff_eval.2 fun t ↦
      ((continuous_eval_const t).measurable.comp (measurable_pi_apply k)).const_add _
  have hpre : Prod.map id (LimitGame.drift (Fin 2) h) ⁻¹' E = Prod.map id G ⁻¹' E := by
    ext x
    refine mem_iff_of_obsSigma hE rfl fun k s hs ↦ ?_
    simp [LimitGame.drift, hG, hs, add_comm]
  have hmap : P.map (fun ω ↦ (U ω, LimitGame.drift (Fin 2) h (Y ω))) =
      (P.map fun ω ↦ (U ω, Y ω)).map (Prod.map id (LimitGame.drift (Fin 2) h)) := by
    rw [Measure.map_map (measurable_id.prodMap hdriftm) hdata]
    rfl
  rw [hmap, Measure.map_apply (measurable_id.prodMap hdriftm) hEm, hpre,
    ← Measure.map_apply (measurable_id.prodMap hGm) hEm, map_data_eq hP,
    ← Measure.map_prod_map _ _ measurable_id hGm, Measure.map_id, hG, pi_map_add_mul_min,
    prod_withDensity_right (measurable_ofReal_obsLikelihood h o), withDensity_apply _ hEm]

end CameronMartin

section Gaussian

/-- **Gaussian integral**: `∫ e^{-a m² + b m + c} dm = √(π/a) e^{b²/(4a) + c}` for `a > 0`. -/
lemma lintegral_ofReal_exp_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫⁻ m, ENNReal.ofReal (Real.exp (-a * m ^ 2 + b * m + c)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a) + c)) := by
  have hpt : ∀ m : ℝ, Real.exp (-a * m ^ 2 + b * m + c) =
      Real.exp (b ^ 2 / (4 * a) + c) * Real.exp (-a * (m - b / (2 * a)) ^ 2) := by
    intro m
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hint : Integrable fun m : ℝ ↦ Real.exp (-a * m ^ 2 + b * m + c) := by
    simp_rw [hpt]
    exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun m : ℝ ↦ Real.exp (-a * m ^ 2)) (b / (2 * a))
  simp_rw [hpt]
  rw [integral_const_mul, hshift, integral_gaussian, mul_comm]

/-- The likelihood `ℓ_{(m+v, m-v)}(o)` is continuous in the common mean `m`. -/
lemma continuous_obsLikelihood (o : Fin 2 → ℝ≥0) (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) :
    Continuous fun m : ℝ ↦ obsLikelihood ![m + v, m - v] o y := by
  simp only [obsLikelihood, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

/-- Step 1 of `lem:K2-gauss` on the Lebesgue measure, with the factor `e^{-e m²/2}` of the prior
of precision `e`: the exponent is quadratic in `m`, and the terms in `v` of the Gaussian integral
are `2v U^e(o) - 2v² I^e(o)`. -/
lemma lintegral_exp_mul_obsLikelihood (o : Fin 2 → ℝ≥0) {e : ℝ} (he : 0 < (o 0 : ℝ) + o 1 + e)
    (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) :
    ∫⁻ m, ENNReal.ofReal (Real.exp (-(e / 2) * m ^ 2) * obsLikelihood ![m + v, m - v] o y) =
      ENNReal.ofReal (Real.sqrt (Real.pi / (((o 0 : ℝ) + o 1 + e) / 2)) *
        Real.exp ((y 0 (o 0) + y 1 (o 1)) ^ 2 / (2 * ((o 0 : ℝ) + o 1 + e))) *
        Real.exp (2 * v * statU e o y - 2 * v ^ 2 * infoClock e (o 0) (o 1))) := by
  have hpt : ∀ m : ℝ, Real.exp (-(e / 2) * m ^ 2) * obsLikelihood ![m + v, m - v] o y =
      Real.exp (-(((o 0 : ℝ) + o 1 + e) / 2) * m ^ 2 +
        ((y 0 (o 0) + y 1 (o 1)) - v * ((o 0 : ℝ) - o 1)) * m +
        (v * (y 0 (o 0) - y 1 (o 1)) - v ^ 2 * ((o 0 : ℝ) + o 1) / 2)) := by
    intro m
    simp only [obsLikelihood, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Real.exp_add]
    congr 1
    ring
  simp_rw [hpt]
  rw [lintegral_ofReal_exp_quadratic (by linarith), mul_assoc, ← Real.exp_add]
  congr 3
  simp only [statU, infoClock]
  field_simp
  ring

/-- **Step 1 of `lem:K2-gauss`**: `∫ ℓ_{(m+v, m-v)}(o) π_λ(dm) = C_λ(o) e^{2v U^λ(o) - 2v² I^λ(o)}`
with `C_λ(o) = κ_λ √(2π/(t+λ)) e^{(Y_1(o_1) + Y_2(o_2))²/(2(t+λ))}`, `κ_0 = 1` and
`κ_λ = (2π/λ)^{-1/2}` the constant of the density of `𝒩(0, 1/λ)`. -/
lemma exists_lintegral_obsLikelihood {lam : ℝ} (hlam : 0 ≤ lam) (o : Fin 2 → ℝ≥0)
    (ho : 0 < (o 0 : ℝ) + o 1 + lam) :
    ∃ C : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ, Measurable C ∧ (∀ y, 0 < C y) ∧
      ∀ (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)),
        ∫⁻ m, ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) ∂meanPrior lam =
          ENNReal.ofReal (C y * Real.exp (2 * v * statU lam o y -
            2 * v ^ 2 * infoClock lam (o 0) (o 1))) := by
  set κ : ℝ := if lam = 0 then 1 else (Real.sqrt (2 * Real.pi * (1 / lam)))⁻¹ with hκdef
  have hκ : 0 < κ := by
    rw [hκdef]
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne hlam (Ne.symm h)
      positivity
  have hev : ∀ k, Measurable fun y : Fin 2 → C(ℝ≥0, ℝ) ↦ y k (o k) :=
    fun k ↦ (continuous_eval_const _).measurable.comp (measurable_pi_apply k)
  refine ⟨fun y ↦ κ * (Real.sqrt (Real.pi / (((o 0 : ℝ) + o 1 + lam) / 2)) *
    Real.exp ((y 0 (o 0) + y 1 (o 1)) ^ 2 / (2 * ((o 0 : ℝ) + o 1 + lam)))), ?_, fun y ↦ ?_,
    fun v y ↦ ?_⟩
  · exact measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp
      ((((hev 0).add (hev 1)).pow_const 2).div_const _)))
  · have : 0 < Real.sqrt (Real.pi / (((o 0 : ℝ) + o 1 + lam) / 2)) :=
      Real.sqrt_pos.2 (div_pos Real.pi_pos (by linarith))
    positivity
  have hL : Measurable fun m : ℝ ↦ ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) :=
    ENNReal.measurable_ofReal.comp (continuous_obsLikelihood o v y).measurable
  rcases eq_or_lt_of_le hlam with h0 | hpos
  · subst h0
    have := lintegral_exp_mul_obsLikelihood o (e := 0) ho v y
    simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, one_mul] at this
    simp only [meanPrior, ite_true, hκdef, one_mul, this]
  · have hv : (1 / lam).toNNReal ≠ 0 := by simp [hpos]
    have hpt : ∀ m, gaussianPDF 0 (1 / lam).toNNReal m *
        ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) =
        ENNReal.ofReal κ * ENNReal.ofReal
          (Real.exp (-(lam / 2) * m ^ 2) * obsLikelihood ![m + v, m - v] o y) := by
      intro m
      rw [gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hκ.le, ← mul_assoc]
      congr 3
      · rw [Real.coe_toNNReal _ (one_div_pos.2 hpos).le, hκdef]
        simp [hpos.ne']
      · rw [Real.coe_toNNReal _ (one_div_pos.2 hpos).le]
        congr 1
        field_simp
        ring
    rw [meanPrior_of_pos hpos, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hL]
    simp only [Pi.mul_apply, hpt]
    have hc := continuous_obsLikelihood o v y
    rw [lintegral_const_mul _ (Continuous.measurable
      (by fun_prop : Continuous fun m : ℝ ↦
        Real.exp (-(lam / 2) * m ^ 2) * obsLikelihood ![m + v, m - v] o y)).ennreal_ofReal,
      lintegral_exp_mul_obsLikelihood o ho v y, ← ENNReal.ofReal_mul hκ.le]
    congr 1
    ring

end Gaussian

section Prior

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- The prior `π_λ` of the common mean is s-finite. -/
lemma sFinite_meanPrior (lam : ℝ) : SFinite (meanPrior lam) := by
  unfold meanPrior
  split_ifs <;> infer_instance

/-- The statistic `U^λ(o)` is `𝒦_o`-measurable. -/
lemma measurable_obsSigma_statU (lam : ℝ) (o : Fin 2 → ℝ≥0) :
    Measurable[obsSigma o] fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ statU lam o x.2 := by
  have h0 := measurable_obsSigma_eval (o := o) (k := 0) le_rfl
  have h1 := measurable_obsSigma_eval (o := o) (k := 1) le_rfl
  simp only [statU]
  exact ((h0.sub h1).sub (((h0.add h1).mul_const _).div_const _)).div_const 2

/-- The likelihood `ℓ_{(m+v, m-v)}(o)` of the data is jointly measurable in `m` and the data. -/
lemma measurable_obsLikelihood_mean (o : Fin 2 → ℝ≥0) (v : ℝ) :
    Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦
      ENNReal.ofReal (obsLikelihood ![p.1 + v, p.1 - v] o p.2.2) := by
  have h0 : Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦ p.2.2 0 (o 0) :=
    (measurable_data_eval 0 (o 0)).comp measurable_snd
  have h1 : Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦ p.2.2 1 (o 1) :=
    (measurable_data_eval 1 (o 1)).comp measurable_snd
  simp only [obsLikelihood, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

/-- The density `C_λ(o) e^{2v U^λ(o) - 2v² I^λ(o)}` is jointly measurable in `v` and the data. -/
lemma measurable_density {C : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ} (hCm : Measurable C) (lam : ℝ)
    (o : Fin 2 → ℝ≥0) :
    Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦ ENNReal.ofReal (C p.2.2 *
      Real.exp (2 * p.1 * statU lam o p.2.2 - 2 * p.1 ^ 2 * infoClock lam (o 0) (o 1))) := by
  have hU : Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦ statU lam o p.2.2 :=
    ((measurable_obsSigma_statU lam o).mono (obsSigma_le o) le_rfl).comp measurable_snd
  have hC : Measurable fun p : ℝ × (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) ↦ C p.2.2 :=
    (hCm.comp measurable_snd).comp measurable_snd
  fun_prop

/-- **Integrating the common mean** on `𝒦_o`: given Step 1 with the constant `C`, the law of the
data under `h = (m + v, m - v)`, integrated in `m` against `π_λ`, has on `𝒦_o` the density
`C_λ(o) e^{2v U^λ(o) - 2v² I^λ(o)}` with respect to `ℚ⁰`. -/
lemma lintegral_map_drift_meanPrior (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {lam : ℝ}
    {o : Fin 2 → ℝ≥0} {C : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ}
    (hC : ∀ (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)),
      ∫⁻ m, ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) ∂meanPrior lam =
        ENNReal.ofReal (C y * Real.exp (2 * v * statU lam o y -
          2 * v ^ 2 * infoClock lam (o 0) (o 1))))
    (v : ℝ) {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))} (hE : MeasurableSet[obsSigma o] E) :
    ∫⁻ m, (P.map fun ω ↦ (U ω, LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω))) E
        ∂meanPrior lam =
      ∫⁻ x in E, ENNReal.ofReal (C x.2 * Real.exp (2 * v * statU lam o x.2 -
        2 * v ^ 2 * infoClock lam (o 0) (o 1))) ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  have := sFinite_meanPrior lam
  have := hP.isProbabilityMeasure
  simp_rw [map_drift_apply_of_obsSigma hP _ hE]
  rw [lintegral_lintegral_swap (measurable_obsLikelihood_mean o v).aemeasurable]
  exact lintegral_congr fun x ↦ hC v x.2

/-- The map `(m, ω) ↦ (ζ(ω), drift (m + v, m - v) (Y(ω)))` that defines `ℙ_v` is measurable. -/
lemma measurable_priorLaw_map (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (v : ℝ) :
    Measurable fun p : ℝ × Ω ↦
      (U p.2, LimitGame.drift (Fin 2) ![p.1 + v, p.1 - v] (Y p.2)) := by
  refine (hP.measurable_U.comp measurable_snd).prodMk (measurable_pi_iff.2 fun k ↦
    ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_)
  have hY : Measurable fun p : ℝ × Ω ↦ Y p.2 k t :=
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply k)).comp
      (hP.measurable_Y.comp measurable_snd)
  have hv : Measurable fun p : ℝ × Ω ↦ (![p.1 + v, p.1 - v] : Fin 2 → ℝ) k := by
    fin_cases k
    · exact measurable_fst.add_const v
    · exact measurable_fst.sub_const v
  exact (hv.mul_const _).add hY

/-- `ℙ_v` on `𝒦_o`: `ℙ_v(E) = ∫_E C_λ(o) e^{2v U^λ(o) - 2v² I^λ(o)} dℚ⁰`. -/
lemma priorLaw_apply_of_obsSigma (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {lam : ℝ}
    {o : Fin 2 → ℝ≥0} {C : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ}
    (hC : ∀ (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)),
      ∫⁻ m, ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) ∂meanPrior lam =
        ENNReal.ofReal (C y * Real.exp (2 * v * statU lam o y -
          2 * v ^ 2 * infoClock lam (o 0) (o 1))))
    (v : ℝ) {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))} (hE : MeasurableSet[obsSigma o] E) :
    priorLaw P U Y lam v E =
      ∫⁻ x in E, ENNReal.ofReal (C x.2 * Real.exp (2 * v * statU lam o x.2 -
        2 * v ^ 2 * infoClock lam (o 0) (o 1))) ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  have := sFinite_meanPrior lam
  have := hP.isProbabilityMeasure
  have hEm : MeasurableSet E := obsSigma_le o E hE
  have hF := measurable_priorLaw_map hP v
  rw [priorLaw, Measure.map_apply hF hEm, Measure.prod_apply (hF hEm),
    ← lintegral_map_drift_meanPrior hP hC v hE]
  refine lintegral_congr fun m ↦ ?_
  have hG : Measurable fun ω ↦ (U ω, LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hG hEm]
  rfl

/-- On `𝒦_o`, `ℚ = ℙ_0` is `C_λ(o) · ℚ⁰`: for a `𝒦_o`-measurable `g ≥ 0`,
`∫ g dℚ = ∫ C_λ(o) g dℚ⁰`. -/
lemma lintegral_priorLaw_zero (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {lam : ℝ}
    {o : Fin 2 → ℝ≥0} {C : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ} (hCm : Measurable C)
    (hC : ∀ (v : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)),
      ∫⁻ m, ENNReal.ofReal (obsLikelihood ![m + v, m - v] o y) ∂meanPrior lam =
        ENNReal.ofReal (C y * Real.exp (2 * v * statU lam o y -
          2 * v ^ 2 * infoClock lam (o 0) (o 1))))
    {g : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞} (hg : Measurable[obsSigma o] g) :
    ∫⁻ x, g x ∂priorLaw P U Y lam 0 =
      ∫⁻ x, ENNReal.ofReal (C x.2) * g x ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  have hle := obsSigma_le o
  have hCm' : Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ ENNReal.ofReal (C x.2) :=
    (hCm.comp measurable_snd).ennreal_ofReal
  have htrim : (priorLaw P U Y lam 0).trim hle =
      ((P.map fun ω ↦ (U ω, Y ω)).withDensity fun x ↦ ENNReal.ofReal (C x.2)).trim hle := by
    refine @Measure.ext _ (obsSigma o) _ _ fun E hE ↦ ?_
    rw [trim_measurableSet_eq hle hE, trim_measurableSet_eq hle hE,
      priorLaw_apply_of_obsSigma hP hC 0 hE, withDensity_apply _ (hle E hE)]
    simp
  rw [← lintegral_trim hle hg, htrim, lintegral_trim hle hg,
    lintegral_withDensity_eq_lintegral_mul _ hCm' (hg.mono hle le_rfl)]
  rfl

/-- **`lem:K2-gauss`(ii), the density** [INC-P001, Lemma `lem:K2-gauss`(ii), Step 2]: for `λ > 0`
and `E ∈ 𝒦_o`, `ℙ_v(E) = ∫_E exp(2v U^λ(o) - 2v² I^λ(o)) dℚ`, `ℚ = ℙ_0`. -/
lemma priorLaw_eq_setLIntegral (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {lam : ℝ}
    (hlam : 0 < lam) (o : Fin 2 → ℝ≥0) (v : ℝ) {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))}
    (hE : MeasurableSet[obsSigma o] E) :
    priorLaw P U Y lam v E =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (2 * v * statU lam o x.2 -
        2 * v ^ 2 * infoClock lam (o 0) (o 1))) ∂priorLaw P U Y lam 0 := by
  have ho : 0 < (o 0 : ℝ) + o 1 + lam := by positivity
  obtain ⟨C, hCm, hCpos, hC⟩ := exists_lintegral_obsLikelihood hlam.le o ho
  have hg : Measurable[obsSigma o] (E.indicator fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal (Real.exp (2 * v * statU lam o x.2 -
        2 * v ^ 2 * infoClock lam (o 0) (o 1)))) :=
    (((measurable_obsSigma_statU lam o).const_mul _).sub_const _).exp.ennreal_ofReal.indicator hE
  have hEm : MeasurableSet E := obsSigma_le o E hE
  rw [priorLaw_apply_of_obsSigma hP hC v hE, ← lintegral_indicator hEm,
    ← lintegral_indicator hEm, lintegral_priorLaw_zero hP hCm hC hg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E
  · simp only [indicator_of_mem hx]
    rw [ENNReal.ofReal_mul (hCpos x.2).le]
  · simp [indicator_of_notMem hx]

end Prior

/-- [INC-P001, Lemma `lem:K2-gauss`(i)] Let `λ ≥ 0` and let `o` be an observation point with
`t(o) + λ > 0`. There is a positive random variable `C_λ(o)`, a function of the observed paths that
does not depend on the half-gap `v`, such that for every `v`
`∫ ℓ_{(m+v, m-v)}(o) π_λ(dm) = C_λ(o) exp(2v U^λ(o) - 2v² I^λ(o))`, where `π_λ = 𝒩(0, 1/λ)` if
`λ > 0` and the Lebesgue measure if `λ = 0`. In particular, for a prior `ρ` on `v` and the prior
`π_λ` on `m`, the posterior of `v` given `𝒦_o` is proportional to
`ρ(dv) exp(2v U^λ(o) - 2v² I^λ(o))`.

The first claim is `exists_lintegral_obsLikelihood` (the paper's Step 1); the posterior claim
follows from the Cameron–Martin formula on `𝒦_o` (`map_drift_apply_of_obsSigma`) by Tonelli's
theorem (`lintegral_map_drift_meanPrior`). -/
theorem twoArm_reduction_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 ≤ lam) (o : Fin 2 → NNReal) (ho : 0 < (o 0 : ℝ) + o 1 + lam) :
    ∃ C : (Fin 2 → ContinuousMap NNReal ℝ) → ℝ, Measurable C ∧ (∀ y, 0 < C y) ∧
      (∀ (v : ℝ) (y : Fin 2 → ContinuousMap NNReal ℝ),
        ∫⁻ m, ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.obsLikelihood ![m + v, m - v] o y)
            ∂Incognita.StochasticBandits.TwoArm.meanPrior lam =
          ENNReal.ofReal (C y * Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o y -
            2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1)))) ∧
      ∀ (ρ : MeasureTheory.Measure ℝ), MeasureTheory.SFinite ρ →
        ∀ (A : Set ℝ), MeasurableSet A →
        ∀ (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ))),
          @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E →
          ∫⁻ v in A, ∫⁻ m,
              (P.map fun ω ↦ (U ω,
                Incognita.StochasticBandits.LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω))) E
              ∂Incognita.StochasticBandits.TwoArm.meanPrior lam ∂ρ =
            ∫⁻ x in E, ENNReal.ofReal (C x.2) * ∫⁻ v in A, ENNReal.ofReal
              (Real.exp (2 * v * Incognita.StochasticBandits.TwoArm.statU lam o x.2 -
                2 * v ^ 2 * Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))) ∂ρ
              ∂(P.map fun ω ↦ (U ω, Y ω)) := by
  obtain ⟨C, hCm, hCpos, hC⟩ := exists_lintegral_obsLikelihood hlam o ho
  refine ⟨C, hCm, hCpos, hC, fun ρ hρ A hA E hE ↦ ?_⟩
  have := hP.isProbabilityMeasure
  have hU : Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ statU lam o x.2 :=
    (measurable_obsSigma_statU lam o).mono (obsSigma_le o) le_rfl
  simp_rw [lintegral_map_drift_meanPrior hP hC _ hE]
  rw [lintegral_lintegral_swap (measurable_density hCm lam o).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [ENNReal.ofReal_mul (hCpos x.2).le]
  exact lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))

/-- [INC-P001, Lemma `lem:K2-cost`] Let `d > 0` and `λ > 0`. For every observation point `o` and
every event `E ∈ 𝒦_o`, `2d · ½ ℙ_{-d}(E) = E_ℚ[1_E g_1(U^λ(o), I^λ(o))]` and
`2d · ½ ℙ_{+d}(E) = E_ℚ[1_E g_2(U^λ(o), I^λ(o))]`.

As in the paper, from the density of `ℙ_{∓d}` with respect to `ℚ` on `𝒦_o`
(`priorLaw_eq_setLIntegral`, `lem:K2-gauss`(ii)), multiplied by `2d · ½ = d`. The hypothesis
`d > 0` is not used. -/
theorem twoArm_cost
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam : ℝ) (hlam : 0 < lam) (d : ℝ) (_hd : 0 < d) (o : Fin 2 → NNReal)
    (E : Set (ℝ × (Fin 2 → ContinuousMap NNReal ℝ)))
    (hE : @MeasurableSet _ (Incognita.StochasticBandits.TwoArm.obsSigma o) E) :
    2 * d * (1 / 2) * (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam (-d) E).toReal =
        ∫ x in E, Incognita.StochasticBandits.TwoArm.costRate1 d
            (Incognita.StochasticBandits.TwoArm.statU lam o x.2)
            (Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))
          ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0 ∧
    2 * d * (1 / 2) * (Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam d E).toReal =
        ∫ x in E, Incognita.StochasticBandits.TwoArm.costRate2 d
            (Incognita.StochasticBandits.TwoArm.statU lam o x.2)
            (Incognita.StochasticBandits.TwoArm.infoClock lam (o 0) (o 1))
          ∂Incognita.StochasticBandits.TwoArm.priorLaw P U Y lam 0 := by
  have hU : Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ statU lam o x.2 :=
    (measurable_obsSigma_statU lam o).mono (obsSigma_le o) le_rfl
  have key : ∀ v : ℝ, (priorLaw P U Y lam v E).toReal =
      ∫ x in E, Real.exp (2 * v * statU lam o x.2 - 2 * v ^ 2 * infoClock lam (o 0) (o 1))
        ∂priorLaw P U Y lam 0 := by
    intro v
    rw [priorLaw_eq_setLIntegral hP hlam o v hE, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Measurable.aestronglyMeasurable (by fun_prop))]
  constructor
  · rw [key, ← integral_const_mul]
    congr with x
    rw [costRate1]
    ring_nf
  · rw [key, ← integral_const_mul]
    congr with x
    rw [costRate2]
    ring_nf

end Incognita.P001
