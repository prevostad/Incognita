/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models
public import LMLExplore.Bandits.LaiRobbins
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # P007, `lem:kurt`: the kurtosis model

Proofs of the four frozen statements of [INC-P007, Lemma `lem:kurt`], each with exactly the type of
`Incognita.Statements.P007.<name>`:

* (i) `kurtosis_ge_one`: `kurt(P) ≥ 1`, from `Var[(X - m(P))²] ≥ 0` (Jensen's inequality in the
  paper);
* (ii) `kurtosis_affine`: invariance under `φ(x) = c + b x`, `b > 0`. Each claim is proved in one
  direction for every affine map (`kurtosis_map_affine`, `map_affine_mem_kurtosisLaws`,
  `dInf_kurtosisLaws_map_affine_le`), and the other direction is the same claim for the inverse
  map `y ↦ -c / b + b⁻¹ y` (`map_affine_map_affine_inv`). The invariance of `KL` is Mathlib's data
  processing inequality `klDiv_map_le` applied to `φ` and to its inverse;
* (iii) `kurtosisLaws_witnesses`: `kurt(Ber(1/2)) = 1`, and `kurt(𝒩(μ₀, v)) = 3` (Tau Ceti's
  `integral_sub_pow_four_gaussianReal`);
* (iv) `kurtosisLaws_exclusions`: `δ_x` has variance `0` (`dirac_not_mem_kurtosisLaws`), and
  `kurt(Ber(p)) = 1 / v - 3` with `v = p (1 - p)` (`kurtosis_bernoulliMeasure`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits

open scoped ENNReal NNReal unitInterval

open TauCeti.Probability

namespace Incognita.P007

open Incognita.StochasticBandits

/-! ### Fourth moments -/

/-- `(u + w)⁴ ≤ 8 (u⁴ + w⁴)`: the difference is `(u - w)⁴ + 6 (u² - w²)²`. -/
lemma add_pow_four_le (u w : ℝ) : (u + w) ^ 4 ≤ 8 * (u ^ 4 + w ^ 4) := by
  nlinarith [sq_nonneg ((u - w) ^ 2), sq_nonneg (u ^ 2 - w ^ 2)]

/-- A law with a finite fourth moment has a finite mean: `|x| ≤ 1 + x⁴`. -/
lemma integrable_id_of_integrable_pow_four {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) : Integrable id P := by
  refine Integrable.mono' ((integrable_const 1).add h4) measurable_id.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [id, Real.norm_eq_abs, Pi.add_apply]
  rcases le_total |x| 1 with h | h
  · linarith [show 0 ≤ x ^ 4 by positivity]
  · have h2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [h2]

/-- The fourth moment stays finite under `x ↦ c + b x`. -/
lemma integrable_pow_four_affine {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) (c b : ℝ) :
    Integrable (fun x ↦ (c + b * x) ^ 4) P := by
  refine Integrable.mono' (((integrable_const (c ^ 4)).add (h4.const_mul (b ^ 4))).const_mul 8)
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := add_pow_four_le c (b * x)
  simp only [Pi.add_apply]
  linarith [show (b * x) ^ 4 = b ^ 4 * x ^ 4 by ring]

/-! ### Item (i) -/

/-- [INC-P007, Lemma `lem:kurt`(i)] A law with `∫ x⁴ dP < ∞` and `σ²(P) > 0` has `kurt(P) ≥ 1`:
with `Y = X - m(P)`, `E[Y⁴] - E[Y²]² = Var[Y²] ≥ 0`. -/
theorem kurtosis_ge_one {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (h4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hv : 0 < ProbabilityTheory.variance id P) :
    1 ≤ Incognita.StochasticBandits.kurtosis P := by
  set m := ∫ x, id x ∂P
  have hY4 : Integrable (fun x ↦ (x - m) ^ 4) P := by
    simpa [sub_eq_add_neg, add_comm] using integrable_pow_four_affine h4 (-m) 1
  have hmem : MemLp (fun x ↦ (x - m) ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa [← pow_mul] using hY4
  have hvar := variance_nonneg (fun x ↦ (x - m) ^ 2) P
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, ← pow_mul] at hvar
  have hv2 : variance id P = ∫ x, (x - m) ^ 2 ∂P :=
    variance_eq_integral measurable_id.aemeasurable
  have hc4 : centralMoment id 4 P = ∫ x, (x - m) ^ 4 ∂P := rfl
  rw [kurtosis, one_le_div (pow_pos hv 2), hc4, hv2]
  linarith

/-! ### Item (ii): affine maps -/

/-- The mean of `φ_# P`, `φ(x) = c + b x`, is `c + b m(P)`. -/
lemma integral_id_map_affine {P : Measure ℝ} [IsProbabilityMeasure P] (hP : Integrable id P)
    (c b : ℝ) :
    ∫ y, id y ∂(P.map fun x ↦ c + b * x) = c + b * ∫ x, id x ∂P := by
  have hP' : Integrable (fun x : ℝ ↦ x) P := hP
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id]
  rw [integral_add (integrable_const c) (hP'.const_mul b), integral_const, integral_const_mul]
  simp

/-- The variance of `φ_# P`, `φ(x) = c + b x`, is `b² σ²(P)`. -/
lemma variance_id_map_affine {P : Measure ℝ} [IsProbabilityMeasure P] (c b : ℝ) :
    variance id (P.map fun x ↦ c + b * x) = b ^ 2 * variance id P := by
  rw [variance_id_map (by fun_prop), variance_const_add (by fun_prop) c]
  exact variance_const_mul b id P

/-- `kurt(φ_# P) = kurt(P)` for `φ(x) = c + b x`, `b ≠ 0`, when `∫ x⁴ dP < ∞`: the centred fourth
moment is multiplied by `b⁴` and the variance by `b²`. -/
lemma kurtosis_map_affine {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) (c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    kurtosis (P.map fun x ↦ c + b * x) = kurtosis P := by
  have hP := integrable_id_of_integrable_pow_four h4
  have hc4 : centralMoment id 4 (P.map fun x ↦ c + b * x) = b ^ 4 * centralMoment id 4 P := by
    change ∫ y, (y - ∫ z, id z ∂(P.map fun x ↦ c + b * x)) ^ 4 ∂(P.map fun x ↦ c + b * x) =
      b ^ 4 * ∫ x, (x - ∫ z, id z ∂P) ^ 4 ∂P
    rw [integral_id_map_affine hP, integral_map (by fun_prop) (by fun_prop),
      ← integral_const_mul (b ^ 4)]
    congr 1
    funext x
    simp only [id]
    ring
  rw [kurtosis, kurtosis, hc4, variance_id_map_affine, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (pow_ne_zero _ hb)]

/-- `φ_# P ∈ 𝓗_κ` for `P ∈ 𝓗_κ` and `φ(x) = c + b x`, `b ≠ 0`. -/
lemma map_affine_mem_kurtosisLaws {κ : ℝ} {P : Measure ℝ} (hP : P ∈ kurtosisLaws κ) (c : ℝ)
    {b : ℝ} (hb : b ≠ 0) : P.map (fun x ↦ c + b * x) ∈ kurtosisLaws κ := by
  obtain ⟨hprob, h4, hv, hk⟩ := hP
  refine ⟨inferInstance,
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_pow_four_affine h4 c b),
    ?_, (kurtosis_map_affine h4 c hb).symm ▸ hk⟩
  rw [variance_id_map_affine]
  positivity

/-- The map `y ↦ -c / b + b⁻¹ y` undoes `x ↦ c + b x`, `b ≠ 0`. -/
lemma map_affine_map_affine_inv (P : Measure ℝ) (c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (P.map fun x ↦ c + b * x).map (fun y ↦ -c / b + b⁻¹ * y) = P := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := P)
  funext x
  simp only [Function.comp_apply, id_eq]
  field_simp
  ring

/-- `𝒦_inf(φ_# P, φ(μ); 𝓗_κ) ≤ 𝒦_inf(P, μ; 𝓗_κ)` for `φ(x) = c + b x`, `b > 0`: for a
competitor `Q`, `φ_# Q` is a competitor at the level `φ(μ)` and
`KL(φ_# P, φ_# Q) ≤ KL(P, Q)` (data processing, Mathlib's `klDiv_map_le`). -/
lemma dInf_kurtosisLaws_map_affine_le {κ : ℝ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (c : ℝ) {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    dInf (kurtosisLaws κ) (P.map fun x ↦ c + b * x) (c + b * μ) ≤ dInf (kurtosisLaws κ) P μ := by
  refine le_dInf_iff.2 fun Q hQ hQμ ↦ ?_
  have := hQ.1
  have hQi := integrable_id_of_integrable_pow_four hQ.2.1
  refine (dInf_le (map_affine_mem_kurtosisLaws hQ c hb.ne') ?_).trans
    (klDiv_map_le P Q (by fun_prop))
  rw [integral_id_map_affine hQi]
  have := mul_lt_mul_of_pos_left hQμ hb
  linarith

/-- [INC-P007, Lemma `lem:kurt`(ii)] For `c ∈ ℝ`, `b > 0` and `φ(x) = c + b x`: `kurt(φ_# P) =
kurt(P)` when `∫ x⁴ dP < ∞`; `φ_# P ∈ 𝓗_κ ↔ P ∈ 𝓗_κ`; and
`𝒦_inf(φ_# P, φ(μ); 𝓗_κ) = 𝒦_inf(P, μ; 𝓗_κ)`. The positive variance and `κ > 1` are not used. -/
@[nolint unusedArguments]
theorem kurtosis_affine {κ : ℝ} (_hκ : 1 < κ) (c : ℝ) {b : ℝ}
    (hb : 0 < b) {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] :
    let φ : ℝ → ℝ := fun x ↦ c + b * x
    (MeasureTheory.Integrable (fun x ↦ x ^ 4) P → 0 < ProbabilityTheory.variance id P →
      Incognita.StochasticBandits.kurtosis (P.map φ) = Incognita.StochasticBandits.kurtosis P) ∧
      (P.map φ ∈ Incognita.StochasticBandits.kurtosisLaws κ ↔
        P ∈ Incognita.StochasticBandits.kurtosisLaws κ) ∧
      ∀ μ : ℝ,
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (P.map φ) (φ μ) =
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  intro φ
  have hinv := map_affine_map_affine_inv P c hb.ne'
  refine ⟨fun h4 _ ↦ kurtosis_map_affine h4 c hb.ne', ⟨fun h ↦ ?_, fun h ↦
    map_affine_mem_kurtosisLaws h c hb.ne'⟩, fun μ ↦ le_antisymm
      (dInf_kurtosisLaws_map_affine_le P c hb μ) ?_⟩
  · rw [← hinv]
    exact map_affine_mem_kurtosisLaws h _ (inv_ne_zero hb.ne')
  · have h := dInf_kurtosisLaws_map_affine_le (κ := κ) (P.map φ) (-c / b) (inv_pos.2 hb) (φ μ)
    have hμ : -c / b + b⁻¹ * φ μ = μ := by
      simp only [φ]
      field_simp
      ring
    rwa [hinv, hμ] at h

/-! ### Items (iii) and (iv): Bernoulli and Gaussian laws -/

/-- A Bernoulli law on `{0, 1}` has a finite fourth moment. -/
lemma integrable_pow_four_bernoulliMeasure (p : I) :
    Integrable (fun x : ℝ ↦ x ^ 4) Ber((1 : ℝ), 0, p) := by
  rw [bernoulliMeasure_def]
  exact (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
    (integrable_dirac (by simp)).smul_measure_nnreal

/-- `kurt(Ber(p)) = (1 - 3 v) / v` with `v = p (1 - p)`: the centred fourth moment is
`p (1 - p)⁴ + (1 - p) p⁴ = v (1 - 3 v)`, the variance `v`. -/
lemma kurtosis_bernoulliMeasure (p : I) :
    kurtosis Ber((1 : ℝ), 0, p) =
      (1 - 3 * ((p : ℝ) * (1 - p))) * ((p : ℝ) * (1 - p)) / ((p : ℝ) * (1 - p)) ^ 2 := by
  have hc4 : centralMoment id 4 Ber((1 : ℝ), 0, p) =
      (1 - 3 * ((p : ℝ) * (1 - p))) * ((p : ℝ) * (1 - p)) := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_bernoulliMeasure]
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    ring
  rw [kurtosis, hc4, variance_id_bernoulliMeasure]

/-- `kurt(𝒩(μ₀, v)) = 3` for `v > 0`, and `𝒩(μ₀, v)` has a finite fourth moment. -/
lemma kurtosis_gaussianReal (μ₀ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun x ↦ x ^ 4) (gaussianReal μ₀ v) ∧ kurtosis (gaussianReal μ₀ v) = 3 := by
  refine ⟨?_, ?_⟩
  · have h := (memLp_id_gaussianReal' (μ := μ₀) (v := v) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  · have hc4 : centralMoment id 4 (gaussianReal μ₀ v) = 3 * (v : ℝ) ^ 2 := by
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal]
      exact integral_sub_pow_four_gaussianReal μ₀ v
    have hv' : (v : ℝ) ≠ 0 := by positivity
    rw [kurtosis, hc4, variance_id_gaussianReal]
    field_simp

/-- [INC-P007, Lemma `lem:kurt`(iii)] (witnesses) For `κ > 1`, `Ber(1/2) ∈ 𝓗_κ` (its kurtosis is
`1`), and `𝒩(μ₀, v) ∈ 𝓗_κ` if and only if `κ ≥ 3` (its kurtosis is `3`). -/
theorem kurtosisLaws_witnesses {κ : ℝ} (hκ : 1 < κ) :
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 / 2)) ∈
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      ∀ (μ₀ : ℝ) (v : NNReal), 0 < v →
        (ProbabilityTheory.gaussianReal μ₀ v ∈ Incognita.StochasticBandits.kurtosisLaws κ ↔
          3 ≤ κ) := by
  refine ⟨?_, fun μ₀ v hv ↦ ?_⟩
  · set p : I := Set.projIcc 0 1 zero_le_one (1 / 2)
    have hp : (p : ℝ) = 1 / 2 := by
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2) : Set.Icc (0 : ℝ) 1) : ℝ) = 1 / 2
      rw [Set.projIcc_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
    refine ⟨inferInstance, integrable_pow_four_bernoulliMeasure p, ?_, ?_⟩
    · rw [variance_id_bernoulliMeasure, hp]
      norm_num
    · rw [kurtosis_bernoulliMeasure, hp]
      norm_num
      exact hκ.le
  · obtain ⟨h4, hk⟩ := kurtosis_gaussianReal μ₀ hv
    refine ⟨fun h ↦ hk ▸ h.2.2.2, fun h ↦ ⟨inferInstance, h4, ?_, hk ▸ h⟩⟩
    rw [variance_id_gaussianReal]
    exact_mod_cast hv

/-- [INC-P007, Lemma `lem:kurt`(iv)] (exclusions) For `κ > 1`, `δ_x ∉ 𝓗_κ` (variance `0`), and
`Ber(p) ∉ 𝓗_κ` when `0 < p < 1` and `v = p (1 - p) < 1 / (κ + 3)`: then
`kurt(Ber(p)) = 1 / v - 3 > κ`. -/
theorem kurtosisLaws_exclusions {κ : ℝ} (hκ : 1 < κ) :
    (∀ x : ℝ, MeasureTheory.Measure.dirac x ∉ Incognita.StochasticBandits.kurtosisLaws κ) ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
        (p : ℝ) * (1 - (p : ℝ)) < 1 / (κ + 3) →
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p ∉
          Incognita.StochasticBandits.kurtosisLaws κ := by
  refine ⟨fun x ↦ dirac_not_mem_kurtosisLaws κ x, fun p hp0 hp1 hpv hmem ↦ ?_⟩
  have hk := hmem.2.2.2
  set v := (p : ℝ) * (1 - p) with hv
  have hv0 : 0 < v := mul_pos hp0 (sub_pos.2 hp1)
  rw [kurtosis_bernoulliMeasure, ← hv, pow_two, ← div_div, mul_div_cancel_right₀ _ hv0.ne',
    div_le_iff₀ hv0] at hk
  rw [lt_div_iff₀ (by linarith)] at hpv
  nlinarith

end Incognita.P007
