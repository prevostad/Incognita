/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P005.LargestAtom

/-! # P005, `lem:G`(a), (b), (d), `lem:repr` and `lem:mixkl`: the normalised class

Proofs of the frozen statements of [INC-P005, Lemma `lem:G`] items (a), (b) and (d), of
[INC-P005, Lemma `lem:repr`] and of [INC-P005, Lemma `lem:mixkl`], following the paper's proofs.
The normalising map `τ_{c,s}` is `x ↦ (x - c) / s`; its inverse is `y ↦ c + s y`.

* `normalised_moments` (`lem:G`(a)): the moments of a law of `𝒢`; Jensen's `v₄ ≥ v₂²` is P007's
  `kurtosis_ge_one`.
* `kurtosisLaws_iff_normalised` (`lem:G`(b)), from `mem_normalisedKurtosisLaws_of_mem` (a law of
  `𝓗_κ` with mean `0` and variance `1` is in `𝒢`) and P007's `map_affine_mem_kurtosisLaws`.
* `kinf_affine` (`lem:G`(d)): P007's `kurtosis_affine`.
* `kinf_repr` (`lem:repr`), from `iInf_klDiv_mean_mem_eq`, which proves both identities at once for
  a set `C` of admissible means (`[μ, ∞)` and `(μ, ∞)`), and from the invariance
  `klDiv_map_normalise` of `KL` under `τ_{c,s}`.
* `klDiv_mixture_le` (`lem:mixkl`): `Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-! ### Divergence from a mixture -/

/-- [INC-P005, Lemma `lem:mixkl`] Let `P, Q, Q'` be laws and `θ ∈ (0, 1]` with `Q' ≥ θ Q` as
measures. Then `KL(P, Q') ≤ KL(P, Q) + log (1/θ)`: the case `c = θ` of
`Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le`. -/
theorem klDiv_mixture_le
    (P Q Q' : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure Q']
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (hQ : ENNReal.ofReal θ • Q ≤ Q') :
    InformationTheory.klDiv P Q' ≤
      InformationTheory.klDiv P Q + ENNReal.ofReal (Real.log (1 / θ)) := by
  have h := Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le (μ := P) (ν := Q) (Q := Q')
    (c := θ.toNNReal) (Real.toNNReal_pos.2 hθ.1) (by rw [ENNReal.smul_def]; exact hQ)
  rwa [Real.coe_toNNReal _ hθ.1.le, ← Real.log_inv, ← one_div] at h

/-! ### Moments of the laws of `𝒢` -/

/-- `∫ φ_κ dQ = ∫ y⁴ dQ - 2 κ ∫ y² dQ + κ` for a law with a finite fourth moment. -/
lemma integral_kurtQuartic {κ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h4 : Integrable (fun y ↦ y ^ 4) Q) :
    ∫ y, kurtQuartic κ y ∂Q = ∫ y, y ^ 4 ∂Q - 2 * κ * ∫ y, y ^ 2 ∂Q + κ := by
  have h2 : Integrable (fun y ↦ y ^ 2) Q := by
    simpa using integrable_sub_pow h4 0 (k := 2) (by norm_num)
  have h42 : Integrable (fun y ↦ y ^ 4 - 2 * κ * y ^ 2) Q := h4.sub (h2.const_mul _)
  simp only [kurtQuartic]
  rw [integral_add h42 (integrable_const _), integral_sub h4 (h2.const_mul _),
    integral_const_mul]
  simp

/-- For a law of mean `0`, the variance is `∫ y² dQ` (Mathlib's `variance_of_integral_eq_zero`) and
the centred fourth moment `∫ y⁴ dQ`. -/
lemma variance_centralMoment_of_mean_zero {Q : Measure ℝ}
    (h1 : ∫ y, y ∂Q = 0) :
    variance id Q = ∫ y, y ^ 2 ∂Q ∧ centralMoment id 4 Q = ∫ y, y ^ 4 ∂Q :=
  ⟨variance_of_integral_eq_zero measurable_id.aemeasurable h1,
    by simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, h1, sub_zero]⟩

/-- [INC-P005, Lemma `lem:G`(a)] Let `κ > 1`. Every `Q ∈ 𝒢` has
`v₂ := ∫ y² dQ ∈ [κ - √(κ² - κ), κ + √(κ² - κ)]`, `∫ y⁴ dQ ≤ 2 κ v₂ - κ < 4 κ²` and
`kurt(Q) ≤ κ`; so `𝒢 ⊆ 𝓗_κ`, and every law of `𝒢` has mean `0`. Jensen's `v₄ ≥ v₂²` is P007's
`kurtosis_ge_one`; with `∫ φ_κ dQ = v₄ - 2 κ v₂ + κ ≤ 0` it gives `(v₂ - κ)² ≤ κ² - κ`. -/
theorem normalised_moments {κ : ℝ} (hκ : 1 < κ) :
    Incognita.StochasticBandits.normalisedKurtosisLaws κ ⊆
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      ∀ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
        κ - √(κ ^ 2 - κ) ≤ ∫ y, y ^ 2 ∂Q ∧ ∫ y, y ^ 2 ∂Q ≤ κ + √(κ ^ 2 - κ) ∧
          ∫ y, y ^ 4 ∂Q ≤ 2 * κ * ∫ y, y ^ 2 ∂Q - κ ∧
          2 * κ * ∫ y, y ^ 2 ∂Q - κ < 4 * κ ^ 2 ∧
          Incognita.StochasticBandits.kurtosis Q ≤ κ ∧ ∫ y, y ∂Q = 0 := by
  have hκ0 : 0 < κ := by linarith
  refine ⟨normalisedKurtosisLaws_subset_kurtosisLaws hκ0, fun Q hQ ↦ ?_⟩
  have hH := normalisedKurtosisLaws_subset_kurtosisLaws hκ0 hQ
  obtain ⟨hprob, h4, h1, hφ⟩ := hQ
  rw [integral_kurtQuartic h4] at hφ
  obtain ⟨hv, hc4⟩ := variance_centralMoment_of_mean_zero h1
  have hk1 := Incognita.P007.kurtosis_ge_one h4 hH.2.2.1
  have hvpos : 0 < ∫ y, y ^ 2 ∂Q := hv ▸ hH.2.2.1
  rw [kurtosis, hc4, hv, one_le_div (pow_pos hvpos 2)] at hk1
  set v₂ := ∫ y, y ^ 2 ∂Q
  set v₄ := ∫ y, y ^ 4 ∂Q
  have hsq : |v₂ - κ| ≤ √(κ ^ 2 - κ) := Real.abs_le_sqrt (by nlinarith)
  have hr : √(κ ^ 2 - κ) < κ := (Real.sqrt_lt' hκ0).2 (by nlinarith)
  obtain ⟨hlo, hhi⟩ := abs_le.1 hsq
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, hH.2.2.2, h1⟩

/-! ### Location and scale -/

/-- `τ_{c,s}` followed by `y ↦ c + s y` is the identity on laws, `s ≠ 0`. -/
lemma map_normalise_map_affine (Q : Measure ℝ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (Q.map fun x ↦ (x - c) / s).map (fun y ↦ c + s * y) = Q := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := Q)
  funext x
  simp only [Function.comp_apply, id_eq]
  field_simp
  ring

/-- `τ_{c,s}` written as the affine map `y ↦ -c / s + s⁻¹ y` of P007. -/
lemma normalise_eq_affine (c s : ℝ) :
    (fun x : ℝ ↦ (x - c) / s) = fun x ↦ -c / s + s⁻¹ * x := by
  funext x
  ring

/-- `y ↦ c + s y` followed by `τ_{c,s}` is the identity on laws, `s ≠ 0`: P007's
`map_affine_map_affine_inv`. -/
lemma map_affine_map_normalise (Q : Measure ℝ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (Q.map fun y ↦ c + s * y).map (fun x ↦ (x - c) / s) = Q := by
  rw [normalise_eq_affine]
  exact Incognita.P007.map_affine_map_affine_inv Q c hs

/-- `τ_{c,s}` is a measurable embedding for `s ≠ 0`. -/
lemma measurableEmbedding_normalise (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding fun x : ℝ ↦ (x - c) / s := by
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (measurableEmbedding_mulRight₀ (inv_ne_zero hs)).comp (measurableEmbedding_subRight c)

/-- `KL(τ_{c,s} P, τ_{c,s} Q) = KL(P, Q)` for `s ≠ 0`: `klDiv_map_measurableEmbedding`. -/
lemma klDiv_map_normalise (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q] (c : ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    klDiv (P.map fun x ↦ (x - c) / s) (Q.map fun x ↦ (x - c) / s) = klDiv P Q :=
  klDiv_map_measurableEmbedding P Q (measurableEmbedding_normalise c hs)

/-- A law of `𝓗_κ` with mean `0` and variance `1` is in `𝒢`: its fourth moment is its kurtosis, so
`∫ φ_κ = kurt - 2 κ + κ ≤ 0`. -/
lemma mem_normalisedKurtosisLaws_of_mem {κ : ℝ} {Q : Measure ℝ} (hQ : Q ∈ kurtosisLaws κ)
    (h1 : ∫ y, y ∂Q = 0) (hv : variance id Q = 1) : Q ∈ normalisedKurtosisLaws κ := by
  obtain ⟨hprob, h4, -, hk⟩ := hQ
  refine ⟨hprob, h4, h1, ?_⟩
  obtain ⟨hv2, hc4⟩ := variance_centralMoment_of_mean_zero h1
  rw [kurtosis, hc4, hv, one_pow, div_one] at hk
  rw [integral_kurtQuartic h4, ← hv2, hv]
  linarith

/-- The second claim of `lem:G`(b): `τ_{c,σ(Q)} Q ∈ 𝒢` for `Q ∈ 𝓗_κ` of mean `c`. -/
lemma map_normalise_sigma_mem {κ : ℝ} {Q : Measure ℝ} (hQ : Q ∈ kurtosisLaws κ) {c : ℝ}
    (hc : ∫ x, id x ∂Q = c) :
    Q.map (fun x ↦ (x - c) / √(variance id Q)) ∈ normalisedKurtosisLaws κ := by
  have := hQ.1
  have hσ : 0 < √(variance id Q) := Real.sqrt_pos.2 hQ.2.2.1
  have hQi := Incognita.P007.integrable_id_of_integrable_pow_four hQ.2.1
  rw [normalise_eq_affine]
  refine mem_normalisedKurtosisLaws_of_mem
    (Incognita.P007.map_affine_mem_kurtosisLaws hQ _ (inv_ne_zero hσ.ne')) ?_ ?_
  · rw [TauCeti.Probability.integral_id_map_affine hQi]
    have hc' : ∫ x, x ∂Q = c := hc
    rw [hc']
    field_simp
    ring
  · rw [TauCeti.Probability.variance_id_map_affine, inv_pow, Real.sq_sqrt hQ.2.2.1.le,
      inv_mul_cancel₀ hQ.2.2.1.ne']

/-- [INC-P005, Lemma `lem:G`(b)] Let `κ > 1`. For every law `Q` and every `c ∈ ℝ`: `Q ∈ 𝓗_κ` and
`m(Q) = c` if and only if `τ_{c,s} Q ∈ 𝒢` for some `s > 0`; and then `s = σ(Q)` is such an `s`.
If `τ_{c,s} Q ∈ 𝒢`, then `τ_{c,s} Q ∈ 𝓗_κ` with mean `0` (`lem:G`(a)), and `Q` is its image under
`y ↦ c + s y`. The instance `IsProbabilityMeasure Q` of the frozen type is not used (it is part of
the laws of `𝓗_κ`). -/
@[nolint unusedArguments]
theorem kurtosisLaws_iff_normalised {κ : ℝ} (hκ : 1 < κ)
    (Q : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure Q] (c : ℝ) :
    (Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ ∫ x, id x ∂Q = c ↔
        ∃ s : ℝ, 0 < s ∧ Q.map (fun x ↦ (x - c) / s) ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      (Q ∈ Incognita.StochasticBandits.kurtosisLaws κ → ∫ x, id x ∂Q = c →
        Q.map (fun x ↦ (x - c) / √(ProbabilityTheory.variance id Q)) ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) := by
  refine ⟨⟨fun ⟨hQ, hc⟩ ↦ ⟨_, Real.sqrt_pos.2 hQ.2.2.1, map_normalise_sigma_mem hQ hc⟩,
    fun ⟨s, hs, hG⟩ ↦ ?_⟩, fun hQ hc ↦ map_normalise_sigma_mem hQ hc⟩
  have hH := normalisedKurtosisLaws_subset_kurtosisLaws (by linarith) hG
  have := hH.1
  have hi := Incognita.P007.integrable_id_of_integrable_pow_four hH.2.1
  have hQ := Incognita.P007.map_affine_mem_kurtosisLaws hH c hs.ne'
  rw [map_normalise_map_affine Q c hs.ne'] at hQ
  refine ⟨hQ, ?_⟩
  have h := TauCeti.Probability.integral_id_map_affine (a := c) (b := s) hi
  rw [map_normalise_map_affine Q c hs.ne', hG.2.2.1, mul_zero, add_zero] at h
  exact h

/-- [INC-P005, Lemma `lem:G`(d)] Let `κ > 1`. For every law `P`, `c ∈ ℝ`, `s > 0` and `μ ∈ ℝ`, with
`P'` the image of `P` under `x ↦ c + s x`, `𝒦(P', c + s μ) = 𝒦(P, μ)`: the third claim of P007's
`kurtosis_affine` ([INC-P007, Lemma `lem:kurt`(ii)]). -/
theorem kinf_affine {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (c s : ℝ) (hs : 0 < s)
    (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P.map fun x ↦ c + s * x) (c + s * μ) =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ :=
  (Incognita.P007.kurtosis_affine hκ c hs (P := P)).2.2 μ

/-! ### The representation of `𝒦` -/

/-- Both identities of `lem:repr` at once: for a set `C` of admissible means, the infimum of
`KL(P, Q)` over the laws `Q ∈ 𝓗_κ` with `m(Q) ∈ C` is `inf_{c ∈ C, s > 0} 𝒦_𝒢(τ_{c,s} P)`.
Lower bound: `τ_{m(Q),σ(Q)} Q ∈ 𝒢` (`lem:G`(b)) and `KL` is invariant under `τ`. Upper bound: the
image of `Q' ∈ 𝒢` under `y ↦ c + s y` is a law of `𝓗_κ` with mean `c`. -/
lemma iInf_klDiv_mean_mem_eq {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (C : Set ℝ) :
    ⨅ Q ∈ {Q | Q ∈ kurtosisLaws κ ∧ ∫ x, id x ∂Q ∈ C}, klDiv P Q =
      ⨅ c ∈ C, ⨅ s ∈ Set.Ioi (0 : ℝ), normalisedKinf κ (P.map fun x ↦ (x - c) / s) := by
  refine le_antisymm (le_iInf₂ fun c hc ↦ le_iInf₂ fun s (hs : 0 < s) ↦
    le_iInf₂ fun Q' hQ' ↦ ?_) (le_iInf₂ fun Q ⟨hQ, hc⟩ ↦ ?_)
  · have hH := normalisedKurtosisLaws_subset_kurtosisLaws (by linarith) hQ'
    have := hH.1
    have hi := Incognita.P007.integrable_id_of_integrable_pow_four hH.2.1
    refine (iInf₂_le (Q'.map fun y ↦ c + s * y)
      ⟨Incognita.P007.map_affine_mem_kurtosisLaws hH c hs.ne', ?_⟩).trans_eq ?_
    · rw [← klDiv_map_normalise P _ c hs.ne', map_affine_map_normalise Q' c hs.ne']
    · have h := TauCeti.Probability.integral_id_map_affine (a := c) (b := s) hi
      rw [hQ'.2.2.1, mul_zero, add_zero] at h
      change ∫ x, x ∂(Q'.map fun y ↦ c + s * y) ∈ C
      rwa [h]
  · have := hQ.1
    have hσ : 0 < √(variance id Q) := Real.sqrt_pos.2 hQ.2.2.1
    refine (iInf₂_le _ hc).trans ((iInf₂_le _ hσ).trans ?_)
    rw [← klDiv_map_normalise P Q _ hσ.ne']
    exact iInf₂_le _ (map_normalise_sigma_mem hQ rfl)

/-- [INC-P005, Lemma `lem:repr`] Let `κ > 1`. For every law `P` and every `μ ∈ ℝ`,
`𝒦^≥(P, μ) = inf_{c ≥ μ, s > 0} 𝒦_𝒢(τ_{c,s} P)` and `𝒦(P, μ) = inf_{c > μ, s > 0} 𝒦_𝒢(τ_{c,s} P)`:
`iInf_klDiv_mean_mem_eq` with `C = [μ, ∞)` and `C = (μ, ∞)`. -/
theorem kinf_repr {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv P Q =
        ⨅ c ∈ Set.Ici μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ c ∈ Set.Ioi μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) :=
  ⟨iInf_klDiv_mean_mem_eq hκ P (Set.Ici μ), by
    rw [LMLExplore.Bandits.dInf_def]
    exact iInf_klDiv_mean_mem_eq hκ P (Set.Ioi μ)⟩

end Incognita.P005
