/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Mixture
public import Incognita.P005.NormalisedClass

/-! # P005, `lem:strict` and `prop:dual`(i): strict and non-strict versions of `𝒦`

Proofs of the frozen statements of [INC-P005, Lemma `lem:strict`] and of the two statements of
[INC-P005, Proposition `prop:dual`(i)], following the paper's proof of `lem:strict`.

* `exists_kurtosis_lt` (Step 1): `Q₁ = (1 - η) Q + (η/2) (δ_{m - √κ σ} + δ_{m + √κ σ})` has the mean
  of `Q`, a kurtosis below `κ`, and `KL(P, Q₁) ≤ KL(P, Q) + ε` for `η = 1 - e^{-ε}`
  (`lem:mixkl`).
* `exists_mean_gt` (Step 3): for `Q` of kurtosis below `κ`, `Q₂ = (1 - p) Q + p δ_{m + 1}` is in
  `𝓗_κ` for `p` small (the gap `κ σ⁴ - M₄` is a polynomial in `p`, positive at `p = 0`), has a
  mean above that of `Q`, and `KL(P, Q₂) ≤ KL(P, Q) + ε`.
* `kinf_strict_class` (`lem:strict`(b)) and `kinf_eq_kinf_ge` (`lem:strict`(a)); the paper's
  limits `η, η' → 0` are written with `ENNReal.le_of_forall_pos_le_add`. Right-continuity:
  `𝒦(P, μ) = inf_{μ' > μ} 𝒦(P, μ')` and Mathlib's `Monotone.tendsto_nhdsGT`.
* `kinf_eq_normalised`, `kinf_mono_rightContinuous` (`prop:dual`(i)): from `lem:strict`(a) and
  `lem:repr`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `log (1/θ) ≤ ε` when `θ ≥ e^{-ε}`. -/
lemma log_one_div_le_of_exp_neg_le {θ ε : ℝ} (hθ : Real.exp (-ε) ≤ θ) : Real.log (1 / θ) ≤ ε := by
  rw [one_div, Real.log_inv, neg_le]
  calc -ε = Real.log (Real.exp (-ε)) := (Real.log_exp _).symm
    _ ≤ Real.log θ := Real.log_le_log (Real.exp_pos _) hθ

/-- The integral against the mixture `(1 - η) Q + η R`, `η ∈ [0, 1]`, of a function integrable for
both. -/
lemma integral_mixture {Q R : Measure ℝ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {f : ℝ → ℝ} (hQ : Integrable f Q) (hR : Integrable f R) :
    ∫ y, f y ∂(ENNReal.ofReal (1 - η) • Q + ENNReal.ofReal η • R) =
      (1 - η) * ∫ y, f y ∂Q + η * ∫ y, f y ∂R := by
  rw [integral_add_measure (hQ.smul_measure ENNReal.ofReal_ne_top)
    (hR.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hη0, smul_eq_mul, smul_eq_mul]

/-- Every function is integrable for a two-point law. -/
lemma integrable_twoPoint (q : ℝ) (y y' : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- [INC-P005, proof of Lemma `lem:strict`, Step 1] Let `κ > 1`, `Q ∈ 𝓗_κ` and `ε > 0`. Some
`Q₁ ∈ 𝓗_κ` has kurtosis below `κ`, the mean of `Q`, and `KL(P, Q₁) ≤ KL(P, Q) + ε` for every law
`P`: `Q₁ = (1 - η) Q + (η/2) (δ_{m - a} + δ_{m + a})` with `a = √κ σ` and `η = 1 - e^{-ε}` has the
variance `σ² (1 + η (κ - 1))` and the fourth central moment
`(1 - η) M₄ + η κ² σ⁴ ≤ κ σ⁴ (1 + η (κ - 1))`. -/
lemma exists_kurtosis_lt {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {Q : Measure ℝ} (hQ : Q ∈ kurtosisLaws κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₁ ∈ kurtosisLaws κ, kurtosis Q₁ < κ ∧ ∫ x, id x ∂Q₁ = ∫ x, id x ∂Q ∧
      klDiv P Q₁ ≤ klDiv P Q + ENNReal.ofReal ε := by
  obtain ⟨hprob, h4, hv, hk⟩ := hQ
  set m := ∫ x, id x ∂Q with hm
  set σ2 := variance id Q with hσ2
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - Real.exp (-ε) := ⟨_, rfl⟩
  have hexp : Real.exp (-ε) < 1 := by simpa using Real.exp_lt_exp.2 (show -ε < 0 by linarith)
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < 1 := by rw [hη]; linarith [Real.exp_pos (-ε)]
  set a := √(κ * σ2) with ha
  have ha2 : a ^ 2 = κ * σ2 := Real.sq_sqrt (by positivity)
  set R : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac (m - a) +
    ENNReal.ofReal (1 - 1 / 2) • Measure.dirac (m + a) with hR
  have hRp : IsProbabilityMeasure R := isProbabilityMeasure_twoPoint (by norm_num) (by norm_num) _ _
  have hRi : ∀ f : ℝ → ℝ, ∫ y, f y ∂R = 1 / 2 * f (m - a) + (1 - 1 / 2) * f (m + a) :=
    integral_twoPoint (by norm_num) (by norm_num) _ _
  set Q₁ := ENNReal.ofReal (1 - η) • Q + ENNReal.ofReal η • R with hQ₁
  have hQ₁p : IsProbabilityMeasure Q₁ := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (by linarith) hη0.le, sub_add_cancel, ENNReal.ofReal_one]) Q R
  have hint : ∀ k ≤ 4, ∫ y, (y - m) ^ k ∂Q₁ =
      (1 - η) * ∫ y, (y - m) ^ k ∂Q + η * (1 / 2 * (-a) ^ k + (1 - 1 / 2) * a ^ k) := by
    intro k hk
    rw [integral_mixture hη0.le hη1.le (integrable_sub_pow h4 m hk) (integrable_twoPoint _ _ _ _),
      hRi, sub_sub_cancel_left, add_sub_cancel_left]
  have hQi := Incognita.P007.integrable_id_of_integrable_pow_four h4
  have hmean : ∫ x, id x ∂Q₁ = m := by
    rw [integral_mixture hη0.le hη1.le hQi (integrable_twoPoint _ _ _ _), hRi, ← hm]
    simp only [id]
    ring
  have hvQ : σ2 = ∫ y, (y - m) ^ 2 ∂Q := variance_eq_integral measurable_id.aemeasurable
  have hc4Q : centralMoment id 4 Q = ∫ y, (y - m) ^ 4 ∂Q := rfl
  have hvar : variance id Q₁ = σ2 * (1 + η * (κ - 1)) := by
    rw [variance_eq_integral measurable_id.aemeasurable, hmean]
    change ∫ y, (y - m) ^ 2 ∂Q₁ = _
    rw [hint 2 (by norm_num), ← hvQ]
    linear_combination η * ha2
  have hc4 : centralMoment id 4 Q₁ = (1 - η) * centralMoment id 4 Q + η * (κ * σ2) ^ 2 := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
    rw [show ∫ x, x ∂Q₁ = m from hmean, hint 4 le_rfl, ← ha2]
    change _ = (1 - η) * ∫ y, (y - m) ^ 4 ∂Q + _
    ring
  have hM4 : centralMoment id 4 Q ≤ κ * σ2 ^ 2 := by
    rwa [kurtosis, div_le_iff₀ (by positivity)] at hk
  have hr : 1 < 1 + η * (κ - 1) := by nlinarith
  have hv1 : 0 < variance id Q₁ := by rw [hvar]; positivity
  have hk1 : kurtosis Q₁ < κ := by
    rw [kurtosis, hc4, hvar, div_lt_iff₀ (by positivity)]
    have h1 : (1 - η) * centralMoment id 4 Q + η * (κ * σ2) ^ 2 ≤
        κ * σ2 ^ 2 * (1 + η * (κ - 1)) := by nlinarith
    have h2 : κ * σ2 ^ 2 * (1 + η * (κ - 1)) < κ * σ2 ^ 2 * (1 + η * (κ - 1)) ^ 2 := by
      have : 0 < κ * σ2 ^ 2 * (1 + η * (κ - 1)) := by positivity
      nlinarith
    nlinarith
  have h4₁ : Integrable (fun x ↦ x ^ 4) Q₁ :=
    (h4.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_twoPoint _ _ _ _).smul_measure ENNReal.ofReal_ne_top)
  refine ⟨Q₁, ⟨hQ₁p, h4₁, hv1, hk1.le⟩, hk1, hmean, ?_⟩
  refine (klDiv_mixture_le P Q Q₁ (θ := 1 - η) ⟨by linarith, by linarith⟩
    (Measure.le_add_right le_rfl)).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  exact log_one_div_le_of_exp_neg_le (by rw [hη]; linarith)

/-- [INC-P005, proof of Lemma `lem:strict`, Step 3] Let `Q ∈ 𝓗_κ` with kurtosis below `κ`, and
`ε > 0`. Some `Q₂ ∈ 𝓗_κ` has a mean above that of `Q` and `KL(P, Q₂) ≤ KL(P, Q) + ε` for every law
`P`: `Q₂ = (1 - p) Q + p δ_{m + 1}` for `p` small. With `s = σ²(Q)` and `M_k = ∫ (y - m)^k dQ`,
`κ σ⁴(Q₂) - ∫ (y - m(Q₂))⁴ dQ₂` is a polynomial `g(p)` (`mixture_dirac_moments`) with
`g(0) = κ s² - M₄ > 0`, so it is positive near `0`; and `KL(P, Q₂) ≤ KL(P, Q) + log (1/(1 - p))`
(`lem:mixkl`), with `1 - p ≥ e^{-ε}`. -/
lemma exists_mean_gt {κ : ℝ} (P : Measure ℝ) [IsProbabilityMeasure P] {Q : Measure ℝ}
    (hQ : Q ∈ kurtosisLaws κ) (hk : kurtosis Q < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₂ ∈ kurtosisLaws κ, ∫ x, id x ∂Q < ∫ x, id x ∂Q₂ ∧
      klDiv P Q₂ ≤ klDiv P Q + ENNReal.ofReal ε := by
  obtain ⟨hprob, h4, hv, -⟩ := hQ
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, id x ∂Q := ⟨_, rfl⟩
  set s := ∫ y, (y - m) ^ 2 ∂Q with hs
  set M₃ := ∫ y, (y - m) ^ 3 ∂Q
  set M₄ := ∫ y, (y - m) ^ 4 ∂Q
  have hvs : variance id Q = s := by
    rw [variance_eq_integral measurable_id.aemeasurable, ← hm]
    rfl
  have hc4 : centralMoment id 4 Q = M₄ := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
    rw [show ∫ x, x ∂Q = m from hm.symm]
  rw [hvs] at hv
  rw [kurtosis, hc4, hvs, div_lt_iff₀ (by positivity)] at hk
  set g : ℝ → ℝ := fun p ↦ κ * ((1 - p) * s + p * (1 - p) * 1 ^ 2) ^ 2 -
    ((1 - p) * (M₄ - 4 * (p * 1) * M₃ + 6 * (p * 1) ^ 2 * s + (p * 1) ^ 4) +
      p * ((1 - p) * 1) ^ 4) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : 0 < g 0 := by simp only [hg]; nlinarith
  have hexp : Real.exp (-ε) < 1 := by simpa using Real.exp_lt_exp.2 (show -ε < 0 by linarith)
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < g p :=
    (hgc.continuousAt.eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds
  have hmin : (0 : ℝ) < min (1 / 2) (1 - Real.exp (-ε)) := lt_min (by norm_num) (by linarith)
  obtain ⟨p, hgp, hp⟩ := (hev.and (Ioo_mem_nhdsGT hmin)).exists
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 / 2 := hp.2.trans_le (min_le_left _ _)
  have hpe : p < 1 - Real.exp (-ε) := hp.2.trans_le (min_le_right _ _)
  obtain ⟨hprob₂, hint₂, hmean₂, hvar₂, hc4₂⟩ :=
    mixture_dirac_moments h4 hm hp0.le (by linarith) 1
  have hv₂ : 0 < (1 - p) * s + p * (1 - p) * 1 ^ 2 := by
    have : 0 < 1 - p := by linarith
    positivity
  refine ⟨ENNReal.ofReal (1 - p) • Q + ENNReal.ofReal p • Measure.dirac (m + 1),
    ⟨hprob₂, hint₂, hvar₂ ▸ hv₂, ?_⟩, ?_, ?_⟩
  · rw [kurtosis, hc4₂, hvar₂, div_le_iff₀ (by positivity)]
    simp only [hg] at hgp
    linarith
  · rw [hmean₂, ← hm]
    linarith
  · refine (klDiv_mixture_le P Q _ (θ := 1 - p) ⟨by linarith, by linarith⟩
      (Measure.le_add_right le_rfl)).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact log_one_div_le_of_exp_neg_le (by linarith)

/-- [INC-P005, Lemma `lem:strict`(b)] Let `κ > 1`. For every law `P` and `μ ∈ ℝ`,
`𝒦_inf(P, μ; 𝓗_κ^<) = 𝒦(P, μ)`: `𝓗_κ^< ⊆ 𝓗_κ`, and conversely every `Q ∈ 𝓗_κ` with mean above `μ`
gives `Q₁ ∈ 𝓗_κ^<` with the same mean and `KL(P, Q₁) ≤ KL(P, Q) + ε` (`exists_kurtosis_lt`). -/
theorem kinf_strict_class {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ} P μ =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  refine le_antisymm (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hQμ ↦ ?_)
    (LMLExplore.Bandits.dInf_anti fun Q hQ ↦ hQ.1)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Q₁, hQ₁, hk, hmean, hKL⟩ := exists_kurtosis_lt hκ P hQ (ε := ε) hε
  refine (LMLExplore.Bandits.dInf_le (show Q₁ ∈ {Q ∈ kurtosisLaws κ | kurtosis Q < κ} from
    ⟨hQ₁, hk⟩) ?_).trans ?_
  · change μ < ∫ x, id x ∂Q₁
    rw [hmean]
    exact hQμ
  · simpa using hKL

/-- `𝒦(P, μ) ≤ KL(P, Q) + ε` for every `Q ∈ 𝓗_κ` with `m(Q) ≥ μ` and `ε > 0`: Steps 1 and 3 of
the proof of `lem:strict`, each at the cost `ε/2`. -/
lemma dInf_le_klDiv_add {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P] {μ : ℝ}
    {Q : Measure ℝ} (hQ : Q ∈ kurtosisLaws κ) (hμ : μ ≤ ∫ x, id x ∂Q) {ε : ℝ} (hε : 0 < ε) :
    LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ ≤ klDiv P Q + ENNReal.ofReal ε := by
  obtain ⟨Q₁, hQ₁, hk, hmean, hKL₁⟩ := exists_kurtosis_lt hκ P hQ (half_pos hε)
  obtain ⟨Q₂, hQ₂, hmean₂, hKL₂⟩ := exists_mean_gt P hQ₁ hk (half_pos hε)
  refine (LMLExplore.Bandits.dInf_le hQ₂ (lt_of_le_of_lt (hmean ▸ hμ) hmean₂)).trans ?_
  calc klDiv P Q₂ ≤ klDiv P Q₁ + ENNReal.ofReal (ε / 2) := hKL₂
    _ ≤ klDiv P Q + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = klDiv P Q + ENNReal.ofReal ε := by
      rw [add_assoc, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- [INC-P005, Lemma `lem:strict`(a)] Let `κ > 1`. For every law `P` and `μ ∈ ℝ`,
`𝒦(P, μ) = 𝒦^≥(P, μ)`; hence `μ ↦ 𝒦(P, μ)` is non-decreasing and right-continuous. The
equality is `dInf_le_klDiv_add`; right-continuity: `𝒦(P, μ) = inf_{μ' > μ} 𝒦(P, μ')`, since a
competitor `Q` at the level `μ` is one at the level `m(Q) > μ` of `𝒦^≥ = 𝒦`, and the right limit of
a monotone function is this infimum (`Monotone.tendsto_nhdsGT`). -/
theorem kinf_eq_kinf_ge {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] :
    (∀ μ : ℝ, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv P Q) ∧
      Monotone (fun μ ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
      ∀ μ : ℝ, ContinuousWithinAt
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        (Set.Ici μ) μ := by
  have heq : ∀ μ : ℝ, LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ =
      ⨅ Q ∈ {Q | Q ∈ kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q}, klDiv P Q := by
    intro μ
    refine le_antisymm (le_iInf₂ fun Q ⟨hQ, hμ⟩ ↦ ?_) ?_
    · exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        simpa using dInf_le_klDiv_add hκ P hQ hμ (ε := ε) hε
    · rw [LMLExplore.Bandits.dInf_def]
      exact biInf_mono fun Q hQ ↦ ⟨hQ.1, hQ.2.le⟩
  have hmono : Monotone fun μ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ :=
    fun _ _ h ↦ BatchedBandits.dInf_mono _ P h
  refine ⟨heq, hmono, fun μ ↦ ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  convert hmono.tendsto_nhdsGT μ using 2
  refine le_antisymm (le_sInf ?_) (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hQμ ↦ ?_)
  · rintro _ ⟨μ', hμ', rfl⟩
    exact hmono (le_of_lt hμ')
  · refine sInf_le_of_le ⟨_, hQμ, rfl⟩ ?_
    change LMLExplore.Bandits.dInf (kurtosisLaws κ) P (∫ x, id x ∂Q) ≤ _
    rw [heq]
    exact iInf₂_le Q ⟨hQ, le_rfl⟩

/-- [INC-P005, Proposition `prop:dual`(i), the formulas] Let `κ > 1`. For every law `P` and
`μ ∈ ℝ`, `𝒦(P, μ) = 𝒦^≥(P, μ) = inf_{c > μ, s > 0} 𝒦_𝒢(τ_{c,s} P)
= inf_{c ≥ μ, s > 0} 𝒦_𝒢(τ_{c,s} P)`: `lem:strict`(a) and `lem:repr`. -/
theorem kinf_eq_normalised {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ μ ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv P Q ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ c ∈ Set.Ioi μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ =
        ⨅ c ∈ Set.Ici μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
          Incognita.StochasticBandits.normalisedKinf κ (P.map fun x ↦ (x - c) / s) :=
  ⟨(kinf_eq_kinf_ge hκ P).1 μ, (kinf_repr hκ P μ).2,
    ((kinf_eq_kinf_ge hκ P).1 μ).trans (kinf_repr hκ P μ).1⟩

/-- [INC-P005, Proposition `prop:dual`(i), in the level] Let `κ > 1`. For every law `P`,
`μ ↦ 𝒦(P, μ)` is non-decreasing and right-continuous: `lem:strict`(a). -/
theorem kinf_mono_rightContinuous {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] :
    Monotone (fun μ ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
      ∀ μ : ℝ, ContinuousWithinAt
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        (Set.Ici μ) μ :=
  (kinf_eq_kinf_ge hκ P).2

end Incognita.P005
