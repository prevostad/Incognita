/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.SemiBounded
public import LMLExplore.Bandits.Instances
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-! # Models of reward laws: moments, kurtosis, Gaussian laws

The models of [INC-P007, Definition `def:models`] that the library did not have yet, with the
conventions of the roadmap StochasticBandits: a law is a measure on `ℝ` (a probability measure in
every model), its mean is the Bochner integral `P[id]`, and `𝒦_inf` over a model `D` is
LMLExplore's `dInf D`. The other models of `def:models` are reused: `𝒫[0, 1]` is
`Incognita.BatchedBandits.unitLaws`, `𝒮` is `semiBoundedLaws` (`SemiBounded.lean`), and `ℬ` is
written `Set.range fun p : unitInterval ↦ bernoulliMeasure (1 : ℝ) 0 p` where it is used.

## Main definitions

* `momentLaws ε B`: `𝓛_{ε,B}`, the laws with `∫ |x|^(1+ε) dP ≤ B` (the integral in `[0, ∞]`).
* `kurtosis P`: `kurt(P) = ∫ (x - m(P))⁴ dP / σ²(P)²`, with Mathlib's `centralMoment` and
  `variance`.
* `kurtosisLaws κ`: `𝓗_κ`, the laws with `∫ x⁴ dP < ∞`, `σ²(P) > 0` and `kurt(P) ≤ κ`.
* `gaussianLaws`: `𝓖`, the Gaussian laws `𝒩(μ, v)` with `μ ∈ ℝ` and `v > 0`.

## Main statements (the checks of AGENTS.md §6.4)

* `dirac_zero_mem_momentLaws` (witness), `dirac_not_mem_momentLaws` (exclusion),
  `unitLaws_subset_momentLaws` (known case: `𝒫[0, 1] ⊆ 𝓛_{ε,B}` for `B ≥ 1`),
  `semiBoundedLaws_inter_momentLaws_subset` (known case: `𝒮 ∩ 𝓛_{ε,B} ⊆ 𝒮_{1+ε}`).
* `dirac_not_mem_kurtosisLaws` (exclusion: a point mass has variance `0`).
* `gaussianReal_mem_gaussianLaws` (witness), `dirac_not_mem_gaussianLaws` (exclusion),
  `integrable_id_of_mem_gaussianLaws` (known case: the laws of `𝓖` have a finite mean; the mean of
  `𝒩(μ, v)` is `μ` by Mathlib's `integral_id_gaussianReal`),
  `gaussianMeanVarBandit_mem_productClass_gaussianLaws_iff` and `mem_productClass_gaussianLaws_iff`
  (known cases: `𝓖^α` consists precisely of LMLExplore's `gaussianMeanVarBandit θ` with positive
  variances).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Incognita.StochasticBandits

/-! ### Laws with a bounded moment of order `1 + ε` -/

/-- The **laws with a bounded moment of order `1 + ε`** [INC-P007, Definition `def:models`; AJK21,
Section 2]: `𝓛_{ε,B} = {P : ∫ |x|^(1+ε) dP(x) ≤ B}`, the probability measures `P` on `ℝ` with
`∫⁻ x, ofReal (|x| ^ (1 + ε)) ∂P ≤ ofReal B`. The integral is the lower Lebesgue integral, in
`[0, ∞]`, as in the paper (an infinite moment is excluded, never replaced by a junk value). The
paper takes `ε > 0` and `B > 0`; the definition is stated for all reals. -/
def momentLaws (ε B : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ ∫⁻ x, ENNReal.ofReal (|x| ^ (1 + ε)) ∂P ≤ ENNReal.ofReal B}

/-- **Witness**: for `ε > 0` and `B ≥ 0`, the point mass at `0` lies in `𝓛_{ε,B}`. -/
lemma dirac_zero_mem_momentLaws {ε B : ℝ} (hε : 0 < ε) :
    Measure.dirac 0 ∈ momentLaws ε B := by
  refine ⟨inferInstance, ?_⟩
  rw [lintegral_dirac, abs_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
  exact bot_le

/-- **Exclusion**: for `B ≥ 0`, a point mass at `x` with `|x|^(1+ε) > B` is not in `𝓛_{ε,B}`. -/
lemma dirac_not_mem_momentLaws {ε B x : ℝ} (hB : 0 ≤ B) (hx : B < |x| ^ (1 + ε)) :
    Measure.dirac x ∉ momentLaws ε B := by
  rintro ⟨-, h⟩
  rw [lintegral_dirac] at h
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hB).mp h) (not_le.mpr hx)

/-- **Known case** [INC-P007, after Definition `def:models`]: for `ε ≥ 0` and `B ≥ 1`, the laws on
`[0, 1]` lie in `𝓛_{ε,B}`. -/
lemma unitLaws_subset_momentLaws {ε B : ℝ} (hε : 0 ≤ ε) (hB : 1 ≤ B) :
    BatchedBandits.unitLaws ⊆ momentLaws ε B := by
  intro P hP
  have := hP.1
  refine ⟨hP.1, ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (|x| ^ (1 + ε)) ∂P ≤ ∫⁻ _, 1 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hP.2] with x hx
        rw [ENNReal.ofReal_le_one, abs_of_nonneg hx.1]
        exact Real.rpow_le_one hx.1 hx.2 (by linarith)
    _ = 1 := by simp
    _ ≤ ENNReal.ofReal B := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]

/-- **Known case** (relation to P004's `semiBoundedMomentLaws`): every semi-bounded law in
`𝓛_{ε,B}` has a finite moment of order `1 + ε`, so `𝒮 ∩ 𝓛_{ε,B} ⊆ 𝒮_{1+ε}`. The inclusion is
strict in general (`𝒮_{1+ε}` does not bound the moment uniformly by `B`, and `𝓛_{ε,B}` does not
restrict the support to `(-∞, 1]`). -/
lemma semiBoundedLaws_inter_momentLaws_subset (ε B : ℝ) :
    semiBoundedLaws ∩ momentLaws ε B ⊆ semiBoundedMomentLaws (1 + ε) := by
  rintro P ⟨hS, -, hM⟩
  refine ⟨hS, (continuous_abs.measurable.pow_const (1 + ε)).aestronglyMeasurable, ?_⟩
  have heq : (fun x : ℝ ↦ ‖|x| ^ (1 + ε)‖ₑ) = fun x ↦ ENNReal.ofReal (|x| ^ (1 + ε)) := by
    ext x
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) _)
  rw [HasFiniteIntegral, heq]
  exact hM.trans_lt ENNReal.ofReal_lt_top

/-! ### Kurtosis -/

/-- The **kurtosis** of a law `P` on `ℝ` [INC-P007, Definition `def:models`]:
`kurt(P) = ∫ (x - m(P))⁴ dP(x) / σ²(P)²`, the fourth central moment (Mathlib's
`centralMoment id 4 P`) over the square of the variance (Mathlib's `variance id P`). The paper
defines it when `∫ x⁴ dP < ∞` and `σ²(P) > 0`; elsewhere the value is a junk value, and every use
assumes these two conditions (as `kurtosisLaws` does). -/
noncomputable def kurtosis (P : Measure ℝ) : ℝ :=
  centralMoment id 4 P / variance id P ^ 2

/-- The **laws with kurtosis at most `κ`** [INC-P007, Definition `def:models`; L17,
Assumption 1]: `𝓗_κ = {P : ∫ x⁴ dP < ∞, σ²(P) > 0, kurt(P) ≤ κ}`, for probability measures `P`
on `ℝ`. The finite fourth moment is `Integrable (fun x ↦ x ^ 4) P` (the function is measurable and
nonnegative). The paper takes `κ > 1`; the definition is stated for every real `κ`. -/
def kurtosisLaws (κ : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable (fun x ↦ x ^ 4) P ∧ 0 < variance id P ∧
    kurtosis P ≤ κ}

/-- **Exclusion**: a point mass has variance `0`, so it is in no `𝓗_κ`. -/
lemma dirac_not_mem_kurtosisLaws (κ x : ℝ) : Measure.dirac x ∉ kurtosisLaws κ := by
  rintro ⟨-, -, h, -⟩
  rw [variance_dirac] at h
  exact lt_irrefl 0 h

/-! ### Gaussian laws with unknown mean and variance -/

/-- The **Gaussian laws with unknown mean and variance** [INC-P007, Definition `def:models`]:
`𝓖 = {𝒩(μ, v) : μ ∈ ℝ, v > 0}`, with Mathlib's `gaussianReal μ v` (variance `v : ℝ≥0`). The
degenerate variance `v = 0` (for which `gaussianReal μ 0` is the point mass at `μ`) is excluded, as
in the paper. -/
def gaussianLaws : Set (Measure ℝ) :=
  {P | ∃ (μ : ℝ) (v : ℝ≥0), 0 < v ∧ P = gaussianReal μ v}

/-- **Witness**: `𝒩(μ, v) ∈ 𝓖` for `v > 0`. -/
lemma gaussianReal_mem_gaussianLaws (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal μ v ∈ gaussianLaws :=
  ⟨μ, v, hv, rfl⟩

/-- **Exclusion**: a point mass is not in `𝓖` (its variance is `0`). -/
lemma dirac_not_mem_gaussianLaws (x : ℝ) : Measure.dirac x ∉ gaussianLaws := by
  rintro ⟨μ, v, hv, h⟩
  have h1 : Var[id; Measure.dirac x] = Var[id; gaussianReal μ v] := by rw [h]
  rw [variance_dirac, variance_id_gaussianReal] at h1
  exact hv.ne' (by exact_mod_cast h1.symm)

/-- **Known case**: the laws of `𝓖` have a finite mean (`𝓖` is a model, a subset of `𝒫_1`). -/
lemma integrable_id_of_mem_gaussianLaws {P : Measure ℝ} (hP : P ∈ gaussianLaws) :
    Integrable id P := by
  obtain ⟨μ, v, -, rfl⟩ := hP
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

/-- **Known case** (relation to LMLExplore's `gaussianMeanVarBandit`): a Gaussian bandit with
means and variances `θ` lies in the unstructured class `𝓖^α` if and only if every arm has a
positive variance. -/
lemma gaussianMeanVarBandit_mem_productClass_gaussianLaws_iff
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (θ : α → ℝ × ℝ≥0) :
    LMLExplore.Bandits.gaussianMeanVarBandit θ ∈ productClass (fun _ ↦ gaussianLaws) ↔
      ∀ a, 0 < (θ a).2 := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨μ, v, hv, heq⟩ := h a
    have hvar : Var[id; LMLExplore.Bandits.gaussianMeanVarBandit θ a] =
        Var[id; gaussianReal μ v] := by rw [heq]
    rw [LMLExplore.Bandits.variance_id_gaussianMeanVarBandit, variance_id_gaussianReal] at hvar
    exact_mod_cast (show (0 : ℝ) < v from hv).trans_eq hvar.symm
  · rw [LMLExplore.Bandits.gaussianMeanVarBandit_apply]
    exact gaussianReal_mem_gaussianLaws _ (h a)

/-- **Known case** (relation to LMLExplore's `gaussianMeanVarBandit`): the unstructured class `𝓖^α`
consists precisely of the instances `gaussianMeanVarBandit θ` with positive variances at every
arm. -/
lemma mem_productClass_gaussianLaws_iff
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {ν : Kernel α ℝ} :
    ν ∈ productClass (fun _ ↦ gaussianLaws) ↔
      ∃ θ : α → ℝ × ℝ≥0, (∀ a, 0 < (θ a).2) ∧
        ν = LMLExplore.Bandits.gaussianMeanVarBandit θ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose μ v hv hν using h
    refine ⟨fun a ↦ (μ a, v a), hv, Kernel.ext fun a ↦ ?_⟩
    rw [LMLExplore.Bandits.gaussianMeanVarBandit_apply, hν a]
  · rintro ⟨θ, hθ, rfl⟩
    exact (gaussianMeanVarBandit_mem_productClass_gaussianLaws_iff θ).mpr hθ

end Incognita.StochasticBandits
