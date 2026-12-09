/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import LMLExplore.Bandits.LaiRobbins
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Pareto

/-! # Semi-bounded laws

The model of [INC-P004, Definition `def:model`]: the laws on `(-∞, 1]` with a finite mean
("semi-bounded", the roadmap StochasticBandits), their moment classes, and the laws with a Pareto
lower tail of [INC-P004, Corollary `cor:pareto`].

## Main definitions

* `semiBoundedLaws`: the class `𝒮` of the probability measures `P` on `ℝ` with `P((-∞, 1]) = 1`
  and `E_P|X| < ∞`.
* `semiBoundedMomentLaws r`: the class `𝒮_r = {P ∈ 𝒮 : E_P|X|^r < ∞}`. The paper's
  `ℳ_r = 𝒮_r \ {δ_1}` is written `semiBoundedMomentLaws r \ {Measure.dirac 1}` where it is used.
* `paretoLowerLaw q ϖ`: the law `P_{q,ϖ}` of a reward equal to `1` with probability `1 - ϖ` and to
  `-V` with probability `ϖ`, where `P(V ≥ v) = v^(-q)` for `v ≥ 1`.

## Main statements (the checks of AGENTS.md §6.4)

* `dirac_mem_semiBoundedLaws` (witness: `δ_x ∈ 𝒮` for `x ≤ 1`),
  `dirac_mem_semiBoundedMomentLaws` (witness: `δ_x ∈ 𝒮_r`);
  `dirac_not_mem_semiBoundedLaws` (exclusion: `δ_x ∉ 𝒮` for `x > 1`);
  `semiBoundedMomentLaws_one` (known case: `𝒮_1 = 𝒮`);
  `semiBoundedMomentLaws_subset` (`𝒮_r ⊆ 𝒮`); `unitLaws_subset_semiBoundedLaws` (the laws on
  `[0, 1]` are semi-bounded).
* `dInf_semiBoundedLaws_dirac_zero` (known case: `𝒦_inf(δ_0, μ) = log (1/(1-μ))` over `𝒮` for
  `μ ∈ [0, 1)`, the value of [INC-P004, Lemma `lem:dualfacts`(d)]).
* `paretoLowerLaw_zero` (known case: `P_{q,0} = δ_1`); `isProbabilityMeasure_paretoLowerLaw`
  (witness: for `q > 0` and `ϖ ∈ [0, 1]`, `P_{q,ϖ}` is a probability measure).
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.StochasticBandits

/-- The **semi-bounded laws** `𝒮` [INC-P004, Definition `def:model`]: the probability measures `P`
on `ℝ` with `P((-∞, 1]) = 1` and a finite mean `E_P|X| < ∞`. The condition `P((-∞, 1]) = 1` is
written `∀ᵐ x ∂P, x ≤ 1`, and the finite mean `Integrable id P`; the mean is `P[id]`, as in
LMLExplore's `dInf`. -/
def semiBoundedLaws : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x ≤ 1) ∧ Integrable id P}

/-- The **semi-bounded laws with a finite moment of order `r`**, `𝒮_r = {P ∈ 𝒮 : E_P|X|^r < ∞}`
[INC-P004, Definition `def:model`] (the paper takes `r ≥ 1`). The moment condition is
`Integrable (fun x ↦ |x| ^ r) P`: the function is continuous, so integrability is the finiteness of
`E_P|X|^r`. -/
def semiBoundedMomentLaws (r : ℝ) : Set (Measure ℝ) :=
  {P | P ∈ semiBoundedLaws ∧ Integrable (fun x ↦ |x| ^ r) P}

/-- The law `P_{q,ϖ}` of [INC-P004, Corollary `cor:pareto`]: a reward equal to `1` with
probability `1 - ϖ` and to `-V` with probability `ϖ`, where `V` has the Pareto law
`P(V ≥ v) = v^(-q)` for `v ≥ 1`: Mathlib's `paretoMeasure 1 q`, of density `q v^(-q-1)` on
`[1, ∞)`. The weights are `ENNReal.ofReal (1 - ϖ)` and `ENNReal.ofReal ϖ` (the paper takes
`0 < ϖ < (q - 1)/(2q - 1)` and `q > 1`). -/
noncomputable def paretoLowerLaw (q ϖ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ϖ) • Measure.dirac 1 +
    ENNReal.ofReal ϖ • (ProbabilityTheory.paretoMeasure 1 q).map fun v ↦ -v

/-! ### Checks -/

/-- **Witness**: a point mass at `x ≤ 1` is a semi-bounded law. -/
lemma dirac_mem_semiBoundedLaws {x : ℝ} (hx : x ≤ 1) : Measure.dirac x ∈ semiBoundedLaws :=
  ⟨inferInstance, (ae_dirac_iff measurableSet_Iic).mpr hx, integrable_dirac (by simp)⟩

/-- **Exclusion**: a point mass at `x > 1` is not a semi-bounded law. -/
lemma dirac_not_mem_semiBoundedLaws {x : ℝ} (hx : 1 < x) :
    Measure.dirac x ∉ semiBoundedLaws := by
  rintro ⟨-, h, -⟩
  exact absurd ((ae_dirac_iff measurableSet_Iic).mp h) (not_le.mpr hx)

/-- `𝒮_r ⊆ 𝒮`. -/
lemma semiBoundedMomentLaws_subset (r : ℝ) : semiBoundedMomentLaws r ⊆ semiBoundedLaws :=
  fun _ hP ↦ hP.1

/-- **Witness**: a point mass at `x ≤ 1` has every moment. -/
lemma dirac_mem_semiBoundedMomentLaws {x : ℝ} (hx : x ≤ 1) (r : ℝ) :
    Measure.dirac x ∈ semiBoundedMomentLaws r :=
  ⟨dirac_mem_semiBoundedLaws hx, integrable_dirac (by simp)⟩

/-- **Known case**: the moment of order `1` is the mean, so `𝒮_1 = 𝒮`. -/
lemma semiBoundedMomentLaws_one : semiBoundedMomentLaws 1 = semiBoundedLaws := by
  ext P
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  simp_rw [Real.rpow_one]
  exact h.2.2.abs

/-- The laws on `[0, 1]` are semi-bounded. -/
lemma unitLaws_subset_semiBoundedLaws : BatchedBandits.unitLaws ⊆ semiBoundedLaws := fun _ hQ ↦
  have := hQ.1
  ⟨hQ.1, hQ.2.mono fun _ hx ↦ hx.2, Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hQ.2⟩

/-- **Known case** [INC-P004, Lemma `lem:dualfacts`(d)]: over the semi-bounded laws,
`𝒦_inf(δ_0, μ) = log (1/(1-μ))` for `μ ∈ [0, 1)`. Lower bound: a competitor `Q ∈ 𝒮` of mean above
`μ` has `Q({0}) ≤ 1 - Q[id] < 1 - μ` (its rewards are at most `1`), and LMLExplore's data processing
inequality for the event `{0}` gives `KL(δ_0, Q) ≥ kl(1, Q({0})) ≥ kl(1, 1 - μ)`. Upper bound: the
same value over the smaller class of the laws on `[0, 1]` (`dInf_unitLaws_le_ofReal_log`). -/
lemma dInf_semiBoundedLaws_dirac_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    LMLExplore.Bandits.dInf semiBoundedLaws (Measure.dirac 0) μ =
      ENNReal.ofReal (Real.log (1 / (1 - μ))) := by
  refine le_antisymm ?_ ?_
  · refine (BatchedBandits.dInf_anti unitLaws_subset_semiBoundedLaws _ _).trans ?_
    refine (BatchedBandits.dInf_unitLaws_le_ofReal_log
      (BatchedBandits.dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) (by simpa using hμ0)
        hμ1).trans_eq ?_
    simp
  · refine LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hmean ↦ ?_
    have := hQ.1
    have hq : Q.real {0} ≤ 1 - ∫ x, id x ∂Q := by
      have h1 : ∫ x, id x ∂Q ≤ ∫ x, ({0}ᶜ : Set ℝ).indicator 1 x ∂Q := by
        refine integral_mono_ae hQ.2.2
          ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0).compl) ?_
        filter_upwards [hQ.2.1] with x hx
        by_cases h0 : x = 0
        · simp [h0]
        · simp [Set.indicator, h0, hx]
      rw [integral_indicator_one (measurableSet_singleton 0).compl,
        measureReal_compl (measurableSet_singleton 0), probReal_univ] at h1
      linarith
    have hq0 : Q.real {0} ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hμm : 1 - μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    calc ENNReal.ofReal (Real.log (1 / (1 - μ))) = LMLExplore.klBer 1 (1 - μ) := by
          rw [LMLExplore.klBer_eq_ofReal_klBerReal hp hμm
            ((LMLExplore.klBer_ne_top_iff hp hμm).2 ⟨fun h ↦ by linarith, fun _ ↦ rfl⟩),
            InformationTheory.klBerReal_one_left, one_div, Real.log_inv]
      _ ≤ LMLExplore.klBer 1 (Q.real {0}) :=
          (LMLExplore.strictAntiOn_klBer hp).antitoneOn hq0 hμm (by linarith)
      _ = LMLExplore.klBer ((Measure.dirac (0 : ℝ)).real {0}) (Q.real {0}) := by simp
      _ ≤ InformationTheory.klDiv (Measure.dirac 0) Q :=
          LMLExplore.klBer_measureReal_le_klDiv (measurableSet_singleton 0)

/-- **Known case**: with `ϖ = 0` the law `P_{q,ϖ}` is the point mass at `1`. -/
lemma paretoLowerLaw_zero (q : ℝ) : paretoLowerLaw q 0 = Measure.dirac 1 := by
  simp [paretoLowerLaw]

/-- **Witness**: for `q > 0` and `ϖ ∈ [0, 1]`, the law `P_{q,ϖ}` is a probability measure. -/
lemma isProbabilityMeasure_paretoLowerLaw {q ϖ : ℝ} (hq : 0 < q) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    IsProbabilityMeasure (paretoLowerLaw q ϖ) := by
  have := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hq
  constructor
  rw [paretoLowerLaw, add_apply, smul_apply, smul_apply, measure_univ,
    Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hϖ0]
  simp

end Incognita.StochasticBandits
