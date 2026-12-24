/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.UCB
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.LearnerClasses
public import Incognita.StochasticBandits.Models
public import Incognita.StochasticBandits.UCB
public import LMLExplore.Bandits.AsymptoticOptimality

/-! # Joint satisfiability of the hypotheses of the frozen statements of P007

For each frozen statement `Incognita.Statements.P007.<name>`, the lemma
`Incognita.P007.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. The arms are `Bool` (two arms, `K = 2`); the model is the set `unitLaws` of
laws on `[0, 1]`, contained in `𝒫_1` (`integrable_id_of_mem_unitLaws`); the instance is the
Bernoulli instance `exampleInst = (Ber(7/10), Ber(1/2))` (arm `true` is the unique optimal arm).

* `thm:main`: the unstructured class of laws on `[0, 1]` and `exampleInst`.
* `prop:gl-zero`: the class `{exampleInst, exampleSwap}` with
  `exampleSwap = (Ber(1/2), Ber(7/10))`, in which the law of the arm `true` identifies the
  instance (the example `𝓔_2` of the paper, with other means).
* `cor:lower`: KL-UCB (`LMLExplore.Bandits.klucb`), consistent on the bandits with rewards in
  `[0, 1]` (`LMLExplore.Bandits.KLUCB.isConsistent`), and `c = 0`, below the Graves–Lai constant
  since the constant is positive: the alternative `exampleAlt = (Ber(7/10), Ber(9/10))` moves the
  arm `false` only, at a finite divergence `kl(1/2, 9/10)` (`div_klDiv_le_gravesLai`).
* `lem:constant` (the values, and the exclusions of `Cons^b` and of the uniform learner): the same
  class and instance, with the suboptimal arm `false`, `T = 1` and `γ = 1 / 2`.
* `prop:ucb`: the learner `hoeffdingUCB` (`UCB` with the tie rule of LML's `argmax`,
  `isHoeffdingUCB_hoeffdingUCB`), and for the finite-time bound the instance `exampleInst`.
* Area-1 lemmas (`lem:gl-reduction`, Section 5, Appendix C): `exampleInst`, `unitLaws`,
  `semiBoundedLaws`, `δ_0`, `δ_1`, `𝒩(0, 1)`, and elementary parameter values.
* Area-2 lemmas (Section 6, Appendix D): LML's run of `hoeffdingUCB` on `exampleInst`
  (`lem:stack`); `hoeffdingUCB`, `exampleInst`, its arms `false` (suboptimal) and `true` (optimal)
  (`lem:ucb-basic`, `lem:ucb-decomp`, `lem:ucb-terms`); `hoeffdingUCB`, consistent and uniformly
  super-fast convergent on `𝒫[0, 1]^Bool` (`lem:classes`); `exampleHalf = (Ber(1/2), Ber(1/2))`
  (`lem:gms-classes`(ii)); `hoeffdingUCB` with `f(n) = (log n)²`, `C = 10`, `C̃ = 1`, whose tail
  bound is `prop:ucb-tails` (`lem:tails`(i)); `f(n) = n` and `{exampleInst}` (`lem:tails`(ii)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits LMLExplore.Bandits

open scoped ENNReal unitInterval

namespace Incognita.P007

open Incognita.StochasticBandits Incognita.BatchedBandits

@[deprecated (since := "2026-12-06")]
alias integrable_id_of_mem_unitLaws := Incognita.BatchedBandits.integrable_id_of_mem_unitLaws

/-- Every law on `[0, 1]` is a probability measure with a finite mean. -/
lemma unitLaws_subset_finiteMean :
    ∀ Q ∈ unitLaws, IsProbabilityMeasure Q ∧ Integrable id Q :=
  fun _ hQ ↦ ⟨hQ.1, Incognita.BatchedBandits.integrable_id_of_mem_unitLaws hQ⟩

/-- The parameter `7/10`. -/
noncomputable def pSeven : I := ⟨7 / 10, by norm_num, by norm_num⟩

/-- The parameter `1/2`. -/
noncomputable def pFive : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The parameter `9/10`. -/
noncomputable def pNine : I := ⟨9 / 10, by norm_num, by norm_num⟩

/-- The example instance `(Ber(7/10), Ber(1/2))` (arm `true`, arm `false`). -/
noncomputable abbrev exampleInst : Kernel Bool ℝ :=
  bernoulliBandit (fun b : Bool ↦ if b then pSeven else pFive)

/-- The swapped instance `(Ber(1/2), Ber(7/10))`. -/
noncomputable abbrev exampleSwap : Kernel Bool ℝ :=
  bernoulliBandit (fun b : Bool ↦ if b then pFive else pSeven)

/-- The alternative `(Ber(7/10), Ber(9/10))`, which moves the arm `false` of `exampleInst` only. -/
noncomputable abbrev exampleAlt : Kernel Bool ℝ :=
  bernoulliBandit (fun b : Bool ↦ if b then pSeven else pNine)

lemma gap_bernoulliBandit_bool (f : Bool → I) (a : Bool) :
    gap (bernoulliBandit f) a = max (f true : ℝ) (f false) - f a := by
  simp only [gap, integral_id_bernoulliBandit, iSup_bool_real]

lemma gap_exampleInst_false : gap exampleInst false = 1 / 5 := by
  rw [gap_bernoulliBandit_bool]; simp [pSeven, pFive]; norm_num

lemma gap_exampleAlt_true : gap exampleAlt true = 1 / 5 := by
  rw [gap_bernoulliBandit_bool]; simp [pSeven, pNine]; norm_num

/-- The arm `true` is the unique optimal arm of `exampleInst`. -/
lemma exampleInst_unique : ∀ a ≠ true, 0 < gap exampleInst a := by
  intro a ha
  cases a
  · rw [gap_exampleInst_false]; norm_num
  · exact absurd rfl ha

lemma bernoulliBandit_bool_mem (f : Bool → I) :
    ∀ a, IsProbabilityMeasure (bernoulliBandit f a) ∧ Integrable id (bernoulliBandit f a) :=
  fun a ↦ unitLaws_subset_finiteMean _ (bernoulliBandit_mem_productClass f a)

/-- `thm:main`: the unstructured class of laws on `[0, 1]` and the instance `exampleInst`. -/
lemma gravesLai_productClass_satisfiable :
    ∃ (D : Bool → Set (Measure ℝ)) (ν : Kernel Bool ℝ) (aStar : Bool),
      (∀ a, ∀ Q ∈ D a, IsProbabilityMeasure Q ∧ Integrable id Q) ∧ ν ∈ productClass D ∧
        ∀ a ≠ aStar, 0 < gap ν a :=
  ⟨fun _ ↦ unitLaws, exampleInst, true, fun _ ↦ unitLaws_subset_finiteMean,
    bernoulliBandit_mem_productClass _, exampleInst_unique⟩

lemma exampleSwap_true_ne : exampleSwap true ≠ exampleInst true := by
  intro h
  have := congrArg (fun Q : Measure ℝ ↦ ∫ x, id x ∂Q) h
  simp only [integral_id_bernoulliBandit] at this
  simp [pFive, pSeven] at this
  norm_num at this

/-- `prop:gl-zero`: the class `{exampleInst, exampleSwap}`, in which the law of the arm `true`
identifies the instance, and the instance `exampleInst`. -/
lemma gravesLai_eq_zero_of_identifies_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (aStar : Bool),
      (∀ ν' ∈ E, ∀ a, IsProbabilityMeasure (ν' a) ∧ Integrable id (ν' a)) ∧
      (∀ a, IsProbabilityMeasure (ν a) ∧ Integrable id (ν a)) ∧
      (∀ a ≠ aStar, 0 < gap ν a) ∧ (∀ ν' ∈ E, ν' aStar = ν aStar → ν' = ν) ∧
      ν ∈ E ∧ exampleSwap ∈ E ∧ exampleSwap ≠ ν := by
  refine ⟨{exampleInst, exampleSwap}, exampleInst, true, ?_, bernoulliBandit_bool_mem _,
    exampleInst_unique, ?_, by simp, by simp, fun h ↦ exampleSwap_true_ne (h ▸ rfl)⟩
  · rintro ν' (rfl | rfl)
    · exact bernoulliBandit_bool_mem _
    · exact bernoulliBandit_bool_mem _
  · rintro ν' (rfl | rfl) h
    · rfl
    · exact absurd h exampleSwap_true_ne

/-- `exampleAlt` is an alternative to `exampleInst` in the unstructured class of laws on
`[0, 1]`. -/
lemma exampleAlt_mem_alt :
    exampleAlt ∈ alt (productClass fun _ : Bool ↦ unitLaws) exampleInst := by
  refine ⟨bernoulliBandit_mem_productClass _, fun a ha ↦ ?_⟩
  cases a
  · rw [gap_exampleInst_false] at ha; norm_num at ha
  · rw [gap_exampleAlt_true]; norm_num

/-- The Graves–Lai constant of `exampleInst` in the unstructured class of laws on `[0, 1]` is
positive. -/
lemma gravesLai_unitLaws_exampleInst_pos :
    0 < gravesLai (productClass fun _ : Bool ↦ unitLaws) exampleInst := by
  have h := div_klDiv_le_gravesLai exampleAlt_mem_alt (b := false) (fun a ha ↦ by
    cases a
    · exact absurd rfl ha
    · simp [bernoulliBandit_apply])
  refine lt_of_lt_of_le ?_ h
  rw [ENNReal.div_pos_iff, gap_exampleInst_false]
  refine ⟨by norm_num, ?_⟩
  simp only [bernoulliBandit_apply, Bool.false_eq_true, ↓reduceIte,
    LMLExplore.klDiv_bernoulliMeasure one_ne_zero]
  refine (LMLExplore.klBer_ne_top_iff pFive.property pNine.property).mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [pNine] at h
  · simp [pNine] at h; norm_num at h

/-- `cor:lower`: the model `unitLaws`, KL-UCB, the instance `exampleInst` and `c = 0`. -/
lemma lower_bound_gravesLai_satisfiable :
    ∃ (D : Set (Measure ℝ)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (aStar : Bool)
      (c : ℝ), (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) ∧
      IsConsistent alg (productClass fun _ : Bool ↦ D) ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ D) ∧ (∀ a ≠ aStar, 0 < gap ν a) ∧
      ENNReal.ofReal c < gravesLai (productClass fun _ : Bool ↦ D) ν :=
  ⟨unitLaws, klucb, exampleInst, true, 0, unitLaws_subset_finiteMean,
    KLUCB.isConsistent.mono fun _ hν a ↦ (hν a).2, inferInstance,
    bernoulliBandit_mem_productClass _, exampleInst_unique,
    by simpa using gravesLai_unitLaws_exampleInst_pos⟩

/-- `lem:constant` (consistency part): the unstructured class of laws on `[0, 1]`, the instance
`exampleInst` and the arm `b = false`, suboptimal in it. -/
lemma not_isConsistent_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool), IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ 0 < gap ν b :=
  ⟨productClass fun _ : Bool ↦ unitLaws, exampleInst, false, inferInstance,
    bernoulliBandit_mem_productClass _, fun a ↦ (bernoulliBandit_bool_mem _ a).2,
    exampleInst_unique false (by decide)⟩

/-- `lem:constant` (uniform fast convergence): the same class, instance and arm as for
consistency. -/
lemma not_isUniformlyFastConvergent_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool), IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ 0 < gap ν b :=
  not_isConsistent_const_satisfiable

/-- `lem:constant` (uniform super-fast convergence): the same class, instance and arm as for
consistency. -/
lemma not_isUniformlySuperFastConvergent_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool), IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ 0 < gap ν b :=
  not_isConsistent_const_satisfiable

/-- `lem:constant`(i): the instance `exampleInst`, the arm `b = false` and `T = 1`. -/
lemma const_pullCount_regret_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (_ : Bool) (T : ℕ), IsMarkovKernel ν ∧ (∀ a, Integrable id (ν a)) ∧
      1 ≤ T :=
  ⟨exampleInst, false, 1, inferInstance, fun a ↦ (bernoulliBandit_bool_mem _ a).2, le_rfl⟩

/-- `lem:constant`(ii): the instance `exampleInst` and `T = 1`. -/
lemma uniform_pullCount_regret_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (T : ℕ), IsMarkovKernel ν ∧ (∀ a, Integrable id (ν a)) ∧ 1 ≤ T :=
  ⟨exampleInst, 1, inferInstance, fun a ↦ (bernoulliBandit_bool_mem _ a).2, le_rfl⟩

/-- `lem:constant` (`γ`-consistency of `Cons^b`): the same class, instance and arm as for
consistency, and `γ = 1 / 2`. -/
lemma not_isAlphaConsistent_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool) (γ : ℝ), IsMarkovKernel ν ∧
      ν ∈ E ∧ (∀ a, Integrable id (ν a)) ∧ 0 < gap ν b ∧ 0 ≤ γ ∧ γ < 1 := by
  obtain ⟨E, ν, b, hν, hE, h1, hb⟩ := not_isConsistent_const_satisfiable
  exact ⟨E, ν, b, 1 / 2, hν, hE, h1, hb, by norm_num, by norm_num⟩

/-- `lem:constant` (`Cons^b` is not smarter than uniform): the same class, instance and arm as for
consistency. -/
lemma not_isSmarterThanUniform_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool), IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ 0 < gap ν b :=
  not_isConsistent_const_satisfiable

/-- `lem:constant` (`γ`-consistency of the uniform learner): the same class and instance, its
suboptimal arm `false`, and `γ = 1 / 2`. -/
lemma not_isAlphaConsistent_uniform_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (a : Bool) (γ : ℝ), IsMarkovKernel ν ∧
      ν ∈ E ∧ (∀ a, Integrable id (ν a)) ∧ 0 < gap ν a ∧ 0 ≤ γ ∧ γ < 1 :=
  not_isAlphaConsistent_const_satisfiable

/-! ### `prop:ucb` -/

/-- `prop:ucb`, finite-time bound: `hoeffdingUCB`, the instance `exampleInst`, its suboptimal arm
`false` and `T = 1`. -/
lemma ucb_pullCount_le_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (a : Bool) (T : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        0 < gap ν a ∧ 1 ≤ T :=
  ⟨hoeffdingUCB, exampleInst, false, 1, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _, exampleInst_unique false (by decide), le_rfl⟩

/-- `prop:ucb-tails`: `hoeffdingUCB`, the instance `exampleInst`, its suboptimal arm `false` and
`T = 2`. -/
lemma ucb_tail_pullCount_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (a : Bool) (T : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        0 < gap ν a ∧ 2 ≤ T :=
  ⟨hoeffdingUCB, exampleInst, false, 2, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _, exampleInst_unique false (by decide), le_rfl⟩

/-- The hypothesis of the other three statements of `prop:ucb`: a `UCB` learner exists. -/
lemma exists_isHoeffdingUCB : ∃ alg : Algorithm Unit Bool ℝ, IsHoeffdingUCB alg :=
  ⟨hoeffdingUCB, isHoeffdingUCB_hoeffdingUCB⟩

/-- `prop:ucb`, super-fast convergence: `hoeffdingUCB`. -/
lemma ucb_isUniformlySuperFastConvergent_satisfiable :
    ∃ alg : Algorithm Unit Bool ℝ, IsHoeffdingUCB alg :=
  exists_isHoeffdingUCB

/-- `prop:ucb`, consistency: `hoeffdingUCB`. -/
lemma ucb_isConsistent_satisfiable : ∃ alg : Algorithm Unit Bool ℝ, IsHoeffdingUCB alg :=
  exists_isHoeffdingUCB

/-- `prop:ucb`, fast convergence: `hoeffdingUCB`. -/
lemma ucb_isUniformlyFastConvergent_satisfiable :
    ∃ alg : Algorithm Unit Bool ℝ, IsHoeffdingUCB alg :=
  exists_isHoeffdingUCB

/-! ### Area-1 lemmas (`lem:gl-reduction`, Section 5, Appendix C) -/

/-- `lem:gl-reduction`: the unstructured class of laws on `[0, 1]` and `exampleInst`. -/
lemma gravesLai_reduction_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (aStar : Bool),
      (∀ ν' ∈ E, ∀ a, IsProbabilityMeasure (ν' a) ∧ Integrable id (ν' a)) ∧
      (∀ a, IsProbabilityMeasure (ν a) ∧ Integrable id (ν a)) ∧
      (∀ a ≠ aStar, 0 < gap ν a) :=
  ⟨productClass fun _ ↦ unitLaws, exampleInst, true,
    fun _ hν' a ↦ unitLaws_subset_finiteMean _ (hν' a), bernoulliBandit_bool_mem _,
    exampleInst_unique⟩

/-- `lem:mix`: `δ_0`, `x = 1`, `η = 1 / 2`. -/
lemma mix_dirac_satisfiable :
    ∃ (P : Measure ℝ) (_ : ℝ) (η : ℝ),
      IsProbabilityMeasure P ∧ 0 ≤ η ∧ η < 1 ∧ Integrable id P :=
  ⟨Measure.dirac 0, 1, 1 / 2, inferInstance, by norm_num, by norm_num, integrable_dirac (by simp)⟩

/-- `lem:kl`: `p = 1 / 2`. -/
lemma klBer_basic_satisfiable : ∃ p : ℝ, 0 ≤ p ∧ p < 1 :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- `lem:kinf-basic`(i): `unitLaws`, `δ_0`, `0 ≤ 1`. -/
lemma kinf_mono_satisfiable :
    ∃ (D : Set (Measure ℝ)) (P : Measure ℝ) (μ μ' : ℝ),
      (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) ∧ IsProbabilityMeasure P ∧ μ ≤ μ' :=
  ⟨unitLaws, Measure.dirac 0, 0, 1, unitLaws_subset_finiteMean, inferInstance, zero_le_one⟩

/-- `lem:kinf-basic`(ii): `unitLaws ⊆ semiBoundedLaws`, `δ_0`, `μ = 1 / 2`. -/
lemma kinf_anti_satisfiable :
    ∃ (D D' : Set (Measure ℝ)) (P : Measure ℝ) (_ : ℝ),
      (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) ∧
      (∀ Q ∈ D', IsProbabilityMeasure Q ∧ Integrable id Q) ∧
      D ⊆ D' ∧ IsProbabilityMeasure P :=
  ⟨unitLaws, semiBoundedLaws, Measure.dirac 0, 1 / 2, unitLaws_subset_finiteMean,
    fun _ hQ ↦ ⟨hQ.1, hQ.2.2⟩, unitLaws_subset_semiBoundedLaws, inferInstance⟩

/-- `lem:kinf-basic`(iii): `unitLaws`, `δ_0`, `μ = 1`. -/
lemma kinf_eq_top_satisfiable :
    ∃ (D : Set (Measure ℝ)) (P : Measure ℝ) (μ : ℝ),
      (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) ∧ IsProbabilityMeasure P ∧
      ∀ Q ∈ D, ∫ x, id x ∂Q ≤ μ :=
  ⟨unitLaws, Measure.dirac 0, 1, unitLaws_subset_finiteMean, inferInstance,
    fun _ hQ ↦ (integral_id_mem_Icc_of_mem_unitLaws hQ).2⟩

/-- `lem:kinf-basic`(iv): `unitLaws`, `δ_1`, `μ = 0`. -/
lemma kinf_eq_zero_satisfiable :
    ∃ (D : Set (Measure ℝ)) (P : Measure ℝ) (μ : ℝ),
      (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) ∧ IsProbabilityMeasure P ∧
      P ∈ D ∧ μ < ∫ x, id x ∂P :=
  ⟨unitLaws, Measure.dirac 1, 0, unitLaws_subset_finiteMean, inferInstance,
    dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- `lem:kinf-unit`(i), first claim: `δ_0 ∈ unitLaws`, `0 < 1 / 2 < 1`. -/
lemma kinf_unit_pos_lt_top_satisfiable :
    ∃ (P : Measure ℝ) (μ : ℝ), P ∈ unitLaws ∧ ∫ x, id x ∂P < μ ∧ μ < 1 :=
  ⟨Measure.dirac 0, 1 / 2, dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩, by simp, by norm_num⟩

/-- `lem:kinf-unit`(i), second claim: `δ_0 ∈ unitLaws`, `m(δ_0) < 1`. -/
lemma kinf_unit_mean_satisfiable : ∃ P : Measure ℝ, P ∈ unitLaws ∧ ∫ x, id x ∂P < 1 :=
  ⟨Measure.dirac 0, dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- `lem:kinf-unit`(ii): `p = 1 / 2`, `μ = 7 / 10`. -/
lemma kinf_bernoulli_satisfiable : ∃ (p : I) (μ : ℝ), (p : ℝ) ≤ μ ∧ μ < 1 :=
  ⟨pFive, 7 / 10, by simp [pFive]; norm_num, by norm_num⟩

/-- `lem:kinf-p1`: `δ_0 ∈ 𝒫_1`, `μ = 1`. -/
lemma kinf_finiteMean_satisfiable :
    ∃ (P : Measure ℝ) (_ : ℝ), IsProbabilityMeasure P ∧ Integrable id P :=
  ⟨Measure.dirac 0, 1, inferInstance, integrable_dirac (by simp)⟩

/-- `lem:kinf-gauss`: `μ₀ = 0`, `v = 1`, `μ = 1`. -/
lemma kinf_gaussian_satisfiable : ∃ (μ₀ : ℝ) (v : NNReal) (μ : ℝ), 0 < v ∧ μ₀ ≤ μ :=
  ⟨0, 1, 1, one_pos, zero_le_one⟩

/-- `lem:semi`(i): `δ_0 ∈ 𝒮`, `μ = 1 / 2` (satisfies `m(P) ≤ μ < 1` as well). -/
lemma kinf_semiBounded_satisfiable :
    ∃ (P : Measure ℝ) (μ : ℝ), P ∈ semiBoundedLaws ∧ ∫ x, id x ∂P ≤ μ ∧ μ < 1 :=
  ⟨Measure.dirac 0, 1 / 2, dirac_mem_semiBoundedLaws zero_le_one, by simp, by norm_num⟩

/-- `lem:semi`(ii): `exampleInst ∈ 𝒮^Bool`. -/
lemma semiBounded_bestMean_lt_one_iff_satisfiable :
    ∃ ν : Kernel Bool ℝ, ν ∈ productClass fun _ : Bool ↦ semiBoundedLaws :=
  ⟨exampleInst, fun a ↦ unitLaws_subset_semiBoundedLaws (bernoulliBandit_mem_productClass _ a)⟩

/-- `lem:semi`(iii): `δ_0 ∈ unitLaws`, `μ = 1 / 2`. -/
lemma kinf_semiBounded_le_unit_satisfiable : ∃ (P : Measure ℝ) (_ : ℝ), P ∈ unitLaws :=
  ⟨Measure.dirac 0, 1 / 2, dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩⟩

/-- `lem:semi`(iv): `ε = 1`, `B = 1`. -/
lemma momentLaws_basic_satisfiable : ∃ ε B : ℝ, 0 < ε ∧ 0 < B :=
  ⟨1, 1, one_pos, one_pos⟩

/-- `lem:kurt`(i): `𝒩(0, 1)` has a finite fourth moment and positive variance. -/
lemma kurtosis_ge_one_satisfiable :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable (fun x ↦ x ^ 4) P ∧
      0 < variance id P := by
  refine ⟨gaussianReal 0 1, inferInstance, ?_, ?_⟩
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using Even.pow_abs (by decide : Even 4) x
  · rw [variance_id_gaussianReal]
    norm_num

/-- `lem:kurt`(ii): `κ = 3`, `c = 1`, `b = 2`, `P = 𝒩(0, 1)`. -/
lemma kurtosis_affine_satisfiable :
    ∃ (κ _ b : ℝ) (P : Measure ℝ), 1 < κ ∧ 0 < b ∧ IsProbabilityMeasure P ∧
      Integrable (fun x ↦ x ^ 4) P ∧ 0 < variance id P := by
  obtain ⟨P, hP, h4, hv⟩ := kurtosis_ge_one_satisfiable
  exact ⟨3, 1, 2, P, by norm_num, by norm_num, hP, h4, hv⟩

/-- `lem:kurt`(iii): `κ = 3`. -/
lemma kurtosisLaws_witnesses_satisfiable : ∃ κ : ℝ, 1 < κ :=
  ⟨3, by norm_num⟩

/-- `lem:kurt`(iv): `κ = 3`. -/
lemma kurtosisLaws_exclusions_satisfiable : ∃ κ : ℝ, 1 < κ :=
  ⟨3, by norm_num⟩

/-! ### Area-2 lemmas (Section 6 and Appendix D) -/

lemma gap_exampleInst_true : gap exampleInst true = 0 := by
  rw [gap_bernoulliBandit_bool]; simp [pSeven, pFive]; norm_num

/-- `lem:stack`: LML's run `trajMeasure` of `hoeffdingUCB` on `exampleInst`. -/
lemma rewardByCount_stack_satisfiable :
    ∃ π : Algorithm Unit Bool ℝ,
      IsAlgEnvSeq IT.obs IT.action IT.feedback π (Environment.bandit exampleInst)
        (trajMeasure π (Environment.bandit exampleInst)) :=
  ⟨hoeffdingUCB, IT.isAlgEnvSeq_trajMeasure _ _⟩

/-- `lem:ucb-basic`(a): `hoeffdingUCB` and `exampleInst`. -/
lemma ucb_ae_action_mem_argmax_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ), IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ unitLaws) :=
  ⟨hoeffdingUCB, exampleInst, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _⟩

/-- `lem:ucb-basic`(b): `hoeffdingUCB`, `exampleInst`, its optimal arm `true` and `t = 1`. -/
lemma ucb_prob_underestimate_le_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (aStar : Bool) (t : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        gap ν aStar = 0 ∧ 1 ≤ t :=
  ⟨hoeffdingUCB, exampleInst, true, 1, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _, gap_exampleInst_true, le_rfl⟩

/-- `lem:ucb-decomp`: `hoeffdingUCB`, `exampleInst`, the suboptimal arm `false`, the optimal arm
`true`, `T = 1` and its `u`. -/
lemma ucb_pullCount_decomp_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (a aStar : Bool) (T u : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        0 < gap ν a ∧ gap ν aStar = 0 ∧ 1 ≤ T ∧
        u = max 1 ⌈8 * Real.log T / gap ν a ^ 2⌉₊ :=
  ⟨hoeffdingUCB, exampleInst, false, true, 1, _, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _, exampleInst_unique false (by decide), gap_exampleInst_true,
    le_rfl, rfl⟩

/-- `lem:ucb-terms`: the same data as for `lem:ucb-decomp`. -/
lemma ucb_terms_le_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (a aStar : Bool) (T u : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        0 < gap ν a ∧ gap ν aStar = 0 ∧ 1 ≤ T ∧
        u = max 1 ⌈8 * Real.log T / gap ν a ^ 2⌉₊ :=
  ucb_pullCount_decomp_satisfiable

/-- `UCB` is consistent on `𝒫[0, 1]^Bool` (`prop:ucb`). -/
lemma isConsistent_hoeffdingUCB :
    IsConsistent (hoeffdingUCB : Algorithm Unit Bool ℝ) (productClass fun _ : Bool ↦ unitLaws) :=
  (ucb_isConsistent isHoeffdingUCB_hoeffdingUCB).1

/-- `lem:classes`(i): `𝒫[0, 1]^Bool ⊆ 𝒫[0, 1]^Bool`, `hoeffdingUCB`, `C = 13`, `γ = 0`. -/
lemma classes_mono_satisfiable :
    ∃ (E E' : Set (Kernel Bool ℝ)) (_ : Algorithm Unit Bool ℝ) (C γ : ℝ),
      E ⊆ E' ∧ 0 < C ∧ 0 ≤ γ ∧ γ < 1 :=
  ⟨productClass fun _ ↦ unitLaws, productClass fun _ ↦ unitLaws, hoeffdingUCB, 13, 0,
    subset_rfl, by norm_num, le_rfl, one_pos⟩

/-- `lem:classes`(ii): `hoeffdingUCB` is `0`-consistent on `𝒫[0, 1]^Bool`; `γ = 0`,
`γ' = 1 / 2`. -/
lemma isAlphaConsistent_mono_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (π : Algorithm Unit Bool ℝ) (γ γ' : ℝ),
      0 ≤ γ ∧ γ ≤ γ' ∧ γ' < 1 ∧ IsAlphaConsistent γ π E :=
  ⟨productClass fun _ ↦ unitLaws, hoeffdingUCB, 0, 1 / 2, le_rfl, by norm_num, by norm_num,
    isAlphaConsistent_zero_iff.mpr isConsistent_hoeffdingUCB⟩

/-- `lem:classes`(iii): `hoeffdingUCB` is consistent on `𝒫[0, 1]^Bool`. -/
lemma isConsistent_isUniformlyFastConvergent_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (π : Algorithm Unit Bool ℝ), IsConsistent π E :=
  ⟨_, _, isConsistent_hoeffdingUCB⟩

/-- `lem:classes`(iv): `hoeffdingUCB` is uniformly super-fast convergent on `𝒫[0, 1]^Bool` with
the constant `13`. -/
lemma isUniformlySuperFastConvergent_isConsistent_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (π : Algorithm Unit Bool ℝ) (C : ℝ),
      0 < C ∧ IsUniformlySuperFastConvergent π E C :=
  ⟨_, _, 13, by norm_num, ucb_isUniformlySuperFastConvergent isHoeffdingUCB_hoeffdingUCB⟩

/-- `lem:classes`(v): `hoeffdingUCB` is consistent on `𝒫[0, 1]^Bool`. -/
lemma isConsistentFamily_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (π : Algorithm Unit Bool ℝ), IsConsistent π E :=
  isConsistent_isUniformlyFastConvergent_satisfiable

/-- `lem:gms-classes`(i), `lem:gms-classes`(ii) (the example on `ℬ^α`), `lem:family` and two parts
of `lem:constant` (the example on `ℬ^α`, the uniform learner smarter than uniform) have no
hypothesis besides the instances on the arms, which `Bool` satisfies; their witnesses below are
this lemma. -/
lemma bool_arms_satisfiable :
    Nontrivial Bool ∧ MeasurableSingletonClass Bool :=
  ⟨inferInstance, inferInstance⟩

/-- `lem:constant`, the example on `ℬ^α`: the arms `Bool`. -/
lemma bernoulli_exists_suboptimal_satisfiable :
    Nontrivial Bool ∧ MeasurableSingletonClass Bool :=
  bool_arms_satisfiable

/-- `lem:constant` (the uniform learner is smarter than uniform): the arms `Bool`. -/
lemma isSmarterThanUniform_uniform_satisfiable :
    Nontrivial Bool ∧ MeasurableSingletonClass Bool :=
  bool_arms_satisfiable

/-- `lem:gms-classes`(i): the arms `Bool`. -/
lemma uniform_isPairwiseSymmetricOptimal_isMonotonic_satisfiable :
    Nontrivial Bool ∧ MeasurableSingletonClass Bool :=
  bool_arms_satisfiable

/-- `lem:gms-classes`(ii), the example on `ℬ^α`: the arms `Bool`. -/
lemma not_isPairwiseSymmetricOptimal_const_bernoulli_satisfiable :
    Nontrivial Bool ∧ MeasurableSingletonClass Bool :=
  bool_arms_satisfiable

/-- `lem:family`: the arms `Bool`, and parameters in the paper's ranges: `γ = 0`, `C = 13`,
`f(n) = (log n)²` (positive on `n ≥ 2`). -/
lemma family_const_iff_satisfiable :
    (Nontrivial Bool ∧ MeasurableSingletonClass Bool) ∧
      ∃ (γ C : ℝ) (f : ℕ → ℝ), 0 ≤ γ ∧ γ < 1 ∧ 0 < C ∧ ∀ n, 2 ≤ n → 0 < f n := by
  refine ⟨bool_arms_satisfiable, 0, 13, fun n ↦ Real.log n ^ 2, le_rfl, one_pos, by norm_num,
    fun n hn ↦ ?_⟩
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  positivity

/-- The instance `(Ber(1/2), Ber(1/2))`. -/
noncomputable abbrev exampleHalf : Kernel Bool ℝ :=
  bernoulliBandit (fun _ : Bool ↦ pFive)

lemma gap_exampleHalf (a : Bool) : gap exampleHalf a = 0 := by
  rw [gap_bernoulliBandit_bool]; simp

/-- `lem:gms-classes`(ii): the class `{(Ber(1/2), Ber(1/2))}`, in which both arms are optimal
with the same law, and `a = true`, `b = false`. -/
lemma not_isPairwiseSymmetricOptimal_const_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (a b : Bool), IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ a ≠ b ∧ gap ν a = 0 ∧ gap ν b = 0 ∧ ν a = ν b :=
  ⟨{exampleHalf}, exampleHalf, true, false, inferInstance, rfl,
    fun a ↦ (bernoulliBandit_bool_mem _ a).2, by decide, gap_exampleHalf _, gap_exampleHalf _,
    by simp [bernoulliBandit_apply]⟩

/-- `lem:gms-classes`(iii): the arms `b = true ≠ c = false`. -/
lemma not_isMonotonic_switch_satisfiable : ∃ b c : Bool, b ≠ c :=
  ⟨true, false, by decide⟩

/-- `lem:tails`(i): `hoeffdingUCB` on `𝒫[0, 1]^Bool`, with `f(n) = (log n)²` and the constants
`C = 10`, `C̃ = 1` of `prop:ucb-tails`. -/
lemma upperTailedRegret_of_pullCount_satisfiable :
    ∃ (E : Set (Kernel Bool ℝ)) (f : ℕ → ℝ) (π : Algorithm Unit Bool ℝ) (C C' : ℝ),
      (∀ n, 2 ≤ n → 0 < f n) ∧ 0 < C ∧ 0 < C' ∧
      ∀ ν ∈ E, ∀ [IsMarkovKernel ν], (∃! a, gap ν a = 0) → ∀ a, 0 < gap ν a → ∀ n : ℕ, 2 ≤ n →
        trajMeasure π (Environment.bandit ν)
            {ω | C * Real.log n / gap ν a ^ 2 ≤ (pullCount IT.action a n ω : ℝ)} ≤
          ENNReal.ofReal (C' / f n) := by
  refine ⟨productClass fun _ ↦ unitLaws, fun n ↦ Real.log n ^ 2, hoeffdingUCB, 10, 1,
    fun n hn ↦ ?_, by norm_num, one_pos, fun ν hν _ _ a ha n hn ↦
      ucb_tail_pullCount isHoeffdingUCB_hoeffdingUCB hν ha hn⟩
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  positivity

/-- The function `f(n) = n` is positive on `n ≥ 2` and unbounded. -/
lemma natCast_pos_unbounded :
    (∀ n : ℕ, 2 ≤ n → (0 : ℝ) < (n : ℝ)) ∧ ¬ BddAbove ((fun n : ℕ ↦ (n : ℝ)) '' Set.Ici 2) := by
  refine ⟨fun n hn ↦ by exact_mod_cast (by omega : 0 < n), fun ⟨M, hM⟩ ↦ ?_⟩
  have h := hM ⟨⌈M⌉₊ + 2, Set.mem_Ici.mpr (by omega), rfl⟩
  push_cast at h
  linarith [Nat.le_ceil M]

/-- `exampleInst` has a unique optimal arm, `true`. -/
lemma existsUnique_gap_exampleInst_eq_zero : ∃! a, gap exampleInst a = 0 :=
  ⟨true, gap_exampleInst_true, fun a ha ↦ by
    by_contra h
    exact (exampleInst_unique a h).ne' ha⟩

/-- `prop:ucb-tails`, the pseudo-regret: `hoeffdingUCB`, the instance `exampleInst`, whose unique
optimal arm is `true`, and `n = 2`. -/
lemma ucb_tail_regret_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (n : ℕ),
      IsHoeffdingUCB alg ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ unitLaws) ∧
        (∃! a, gap ν a = 0) ∧ 2 ≤ n :=
  ⟨hoeffdingUCB, exampleInst, 2, isHoeffdingUCB_hoeffdingUCB, inferInstance,
    bernoulliBandit_mem_productClass _, existsUnique_gap_exampleInst_eq_zero, le_rfl⟩

/-- `lem:tails`(ii): `f(n) = n`, the class `{exampleInst}`, whose unique optimal arm is `true`,
and `b = false`. -/
lemma not_hasUpperTailed_const_satisfiable :
    ∃ (f : ℕ → ℝ) (E : Set (Kernel Bool ℝ)) (ν : Kernel Bool ℝ) (b : Bool),
      (∀ n, 2 ≤ n → 0 < f n) ∧ ¬ BddAbove (f '' Set.Ici 2) ∧ IsMarkovKernel ν ∧ ν ∈ E ∧
      (∀ a, Integrable id (ν a)) ∧ (∃! a, gap ν a = 0) ∧ 0 < gap ν b :=
  ⟨fun n ↦ n, {exampleInst}, exampleInst, false, natCast_pos_unbounded.1,
    natCast_pos_unbounded.2, inferInstance, rfl, fun a ↦ (bernoulliBandit_bool_mem _ a).2,
    existsUnique_gap_exampleInst_eq_zero, exampleInst_unique false (by decide)⟩

/-- `lem:tails`(ii), the example on `ℬ^α`: `f(n) = n`. -/
lemma not_hasUpperTailed_const_bernoulli_satisfiable :
    ∃ f : ℕ → ℝ, (∀ n, 2 ≤ n → 0 < f n) ∧ ¬ BddAbove (f '' Set.Ici 2) :=
  ⟨fun n ↦ n, natCast_pos_unbounded⟩

end Incognita.P007
