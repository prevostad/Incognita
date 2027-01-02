/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.Witnesses
public import Incognita.P018.SlowSchedule
public import Incognita.P018.ValueContinuity
public import Incognita.TransferBandits.AnytimePlanTestCommitMeasurable
public import Incognita.TransferBandits.PurchasePrice
public import Incognita.TransferBandits.StructuredExamples
public import Incognita.TransferBandits.StructuredGame

/-! # Joint satisfiability of the hypotheses of the frozen statements of P018

For each frozen statement `Incognita.Statements.P018.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4).

The instance is `pairModel`: two arms (`Bool`), one source per arm, and the parameters
`θ : Bool → {0, 1}`. The arm `false` and its source have the law `Ber(1/4 + θ_false / 2)`, the arm
`true` and its source `Ber(1/2)`. Under `pairZero = (0, 0)` the arm `true` is the only optimal arm,
and `pairOne = (1, 1)` is an alternative: the arm `true` keeps its law and is not optimal. The space
of the parameters is finite, and it is a product as in Corollary `cor:product`. The learner is the
KL-UCB that ignores its prior data, of `Incognita.P016.Witnesses`, and the sizes are `0`. For the
common shift, `shiftParam` has the means `1/4` and `1/2` and the shift `0`.

The statements on a slow schedule use models with one parameter, for which
`exists_isSlowSchedule_unit` gives a slow schedule: `pointModel`, whose laws are `δ_0`, and
`unitModel`, whose arms have the laws of `pairModel` under `pairZero`; with other sources, or none,
`exists_isSlowSchedule_subsingleton` gives the schedule. Those on anytime learners use
KL-UCB, consistent in every model (`isConsistentLearner_klucb`). The statements on the text after
`thm:main` and `thm:almost` use `pairModel` again, with the slow schedule of `slow_schedule`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Pointwise Topology unitInterval

namespace Incognita.P018

/-! ### The model with two arms -/

/-- The two-point metric space `{0, 1}`. -/
abbrev TwoPoints : Type := ({0, 1} : Set ℝ)

/-- The means of the arms and of the sources of `pairModel`. -/
noncomputable def pairMean (θ : Bool → TwoPoints) (k : Bool) : ℝ :=
  if k then 1 / 2 else 1 / 4 + (θ false : ℝ) / 2

lemma pairMean_mem (θ : Bool → TwoPoints) (k : Bool) :
    pairMean θ k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have h : (θ false : ℝ) = 0 ∨ (θ false : ℝ) = 1 := (θ false).property
  cases k <;> rcases h with h | h <;> norm_num [pairMean, h]

/-- The mean `pairMean θ k`, as a point of `[0, 1]`. -/
noncomputable def pairPoint (θ : Bool → TwoPoints) (k : Bool) : I :=
  ⟨pairMean θ k, by linarith [(pairMean_mem θ k).1], by linarith [(pairMean_mem θ k).2]⟩

/-- The structured model of the witnesses: two arms, two sources and four parameters. -/
noncomputable def pairModel : StructuredModel (Bool → TwoPoints) Bool Bool :=
  bernoulliSourceModel pairPoint pairPoint

/-- The parameter `(0, 0)`. -/
noncomputable def pairZero : Bool → TwoPoints := fun _ ↦ ⟨0, by simp⟩

/-- The parameter `(1, 1)`. -/
noncomputable def pairOne : Bool → TwoPoints := fun _ ↦ ⟨1, by simp⟩

lemma klDiv_pairPoint_ne_top (θ ϑ : Bool → TwoPoints) (k : Bool) :
    InformationTheory.klDiv (LMLExplore.Bandits.bernoulliBandit (pairPoint θ) k)
      (LMLExplore.Bandits.bernoulliBandit (pairPoint ϑ) k) ≠ ∞ := by
  have h := pairMean_mem ϑ k
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
    LMLExplore.klDiv_bernoulliMeasure one_ne_zero, Ne,
    LMLExplore.klBer_eq_top_iff (pairPoint θ k).property (pairPoint ϑ k).property]
  rintro (⟨h0, -⟩ | ⟨h0, -⟩)
  · have h1 : pairMean ϑ k = 0 := h0
    linarith [h.1]
  · have h1 : pairMean ϑ k = 1 := h0
    linarith [h.2]

/-- The arm `true` and its source have the same law under all the parameters. -/
lemma klDiv_pairPoint_true :
    InformationTheory.klDiv (LMLExplore.Bandits.bernoulliBandit (pairPoint pairZero) true)
      (LMLExplore.Bandits.bernoulliBandit (pairPoint pairOne) true) = 0 := by
  have h : pairPoint pairOne true = pairPoint pairZero true := rfl
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply, h]
  exact InformationTheory.klDiv_self _

lemma pairModel_continuous : pairModel.HasContinuousDivergences where
  targetKL_ne_top k θ ϑ := klDiv_pairPoint_ne_top θ ϑ k
  sourceKL_ne_top j θ ϑ := klDiv_pairPoint_ne_top θ ϑ j
  continuous_targetKL _ := continuous_of_discreteTopology
  continuous_sourceKL _ := continuous_of_discreteTopology

lemma gap_pairZero (k : Bool) : gap (pairModel.target pairZero) k = if k then 0 else 1 / 4 := by
  rw [pairModel, gap_bernoulliSourceModel (a := true)]
  · cases k <;> norm_num [pairPoint, pairMean, pairZero]
  · intro k
    rw [← Subtype.coe_le_coe]
    cases k <;> norm_num [pairPoint, pairMean, pairZero]

lemma bestArm_pairZero : bestArm (pairModel.target pairZero) = true := by
  have h := gap_bestArm (ν := pairModel.target pairZero)
  rw [gap_pairZero] at h
  by_contra hne
  norm_num [Bool.eq_false_of_not_eq_true hne] at h

/-- Under `(0, 0)` the arm `true` is the only optimal arm. -/
lemma pairZero_mem : pairZero ∈ pairModel.uniqueOptimal := by
  intro k hk
  rw [bestArm_pairZero] at hk
  rw [gap_pairZero, Bool.eq_false_of_not_eq_true hk]
  norm_num

/-- The parameter `(1, 1)` is an alternative to `(0, 0)`. -/
lemma pairOne_mem : pairOne ∈ pairModel.alternatives pairZero := by
  refine ⟨?_, ?_⟩
  · rw [bestArm_pairZero]
    change 0 < gap (pairModel.target pairOne) true
    rw [pairModel, gap_bernoulliSourceModel (a := false)]
    · norm_num [pairPoint, pairMean, pairOne]
    · intro k
      rw [← Subtype.coe_le_coe]
      cases k <;> norm_num [pairPoint, pairMean, pairOne]
  · rw [bestArm_pairZero]
    exact klDiv_pairPoint_true

/-- The law of the arm `k` and of the source `k` depend on the coordinate `k` only. -/
lemma pairModel_product (k : Bool) (θ ϑ : Bool → TwoPoints) (h : θ k = ϑ k) :
    pairModel.target θ k = pairModel.target ϑ k ∧ pairModel.source θ k = pairModel.source ϑ k := by
  have h' : pairPoint θ k = pairPoint ϑ k := by
    cases k
    · simp [pairPoint, pairMean, h]
    · simp [pairPoint, pairMean]
  simp [pairModel, bernoulliSourceModel, LMLExplore.Bandits.bernoulliBandit_apply, h']

/-- No source samples: the sizes `0`, which are size rules. -/
abbrev noSamples : ℕ → SourceSpace Bool → Bool → ℕ := fun _ ↦ constSize 0

lemma isSourceStrategy_noSamples : IsSourceStrategy noSamples := fun _ ↦ isSizeRule_constSize 0

/-- Witness of `StructuredModel.IsConsistentLearner`: KL-UCB, without source samples. -/
lemma klucbLearner_isConsistentLearner :
    pairModel.IsConsistentLearner (pairModel.sourcePrior noSamples) (P016.klucbLearner Bool) := by
  rw [StructuredModel.isConsistentLearner_sourcePrior_iff]
  refine P016.klucbLearner_isConsistentUnder_any ?_ _
  rintro _ ⟨θ, rfl⟩
  exact ⟨pairModel.target_mem θ, pairModel.source_mem θ⟩

/-! ### The value -/

/-- Hypotheses of `regular_of_dense` (lem:regular). -/
lemma regular_of_dense_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧ Finite TwoPoints :=
  ⟨pairModel, pairZero, le_rfl, pairModel_continuous, pairZero_mem, inferInstance⟩

/-- Hypotheses of `mean_tv_kl` (lem:cont). -/
lemma mean_tv_kl_satisfiable :
    ∃ M : StructuredModel (Bool → TwoPoints) Bool Bool,
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences :=
  ⟨pairModel, le_rfl, pairModel_continuous⟩

/-- Hypotheses of `model_continuous` (lem:cont). -/
lemma model_continuous_satisfiable :
    ∃ M : StructuredModel (Bool → TwoPoints) Bool Bool,
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences :=
  mean_tv_kl_satisfiable

/-- Hypotheses of `information_ge` (lem:value (a)). -/
lemma information_ge_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ ϑ : Bool → TwoPoints),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧
      ϑ ∈ M.closedAlternatives θ :=
  ⟨pairModel, pairZero, pairOne, le_rfl, pairModel_continuous, pairZero_mem,
    subset_closure pairOne_mem.1, pairOne_mem.2⟩

/-- Hypotheses of `value_continuous` (lem:value (d)), with a nonempty set of alternatives. -/
lemma value_continuous_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (D : Set (Bool → TwoPoints)), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ D ⊆ M.closedAlternatives θ ∧ IsClosed D ∧ D.Nonempty :=
  ⟨pairModel, pairZero, {pairOne}, le_rfl, pairModel_continuous, pairZero_mem,
    Set.singleton_subset_iff.2 ⟨subset_closure pairOne_mem.1, pairOne_mem.2⟩, isClosed_singleton,
    Set.singleton_nonempty _⟩

/-- Hypotheses of `value_attained` (lem:value (b)), with a nonempty set of alternatives. -/
lemma value_attained_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (D : Set (Bool → TwoPoints)), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ D ⊆ M.closedAlternatives θ ∧ D.Nonempty :=
  let ⟨M, θ, D, h1, h2, h3, h4, _, h5⟩ := value_continuous_satisfiable
  ⟨M, θ, D, h1, h2, h3, h4, h5⟩

/-- Hypotheses of `robust_plan` (lem:plan), with a nonempty set of alternatives. -/
lemma robust_plan_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (D : Set (Bool → TwoPoints)) (ε : ℝ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ D ⊆ closure (M.suboptimalAt (bestArm (M.target θ))) ∧ IsClosed D ∧
      0 < ε ∧ D.Nonempty :=
  let ⟨M, θ, D, h1, h2, h3, h4, h5, h6⟩ := value_continuous_satisfiable
  ⟨M, θ, D, 1, h1, h2, h3, fun _ h ↦ (h4 h).1, h5, one_pos, h6⟩

/-- Hypotheses of `value_convex` (lem:value (c)), with a nonempty set of alternatives. -/
lemma value_convex_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (D : Set (Bool → TwoPoints)), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ D ⊆ M.closedAlternatives θ ∧ D.Nonempty :=
  value_attained_satisfiable

/-- Hypotheses of `value_semicontinuous` (lem:usc), with a parameter in `Θ_1`. -/
lemma value_semicontinuous_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (_ : Bool → ℝ≥0) (g : ℝ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ g ∈ Set.Icc (0 : ℝ) 1 ∧
      M.uniqueOptimal.Nonempty :=
  ⟨pairModel, 0, 0, le_rfl, pairModel_continuous, by simp, pairZero, pairZero_mem⟩

/-- Hypotheses of `product_value` (cor:product). -/
lemma product_value_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints) (_ : Bool → ℝ≥0),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      (∀ k θ ϑ, θ k = ϑ k → M.target θ k = M.target ϑ k ∧ M.source θ k = M.source ϑ k) ∧
      θ ∈ M.uniqueOptimal :=
  ⟨pairModel, pairZero, 0, le_rfl, pairModel_continuous, pairModel_product, pairZero_mem⟩

/-! ### The lower bounds -/

/-- Hypotheses of `change_of_measure` (lem:change): trivial prior data and randomisation, the
learner that always pulls the arm `false`, and `T = 1`. -/
lemma change_of_measure_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (P : (Bool → TwoPoints) → Measure Unit) (Q : Measure Unit)
      (f : (n : ℕ) → Unit × Unit × (Fin n → Bool × ℝ) → Bool) (T : ℕ)
      (E : Set (Unit × Unit × (Fin T → Bool × ℝ))),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧
      (∀ ϑ, IsProbabilityMeasure (P ϑ)) ∧ IsProbabilityMeasure Q ∧ (∀ n, Measurable (f n)) ∧
      1 ≤ T ∧ MeasurableSet E :=
  ⟨pairModel, pairZero, fun _ ↦ Measure.dirac (), Measure.dirac (), fun _ _ ↦ false, 1, Set.univ,
    le_rfl, pairModel_continuous, pairZero_mem, fun _ ↦ inferInstance, inferInstance,
    fun _ ↦ measurable_const, le_rfl, MeasurableSet.univ⟩

/-- Hypotheses of `exchange_source` (lem:exchange (b)), with `δ = 1/2`, `B = 1` and `S` the
source of the arm `true`, whose law is the same under all the parameters. -/
lemma exchange_source_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ ϑ : Bool → TwoPoints)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool)
      (δ B : ℝ) (S : Finset Bool), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ IsSourceStrategy ρ ∧ M.IsConsistentLearner (M.sourcePrior ρ) π ∧
      ϑ ∈ M.alternatives θ ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < B ∧ S.Nonempty ∧
      ∀ j ∈ S, M.sourceKL j θ ϑ = 0 := by
  refine ⟨pairModel, pairZero, pairOne, noSamples, P016.klucbLearner Bool, 1 / 2, 1, {true}, le_rfl,
    pairModel_continuous, pairZero_mem, isSourceStrategy_noSamples,
    klucbLearner_isConsistentLearner, pairOne_mem, by norm_num, one_pos,
    Finset.singleton_nonempty _, fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.1 hj]
  exact klDiv_pairPoint_true

/-- Hypotheses of `exchange_prior` (lem:exchange (a)): the prior data are source data. -/
lemma exchange_prior_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ ϑ : Bool → TwoPoints)
      (P : ℕ → (Bool → TwoPoints) → Measure (Source Bool))
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (δ B : ℝ), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧ (∀ T ϑ, IsProbabilityMeasure (P T ϑ)) ∧
      M.IsConsistentLearner P π ∧ ϑ ∈ M.alternatives θ ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < B :=
  ⟨pairModel, pairZero, pairOne, pairModel.sourcePrior noSamples, P016.klucbLearner Bool, 1 / 2, 1,
    le_rfl, pairModel_continuous, pairZero_mem, fun _ _ ↦ inferInstance,
    klucbLearner_isConsistentLearner, pairOne_mem, by norm_num, one_pos⟩

/-- Hypotheses of `lower_source` (lem:lower), that of its second claim included: `Θ` is finite, so
all the alternatives form a closed set and `(0, 0)` is regular. -/
lemma lower_source_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (ε : ℝ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧
      IsSourceStrategy ρ ∧ M.IsConsistentLearner (M.sourcePrior ρ) π ∧ 0 < ε ∧ M.IsRegular θ :=
  ⟨pairModel, pairZero, noSamples, P016.klucbLearner Bool, 1, le_rfl, pairModel_continuous,
    pairZero_mem, isSourceStrategy_noSamples, klucbLearner_isConsistentLearner, one_pos,
    pairZero_mem, fun c ↦ by
      rw [StructuredModel.value, StructuredModel.closedValue, StructuredModel.alternatives,
        StructuredModel.closedAlternatives, (isClosed_discrete _).closure_eq]⟩

/-- Hypotheses of `lower_truncated` (lem:truncated), with `B = 1`. -/
lemma lower_truncated_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool)
      (B ε : ℝ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧
      IsSourceStrategy ρ ∧ M.IsConsistentLearner (M.sourcePrior ρ) π ∧ 0 < B ∧ 0 < ε :=
  let ⟨M, θ, ρ, π, ε, h1, h2, h3, h4, h5, h6, _⟩ := lower_source_satisfiable
  ⟨M, θ, ρ, π, 1, ε, h1, h2, h3, h4, h5, one_pos, h6⟩

/-- Hypotheses of `lower_finite` (lem:lower-finite): four parameters, and source data. -/
lemma lower_finite_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (P : ℕ → (Bool → TwoPoints) → Measure (Source Bool))
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (ε : ℝ), Finite (Bool → TwoPoints) ∧
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ θ ∈ M.uniqueOptimal ∧
      (∀ T ϑ, IsProbabilityMeasure (P T ϑ)) ∧ M.IsConsistentLearner P π ∧ 0 < ε :=
  ⟨pairModel, pairZero, pairModel.sourcePrior noSamples, P016.klucbLearner Bool, 1, inferInstance,
    le_rfl, pairModel_continuous, pairZero_mem, fun _ _ ↦ inferInstance,
    klucbLearner_isConsistentLearner, one_pos⟩

/-- Hypotheses of `values_agree` (lem:agree): four parameters and no source samples. -/
lemma values_agree_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (v : ℕ → Source Bool → ℝ≥0∞),
      Finite (Bool → TwoPoints) ∧ 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ IsSourceStrategy ρ ∧
      ∀ T s, v T s = (M.realisedValue θ T fun ϑ ↦
        priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) s) /
          ENNReal.ofReal (Real.log T) :=
  ⟨pairModel, pairZero, noSamples, _, inferInstance, le_rfl, pairModel_continuous, pairZero_mem,
    isSourceStrategy_noSamples, fun _ _ ↦ rfl⟩

/-! ### The common shift -/

/-- The parameter of the common-shift model with the means `1/4`, `1/2` and the shift `0`. -/
noncomputable def shiftParam : CommonShiftParam Bool (1 / 8) 1 :=
  ⟨(fun k ↦ if k then 1 / 2 else 1 / 4, 0), fun k ↦ by cases k <;> norm_num, by norm_num,
    fun k ↦ by cases k <;> norm_num⟩

lemma gap_shiftParam (J : Set Bool) (k : Bool) :
    gap ((commonShiftModel J (1 / 8) 1).target shiftParam) k = if k then 0 else 1 / 4 := by
  have h (k : Bool) : (Set.projIcc (0 : ℝ) 1 zero_le_one (shiftParam.val.1 k) : ℝ) =
      if k then 1 / 2 else 1 / 4 := by
    rw [Set.projIcc_of_mem _ (by cases k <;> norm_num [shiftParam])]
    rfl
  rw [commonShiftModel, gap_bernoulliSourceModel (a := true), h, h]
  · cases k <;> norm_num
  · intro k
    rw [← Subtype.coe_le_coe, h, h]
    cases k <;> norm_num

lemma shiftParam_mem (J : Set Bool) :
    shiftParam ∈ (commonShiftModel J (1 / 8) 1).uniqueOptimal := by
  have h := gap_bestArm (ν := (commonShiftModel J (1 / 8) 1).target shiftParam)
  intro k hk
  rw [gap_shiftParam] at h ⊢
  cases k
  · norm_num
  · rw [Bool.eq_false_of_not_eq_true hk.symm] at h
    norm_num at h

/-- Hypotheses of `shift_value` (prop:shift (ii)–(iv)): `J` is the set of the sub-optimal arms, as
in its claim (iii), and the first case of this claim holds. -/
lemma shift_value_satisfiable :
    ∃ (μlow bmax : ℝ) (J : Set Bool) (θ : CommonShiftParam Bool μlow bmax),
      2 ≤ Fintype.card Bool ∧ μlow ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < bmax ∧
      θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal ∧
      (∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow)) ∧
      (∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) ∧ |θ.val.2| < bmax ∧
      J = {bestArm ((commonShiftModel J μlow bmax).target θ)}ᶜ ∧
      -bmax < θ.val.2 - BatchedBandits.minGap ((commonShiftModel J μlow bmax).target θ) := by
  have hb (J : Set Bool) : bestArm ((commonShiftModel J (1 / 8) 1).target shiftParam) = true := by
    by_contra hne
    have := shiftParam_mem J true (Ne.symm hne)
    rw [gap_shiftParam] at this
    norm_num at this
  refine ⟨1 / 8, 1, {true}ᶜ, shiftParam, le_rfl, by norm_num, one_pos, shiftParam_mem _,
    fun k ↦ by cases k <;> norm_num [shiftParam], fun k ↦ by cases k <;> norm_num [shiftParam],
    by norm_num [shiftParam], by rw [hb], ?_⟩
  have h := BatchedBandits.minGap_le (c := false)
    (ν := (commonShiftModel ({true}ᶜ : Set Bool) (1 / 8) 1).target shiftParam)
    (by rw [gap_shiftParam]; norm_num)
  rw [gap_shiftParam] at h
  norm_num [shiftParam] at h ⊢
  linarith

/-- Hypotheses of `shift_regular` (prop:shift, first claim and (i)), those on the parameter in its
conclusion included, with one source on the arm `false`. -/
lemma shift_regular_satisfiable :
    ∃ (μlow bmax : ℝ) (J : Set Bool) (θ : CommonShiftParam Bool μlow bmax),
      2 ≤ Fintype.card Bool ∧ μlow ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < bmax ∧
      θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal ∧
      (∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow)) ∧
      (∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) ∧ |θ.val.2| < bmax ∧
      ∀ k ≠ bestArm ((commonShiftModel J μlow bmax).target θ),
        θ.val.2 - gap ((commonShiftModel J μlow bmax).target θ) k ≠ -bmax :=
  ⟨1 / 8, 1, {false}, shiftParam, le_rfl, by norm_num, one_pos, shiftParam_mem _,
    fun k ↦ by cases k <;> norm_num [shiftParam], fun k ↦ by cases k <;> norm_num [shiftParam],
    by norm_num [shiftParam], fun k _ ↦ by
      rw [gap_shiftParam]; cases k <;> norm_num [shiftParam]⟩

/-! ### A slow schedule -/

/-- The model with one parameter, two arms and one source, whose laws are all `δ_0`. -/
noncomputable def pointModel : StructuredModel Unit Bool Unit where
  target _ := Kernel.const _ (Measure.dirac 0)
  source _ := Kernel.const _ (Measure.dirac 0)
  target_mem _ := ⟨inferInstance, fun _ ↦ by simp [ae_dirac_eq]⟩
  source_mem _ := ⟨inferInstance, fun _ ↦ by simp [ae_dirac_eq]⟩

lemma pointModel_continuous : pointModel.HasContinuousDivergences where
  targetKL_ne_top k θ ϑ := by simp [StructuredModel.targetKL, pointModel]
  sourceKL_ne_top j θ ϑ := by simp [StructuredModel.sourceKL, pointModel]
  continuous_targetKL _ := continuous_of_discreteTopology
  continuous_sourceKL _ := continuous_of_discreteTopology

/-- The null stacks have the frequencies of the cells of `δ_0`. -/
lemma zero_mem_goodStacks {β : Type*} [MeasurableSpace β] (h : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (m : ℕ) : (0 : β → ℕ → ℝ) ∈ goodStacks (Kernel.const β (Measure.dirac (0 : ℝ))) h 1 n₀ m := by
  intro n hn k
  have hn0 : (n : ℝ) ≠ 0 := by have := hn₀.trans hn.1; positivity
  refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ ↦ ?_) zero_le_one
  rw [abs_eq_zero, sub_eq_zero, cellFreq, cellLaw, Kernel.const_apply,
    Measure.map_dirac' (measurable_dyadicCell h)]
  by_cases hi : dyadicCell h 0 = i
  · simp [Learning.pullCount, hi, hn0, Measure.real]
  · simp [Learning.pullCount, hi, Measure.real]

/-- The good event has probability one in `pointModel`. -/
lemma pointModel_good (θ : Unit) (h : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (m : ℕ) :
    ((sourceMeasure (pointModel.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ pointModel.target θ k))
      {x | x.1.2 ∈ goodStacks (pointModel.source θ) h 1 n₀ m ∧
        x.2 ∈ goodStacks (pointModel.target θ) h 1 n₀ m}ᶜ = 0 := by
  refine measure_mono_null (t := {x | x.1.2 = 0 ∧ x.2 = 0}ᶜ)
    (Set.compl_subset_compl.2 fun x hx ↦ ?_) ?_
  · exact ⟨by rw [hx.1]; exact zero_mem_goodStacks h hn₀ m,
      by rw [hx.2]; exact zero_mem_goodStacks h hn₀ m⟩
  · have hm : MeasurableSet {x : SourceSpace Unit × (Bool → ℕ → ℝ) | x.1.2 = 0 ∧ x.2 = 0}ᶜ :=
      ((measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    simp only [sourceMeasure, pointModel, Kernel.const_apply, Measure.infinitePi_dirac,
      Measure.prod_dirac]
    rw [Measure.map_apply (by fun_prop) hm, Measure.map_apply (by fun_prop)
      (hm.preimage (by fun_prop))]
    convert measure_empty (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
    ext x
    simp [funext_iff]

/-- The factor `w_T = (log log log T)^{1/3}`. -/
noncomputable def slowWidth (T : ℝ) : ℝ := Real.log (Real.log (Real.log T)) ^ (1 / 3 : ℝ)

/-- The bounds that a large horizon satisfies. -/
lemma eventually_slow : ∀ᶠ T : ℝ in atTop, 16 ≤ T ∧ 2 ≤ Real.log T ∧ 1 ≤ Real.log (Real.log T) ∧
    1 ≤ Real.log (Real.log (Real.log T)) ∧
    Real.log (Real.log T) ≤ Real.log T ^ (1 / 8 : ℝ) ∧
    6 * Real.log (Real.log T) ^ 3 ≤ Real.log T ∧ 6 * Real.log T ^ 2 + 8 ≤ √T := by
  have h1 := Real.tendsto_log_atTop
  have h2 := h1.comp h1
  have h3 := h1.comp h2
  have h4 := (isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).def one_pos
  have h5 := (Real.isLittleO_pow_log_id_atTop (n := 3)).def (c := 1 / 6) (by norm_num)
  have h6 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := 1 / 48) (by norm_num)
  filter_upwards [eventually_ge_atTop 16, h1.eventually_ge_atTop 2, h2.eventually_ge_atTop 1,
    h3.eventually_ge_atTop 1, h1.eventually h4, h1.eventually h5,
    Real.tendsto_sqrt_atTop.eventually h6, Real.tendsto_sqrt_atTop.eventually_ge_atTop 16]
    with T a1 a2 a3 a4 a5 a6 a7 a8
  simp only [Function.comp_apply] at a3 a4
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at a5
    exact a5
  · rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith)] at a6
    linarith
  · rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith),
      Real.log_sqrt (by linarith)] at a7
    nlinarith

/-- With the radius `2` all the stacks are in the good event. -/
lemma mem_goodStacks_two {β : Type*} [MeasurableSpace β] (ν : Kernel β ℝ) [IsMarkovKernel ν]
    (h n₀ m : ℕ) (X : β → ℕ → ℝ) : X ∈ goodStacks ν h 2 n₀ m := fun _ _ _ ↦ cellDist_le_two ..

/-- Witness of `StructuredModel.IsSlowSchedule`: a slow schedule for the models with one parameter,
of factor `slowWidth`, with two cells and the radius `2`. -/
lemma exists_isSlowSchedule_unit (M : StructuredModel Unit Bool Unit) :
    ∃ S : Schedule Bool, M.IsSlowSchedule S ∧ ∀ T, S.radius T = 2 := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 eventually_slow
  obtain ⟨N₁, -, hN₁⟩ := Schedule.exists_initialPulls_le (α := Bool) le_rfl
  have hK : (Fintype.card Bool : ℝ) = 2 := by simp
  set N : ℕ := max 16 (max ⌈A⌉₊ N₁) with hN
  have hb (T : ℝ) (hT : N ≤ T) := hA T ((Nat.le_ceil A).trans ((by
    exact_mod_cast (le_max_left _ _).trans (le_max_right 16 _) : (⌈A⌉₊ : ℝ) ≤ N).trans hT))
  have hw1 (T : ℝ) (hT : N ≤ T) : 1 ≤ slowWidth T :=
    Real.one_le_rpow (hb T hT).2.2.2.1 (by norm_num)
  have hwℓ (T : ℝ) (hT : N ≤ T) : slowWidth T ≤ Real.log (Real.log T) := by
    obtain ⟨-, -, h3, h4, -⟩ := hb T hT
    calc slowWidth T ≤ Real.log (Real.log (Real.log T)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; exact Real.log_le_self (by linarith)
  have hwL (T : ℝ) (hT : N ≤ T) : slowWidth T ≤ Real.log T :=
    (hwℓ T hT).trans (Real.log_le_self (by linarith [(hb T hT).2.1]))
  have hceil (T : ℝ) (hT : N ≤ T) : (⌈slowWidth T * Real.log T⌉₊ : ℝ) ≤ Real.log T ^ 2 + 1 := by
    have h2 := (hb T hT).2.1
    have := (Nat.ceil_lt_add_one (a := slowWidth T * Real.log T)
      (by have := hw1 T hT; positivity)).le
    nlinarith [hwL T hT]
  have hlog (T T' : ℝ) (hT : N ≤ T) (h : T ≤ T') : Real.log T ≤ Real.log T' :=
    Real.log_le_log (by linarith [(hb T hT).1]) h
  have hloglog (T T' : ℝ) (hT : N ≤ T) (h : T ≤ T') :
      Real.log (Real.log T) ≤ Real.log (Real.log T') :=
    Real.log_le_log (by linarith [(hb T hT).2.1]) (hlog T T' hT h)
  have hmono (T T' : ℝ) (hT : N ≤ T) (h : T ≤ T') : slowWidth T ≤ slowWidth T' := by
    obtain ⟨-, -, h3, h4, -⟩ := hb T hT
    exact Real.rpow_le_rpow (by linarith)
      (Real.log_le_log (by linarith) (hloglog T T' hT h)) (by norm_num)
  let S : Schedule Bool :=
    { start := N
      width := slowWidth
      level := fun _ ↦ 1
      radius := fun _ ↦ 2
      three_le_start := le_trans (by norm_num) (le_max_left _ _)
      one_le_width := hw1
      one_le_level := fun _ _ ↦ le_rfl
      radius_pos := fun _ _ ↦ two_pos
      initialPulls_le := fun T hT ↦ (hN₁ T (le_trans (by
        exact_mod_cast (le_max_right _ _).trans (le_max_right 16 _)) hT)).trans
        (min_le_min_right _ (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hw1 T hT)
          (by linarith [(hb T hT).2.1])))) }
  have hm (T : ℝ) (hT : N ≤ T) : (S.maxPulls T : ℝ) ≤ ⌈slowWidth T * Real.log T⌉₊ := by
    exact_mod_cast min_le_left _ _
  refine ⟨S, ?_, fun _ ↦ rfl⟩
  constructor
  · exact le_max_left _ _
  · exact (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  · exact hmono
  · intro T T' hT h
    have h2 := (hb T hT).2.1
    refine min_le_min (Nat.ceil_mono (mul_le_mul (hmono T T' hT h) (hlog T T' hT h)
      (by linarith) ((zero_le_one.trans (hw1 T hT)).trans (hmono T T' hT h)))) (Nat.floor_mono ?_)
    gcongr
  · exact fun T hT ↦ (hwℓ T hT).trans (hb T hT).2.2.2.2.1
  · exact hwℓ
  · intro T hT
    rw [hK]
    linarith [hceil T hT, (hb T hT).2.2.2.2.2.2]
  · intro T hT
    have hη : 0 ≤ (slowWidth T ^ 3)⁻¹ := by have := hw1 T hT; positivity
    constructor
    · intro k θ' ϑ p _ _
      simp [StructuredModel.targetKL]
    · intro k θ' ϑ p _ _
      simp [StructuredModel.sourceKL]
    · intro k θ' θ'' _
      exact ⟨by simpa using hη, fun ϑ ↦ by simp [StructuredModel.targetKL]⟩
    · intro k θ' θ'' _ ϑ
      simp [StructuredModel.sourceKL]
  · intro T hT
    obtain ⟨-, h2, h3, -, -, h6, -⟩ := hb T hT
    have hw := hw1 T hT
    have hlog3 : Real.log (S.maxPulls T + 1) ≤ 3 * Real.log (Real.log T) := by
      rw [← Real.log_rpow (by linarith) 3 |>.symm.symm]
      refine Real.log_le_log (by positivity) ?_
      have : Real.log T ^ (3 : ℝ) = Real.log T ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
      rw [this]
      nlinarith [hm T hT, hceil T hT]
    rw [le_div_iff₀ (by change 0 < slowWidth T ^ 2; positivity)]
    have hw2 : slowWidth T ^ 2 ≤ Real.log (Real.log T) ^ 2 := by gcongr; exact hwℓ T hT
    calc (2 : ℝ) ^ S.level T * Real.log (S.maxPulls T + 1) * slowWidth T ^ 2
        ≤ 2 ^ 1 * (3 * Real.log (Real.log T)) * Real.log (Real.log T) ^ 2 := by gcongr
      _ = 6 * Real.log (Real.log T) ^ 3 := by ring
      _ ≤ _ := h6
  · intro T hT θ
    refine (measure_mono_null (t := ∅) ?_ measure_empty).trans_le zero_le
    exact fun x hx ↦ hx ⟨mem_goodStacks_two _ _ _ _ _, mem_goodStacks_two _ _ _ _ _⟩
  · intro T hT
    have h2 := (hb T hT).2.1
    have hw := hw1 T hT
    refine (hm T hT).trans ?_
    have := (Nat.ceil_lt_add_one (a := slowWidth T * Real.log T) (by positivity)).le
    change _ ≤ 2 * slowWidth T * Real.log T
    nlinarith
  · intro T T' hT h hTT'
    obtain ⟨-, h2, h3, h4, -⟩ := hb T hT
    have hw := hw1 T hT
    have h3' : 1 ≤ Real.log (Real.log T') := h3.trans (hloglog T T' hT h)
    have ha : slowWidth T ^ 3 = Real.log (Real.log (Real.log T)) := by
      rw [slowWidth, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h5 : Real.log (Real.log T') ≤ 2 * Real.log (Real.log T) := by
      have := Real.log_le_log (by linarith [hlog T T' hT h]) hTT'
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h6 : Real.log (Real.log (Real.log T')) ≤ 1 + Real.log (Real.log (Real.log T)) := by
      have := Real.log_le_log (by linarith) h5
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [Real.log_two_lt_d9]
    change slowWidth T' ≤ slowWidth T + (slowWidth T ^ 2)⁻¹
    have hs : 0 ≤ slowWidth T + (slowWidth T ^ 2)⁻¹ := by positivity
    rw [slowWidth, one_div, Real.rpow_inv_le_iff_of_pos
      (zero_le_one.trans (h4.trans (Real.log_le_log (by linarith) (hloglog T T' hT h)))) hs
      (by norm_num), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hi : slowWidth T ^ 2 * (slowWidth T ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hi0 : 0 < (slowWidth T ^ 2)⁻¹ := by positivity
    generalize (slowWidth T ^ 2)⁻¹ = b at *
    have : (slowWidth T + b) ^ 3 = slowWidth T ^ 3 + 3 * (slowWidth T ^ 2 * b) +
      3 * slowWidth T * b ^ 2 + b ^ 3 := by ring
    rw [this, hi, ha]
    have : 0 ≤ 3 * slowWidth T * b ^ 2 + b ^ 3 := by positivity
    linarith

/-- A slow schedule for `pointModel`. -/
lemma exists_isSlowSchedule_pointModel : ∃ S : Schedule Bool, pointModel.IsSlowSchedule S :=
  (exists_isSlowSchedule_unit _).imp fun _ h ↦ h.1

/-- A slow schedule for the models with one parameter, whatever the sources: that of
`exists_isSlowSchedule_unit`, for which every point is in the good event. -/
lemma exists_isSlowSchedule_subsingleton {ι : Type*} [MeasurableSpace ι]
    (M : StructuredModel Unit Bool ι) : ∃ S : Schedule Bool, M.IsSlowSchedule S := by
  obtain ⟨S, hS, hr⟩ := exists_isSlowSchedule_unit
    ⟨M.target, pointModel.source, M.target_mem, pointModel.source_mem⟩
  refine ⟨S, { hS with
    isCellPrecision := fun T hT ↦ { hS.isCellPrecision T hT with
      sourceKL_le_klDiv := fun j θ' ϑ p _ _ ↦ by simp [StructuredModel.sourceKL]
      source_close := fun j θ' θ'' _ ϑ ↦ by simp [StructuredModel.sourceKL] }
    measure_compl_good_le := fun T _ θ ↦
      (measure_mono_null (t := ∅) ?_ measure_empty).trans_le zero_le }⟩
  rw [hr]
  exact fun x hx ↦ hx ⟨mem_goodStacks_two _ _ _ _ _, mem_goodStacks_two _ _ _ _ _⟩

/-! ### The upper bounds: evidence, cells and schedules -/

/-- Hypotheses of `ucb_regret` (lem:ucb). -/
lemma ucb_regret_satisfiable :
    ∃ (_ : StructuredModel (Bool → TwoPoints) Bool Bool) (_ : Bool → TwoPoints),
      2 ≤ Fintype.card Bool :=
  ⟨pairModel, pairZero, le_rfl⟩

/-- Hypotheses of `laplace_lower` (lem:laplace (a)): one observation, two cells, and the law of the
arm `false`. -/
lemma laplace_lower_satisfiable :
    ∃ (h n : ℕ) (y : ℕ → ℝ) (P : Measure ℝ), 1 ≤ h ∧ 1 ≤ n ∧ (∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsProbabilityMeasure P ∧ ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨1, 1, 0, pairModel.target pairZero false, le_rfl, le_rfl, fun _ _ ↦ by simp, inferInstance,
    (pairModel.target_mem pairZero).2 false⟩

/-- Hypotheses of `laplace_exp` (lem:laplace (b)): one stack of law `Ber(1/4)`, on the space of its
values, and the size `1`. -/
lemma laplace_exp_satisfiable :
    ∃ (μ : Measure (Unit × ℕ → ℝ)) (h : ℕ) (P : Unit → Measure ℝ)
      (ζ : Unit → ℕ → (Unit × ℕ → ℝ) → ℝ) (ϖ : (Unit × ℕ → ℝ) → Unit) (E : Set (Unit × ℕ → ℝ))
      (τ : (Unit × ℕ → ℝ) → Unit → ℕ), IsProbabilityMeasure μ ∧ 1 ≤ h ∧
      (∀ l, IsProbabilityMeasure (P l) ∧ ∀ᵐ x ∂(P l), x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ l i, Measurable (ζ l i)) ∧ (∀ l i, HasLaw (ζ l i) (P l) μ) ∧ Measurable ϖ ∧
      iIndepFun (fun p : Unit × ℕ ↦ ζ p.1 p.2) μ ∧
      IndepFun ϖ (fun ω (p : Unit × ℕ) ↦ ζ p.1 p.2 ω) μ ∧
      ∀ n : Unit → ℕ, MeasurableSet[MeasurableSpace.comap
        (fun ω ↦ (ϖ ω, fun (l : Unit) (i : Fin (n l)) ↦ ζ l i ω)) inferInstance]
          (E ∩ {ω | τ ω = n}) := by
  refine ⟨Measure.infinitePi fun _ ↦ pairModel.target pairZero false, 1,
    fun _ ↦ pairModel.target pairZero false, fun l i ω ↦ ω (l, i), fun _ ↦ (), Set.univ,
    fun _ _ ↦ 1, inferInstance, le_rfl,
    fun _ ↦ ⟨inferInstance, (pairModel.target_mem pairZero).2 false⟩, fun _ _ ↦ by fun_prop,
    fun l i ↦ (measurePreserving_eval_infinitePi
      (fun _ : Unit × ℕ ↦ pairModel.target pairZero false) (l, i)).hasLaw, measurable_const,
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id, indepFun_const_left _ _,
    fun n ↦ ?_⟩
  exact MeasurableSet.univ.inter (MeasurableSet.const _)

/-- Hypotheses of `cell_precision` (lem:quant), with `η = 1`. -/
lemma cell_precision_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (η : ℝ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ 0 < η :=
  ⟨pairModel, 1, le_rfl, pairModel_continuous, one_pos⟩

/-- Hypotheses of `slow_schedule` (lem:schedule). -/
lemma slow_schedule_satisfiable :
    ∃ M : StructuredModel (Bool → TwoPoints) Bool Bool,
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences :=
  mean_tv_kl_satisfiable

/-- Hypotheses of `source_prior_evidence` (lem:source, first claim): the constant schedule of
parameters `w = ρ = 1`, at its first horizon. -/
lemma source_prior_evidence_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (ρ : ℕ → SourceSpace Bool → Bool → ℕ)
      (S : Schedule Bool) (T : ℕ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      IsSourceStrategy ρ ∧ S.start ≤ T :=
  ⟨pairModel, noSamples, Schedule.constant Bool 1 1 le_rfl one_pos, _, le_rfl, pairModel_continuous,
    isSourceStrategy_noSamples, le_rfl⟩

/-- Hypotheses of `evidence_ge` (lem:evid). -/
lemma evidence_ge_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (_ : Unit) (T : ℝ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧ S.start ≤ T :=
  let ⟨S, hS⟩ := exists_isSlowSchedule_pointModel
  ⟨pointModel, S, (), S.start, le_rfl, pointModel_continuous, hS, le_rfl⟩

/-- Hypotheses of `source_evidence_ge` (lem:source, second claim). -/
lemma source_evidence_ge_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (_ : Unit) (s : ℕ → ℝ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧
      ∀ T : ℕ, s T = Fintype.card Unit * (3 + 2 * M.divergenceBound.toReal) / S.width T ^ 2 :=
  let ⟨S, hS⟩ := exists_isSlowSchedule_pointModel
  ⟨pointModel, S, (), _, le_rfl, pointModel_continuous, hS, fun _ ↦ rfl⟩

/-! ### The learner `Plan-Test-Commit` -/

/-- The model with one parameter, whose arms have the laws of `pairModel` under `pairZero` and whose
source has the law `Ber(1/2)`. -/
noncomputable def unitModel : StructuredModel Unit Bool Unit :=
  bernoulliSourceModel (fun _ ↦ pairPoint pairZero) fun _ _ ↦ pairPoint pairZero true

/-- A model with one parameter has continuous divergences. -/
lemma hasContinuousDivergences_unit (M : StructuredModel Unit Bool Unit) :
    M.HasContinuousDivergences where
  targetKL_ne_top k θ ϑ := by simp [StructuredModel.targetKL]
  sourceKL_ne_top j θ ϑ := by simp [StructuredModel.sourceKL]
  continuous_targetKL _ := continuous_of_discreteTopology
  continuous_sourceKL _ := continuous_of_discreteTopology

lemma unitModel_isRegular : unitModel.IsRegular () :=
  ⟨pairZero_mem, fun c ↦ by
    simp only [StructuredModel.value, StructuredModel.closedValue, StructuredModel.alternatives,
      StructuredModel.closedAlternatives, (isClosed_discrete _).closure_eq]⟩

/-- Hypotheses of `exact_upper` (thm:main (ii), (iii)), those of its conclusion included. -/
lemma exact_upper_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (ρ : ℕ → SourceSpace Unit → Unit → ℕ)
      (θ : Unit), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧
      IsSourceStrategy ρ ∧ θ ∈ M.uniqueOptimal ∧ M.IsRegular θ :=
  let ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, fun _ ↦ constSize 0, (), le_rfl, hasContinuousDivergences_unit _, hS,
    fun _ ↦ isSizeRule_constSize 0, pairZero_mem, unitModel_isRegular⟩

/-- Hypotheses of `value_pointwise` (thm:pointwise). -/
lemma value_pointwise_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (ρ : ℕ → SourceSpace Unit → Unit → ℕ)
      (θ : Unit), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧
      IsSourceStrategy ρ ∧ θ ∈ M.uniqueOptimal :=
  let ⟨M, S, ρ, θ, h1, h2, h3, h4, h5, _⟩ := exact_upper_satisfiable
  ⟨M, S, ρ, θ, h1, h2, h3, h4, h5⟩

/-- Hypotheses of `value_almost` (thm:almost), with a Dirac mass; those of its conclusion are in
`value_pointwise_satisfiable`. -/
lemma value_almost_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (μ : Measure M.uniqueOptimal),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ BorelSpace Unit ∧ M.IsSlowSchedule S ∧
      IsFiniteMeasure μ ∧ μ ≠ 0 :=
  let ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, Measure.dirac ⟨(), pairZero_mem⟩, le_rfl, hasContinuousDivergences_unit _,
    inferInstance, hS, inferInstance, NeZero.ne _⟩

/-- Hypotheses of `bad_events` (lem:risk), those of its conclusion included: in `pointModel` the
regret is `0`, and so is the constant of UCB1. -/
lemma bad_events_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (T : ℕ) (P : Unit → Measure Unit)
      (G : Unit → Unit → EReal) (θ : Unit) (g C : ℝ), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ S.start ≤ T ∧ (∀ ϑ, IsProbabilityMeasure (P ϑ)) ∧
      IsPriorEvidence P G ∧ g ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) ∧
      ∀ (e : Fin (Fintype.card Bool) ≃ Bool) (T' n : ℕ), 3 ≤ T' → 1 ≤ n → n ≤ T' →
        ∫ ω, regret (M.target θ) Learning.IT.action n ω ∂(Learning.trajMeasure
          (BatchedBandits.ucbAlg e) (Learning.Environment.bandit (M.target θ))) ≤
            C * Real.log T' :=
  ⟨pointModel, Schedule.constant Bool 1 1 le_rfl one_pos, _, fun _ ↦ Measure.dirac (), 0, (), 0, 0,
    le_rfl, pointModel_continuous, le_rfl, fun _ ↦ inferInstance, isPriorEvidence_zero _, by simp,
    fun _ h ↦ h.le, fun e T' n _ _ _ ↦ by simp [regret_eq_sum_gap, gap, pointModel]⟩

/-- Hypotheses of `ptc_consistent` (lem:risk, last claim): a constant schedule, no evidence. -/
lemma ptc_consistent_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (P : ℕ → Unit → Measure Unit)
      (G : ℕ → Unit → Unit → EReal) (g : ℕ → ℝ), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ (∀ᶠ T : ℕ in atTop, S.width T ≤ Real.log T) ∧
      (∀ T ϑ, IsProbabilityMeasure (P T ϑ)) ∧ (∀ T, S.start ≤ T → IsPriorEvidence (P T) (G T)) ∧
      (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) :=
  ⟨unitModel, Schedule.constant Bool 1 1 le_rfl one_pos, fun _ _ ↦ Measure.dirac (), 0, 0, le_rfl,
    hasContinuousDivergences_unit _,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    fun _ _ ↦ inferInstance, fun _ _ ↦ isPriorEvidence_zero _, by simp, tendsto_const_nhds⟩

/-- Hypotheses of `one_plan` (lem:run), those of its conclusion included, at every `T ≥ T_0`. With
one parameter no `ϑ` is in `𝓑_{k⋆}`, and the least numbers of pulls suffice. -/
lemma one_plan_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (θ : Unit)
      (P : Unit → Measure Unit) (G : Unit → Unit → EReal), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧ θ ∈ M.uniqueOptimal ∧
      (∀ ϑ, IsProbabilityMeasure (P ϑ)) ∧ IsPriorEvidence P G ∧ ∀ T : ℕ, S.start ≤ T →
      (goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)).Nonempty ∧
      ∃ n : Bool → ℕ, (∀ k, n k ∈ Set.Icc (initialPulls T) (S.maxPulls T)) ∧
        M.IsSufficient (G ()) 0 ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
          (fun k ↦ (n k : ℝ≥0)) := by
  obtain ⟨S, hS, hr⟩ := exists_isSlowSchedule_unit unitModel
  refine ⟨unitModel, S, (), fun _ ↦ Measure.dirac (), 0, le_rfl, hasContinuousDivergences_unit _,
    hS, pairZero_mem, fun _ ↦ inferInstance, isPriorEvidence_zero _, fun T hT ↦
    ⟨⟨0, by rw [hr]; exact mem_goodStacks_two _ _ _ _ _⟩, fun _ ↦ initialPulls T,
      fun _ ↦ ⟨le_rfl, S.initialPulls_le T (by exact_mod_cast hT)⟩, fun ϑ hϑ ↦ ?_⟩⟩
  exact (hϑ.1.ne' gap_bestArm).elim

/-- Hypotheses of `one_tolerance` (lem:tolerance), those of its conclusion included. -/
lemma one_tolerance_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (θ : Unit) (g ε : ℝ)
      (ρ : ℕ → SourceSpace Unit → Unit → ℕ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      M.IsSlowSchedule S ∧ θ ∈ M.uniqueOptimal ∧ g ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < ε ∧
      IsSourceStrategy ρ ∧ ∀ T : ℕ,
      (goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)).Nonempty ∧
      (goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)).Nonempty :=
  let ⟨S, hS, hr⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, (), 0, 1, fun _ ↦ constSize 0, le_rfl, hasContinuousDivergences_unit _, hS,
    pairZero_mem, by simp, one_pos, fun _ ↦ isSizeRule_constSize 0, fun T ↦ by
      rw [hr]; exact ⟨⟨0, mem_goodStacks_two _ _ _ _ _⟩, ⟨0, mem_goodStacks_two _ _ _ _ _⟩⟩⟩

/-! ### The learner `Anytime Plan-Test-Commit` -/

/-- With one parameter and the radius `2`, the estimate always exists and the test, which has no
alternative to exclude, always succeeds: UCB1 is never played. -/
lemma not_playsUCB_unitModel {S : Schedule Bool} (hr : ∀ T, S.radius T = 2)
    (e : Fin (Fintype.card Bool) ≃ Bool) (s : Source Unit) (X : Bool → ℕ → ℝ) (u : ℕ) :
    ¬ unitModel.PlaysUCB S e s X u := by
  rintro ⟨n, -, τ, h⟩
  have hB (k : Bool) (hk : k = bestArm (unitModel.target ())) (ϑ : Unit) :
      ϑ ∉ unitModel.suboptimalAt k := fun hϑ ↦ by
    subst hk; exact hϑ.ne' gap_bestArm
  have hE (h : Fin n → Bool × ℝ) (v : ℕ) : unitModel.aptEstimate S s h v = some () := by
    have hD : (unitModel.aptEstimates S s (observedStack h) (countAt h
        (StructuredModel.estimateTime S h v)) v).Nonempty :=
      ⟨(), pairZero_mem, fun k ↦ by rw [hr]; exact cellDist_le_two .., fun j _ ↦ by
        rw [hr]; exact cellDist_le_two ..⟩
    exact dite_eq_left hD
  unfold StructuredModel.aptPhase at h
  simp only [hE] at h
  split_ifs at h with h1 h2 h3 h4
  exact h4 fun ϑ hϑ ↦ (hB _ rfl ϑ hϑ).elim

/-- With the radius `2`, every epoch is safe. -/
lemma isSafeEpoch_unitModel {S : Schedule Bool} (hr : ∀ T, S.radius T = 2) (x' : Unit → ℕ → ℝ)
    (X : Bool → ℕ → ℝ) (u : ℕ) : unitModel.IsSafeEpoch S () x' X u := fun v _ _ ↦ by
  simp only [StructuredModel.IsGoodEpoch, hr]
  exact ⟨mem_goodStacks_two _ _ _ _ _, mem_goodStacks_two _ _ _ _ _⟩

/-- Hypotheses of `short_explorations` (lem:explore). -/
lemma short_explorations_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ M.IsSlowSchedule S :=
  let ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, le_rfl, hasContinuousDivergences_unit _, hS⟩

/-- Hypotheses of `late_explorations` (lem:epochs), those of its conclusion included: UCB1 is not
played in the safe epochs, and all the epochs are safe. -/
lemma late_explorations_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (θ : Unit)
      (ρ : ℕ → SourceSpace Unit → Unit → ℕ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      M.IsSlowSchedule S ∧ IsSourceStrategy ρ ∧ θ ∈ M.uniqueOptimal ∧
      ∀ (e : Fin (Fintype.card Bool) ≃ Bool) (T : ℕ) (ω : SourceSpace Unit) (X : Bool → ℕ → ℝ)
        (u : ℕ), M.IsSafeEpoch S θ ω.2 X u ∧ ¬ M.PlaysUCB S e (sourceData (ρ T) ω) X u :=
  let ⟨S, hS, hr⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, (), fun _ ↦ constSize 0, le_rfl, hasContinuousDivergences_unit _, hS,
    fun _ ↦ isSizeRule_constSize 0, pairZero_mem, fun e _ _ X u ↦
      ⟨isSafeEpoch_unitModel hr _ X u, not_playsUCB_unitModel hr e _ X u⟩⟩

/-- Hypotheses of `close_estimate` (lem:cost), those of its conclusion included, in every epoch:
`θ' = θ` and `v = u`. -/
lemma close_estimate_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (θ : Unit), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ M.IsSlowSchedule S ∧ θ ∈ M.uniqueOptimal ∧
      ∀ (n : Unit → ℕ) (u : ℕ), 1 ≤ u → ∃ v ∈ Set.Icc 1 u, √(S.logEpoch u) ≤ S.logEpoch v ∧
        ∃ θ', M.IsEpochClose S n v θ θ' := by
  obtain ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  refine ⟨unitModel, S, (), le_rfl, hasContinuousDivergences_unit _, hS, pairZero_mem,
    fun n u hu ↦ ⟨u, ⟨hu, le_rfl⟩, ?_, (), ?_⟩⟩
  · have h := S.one_le_logEpoch u
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  · have h : 0 ≤ (S.width (S.epochHorizon u) ^ 3)⁻¹ := by
      have := S.one_le_width _ (S.start_le_epochHorizon u)
      positivity
    exact ⟨fun k ϑ ↦ by simpa using h, fun k ↦ by simpa using h, fun j _ ϑ ↦ by simpa using h⟩

/-- Hypotheses of `sufficient_purchases` (lem:purchases), those of its conclusion included: all the
epochs are safe. -/
lemma sufficient_purchases_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (θ : Unit)
      (ρ : ℕ → SourceSpace Unit → Unit → ℕ), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      M.IsSlowSchedule S ∧ θ ∈ M.uniqueOptimal ∧ IsSourceStrategy ρ ∧
      ∀ (ω : SourceSpace Unit) (X : Bool → ℕ → ℝ) (u : ℕ), M.IsSafeEpoch S θ ω.2 X u :=
  let ⟨S, hS, hr⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, (), fun _ ↦ constSize 0, le_rfl, hasContinuousDivergences_unit _, hS,
    pairZero_mem, fun _ ↦ isSizeRule_constSize 0, fun _ X u ↦ isSafeEpoch_unitModel hr _ X u⟩

/-! ### Goods and purchases -/

/-- Hypotheses of `fractional_bidding` (lem:bidding): one good, `γ = 2` and `β = 1`. -/
lemma fractional_bidding_satisfiable :
    ∃ (d : ℕ) (γ β : ℝ) (q : Fin d → Fin d → ℝ), 1 ≤ d ∧ 1 < γ ∧ 0 < β ∧ (∀ k a, 0 ≤ q k a) ∧
      (∀ k, Monotone (q k)) ∧ (∀ a, 1 ≤ ∑ k ∈ Finset.Ici a, q k a) ∧
      ∀ a : Fin d, ∑ k : Fin d, γ ^ ((k : ℕ) + 1) * q k a ≤ β * γ ^ ((a : ℕ) + 1) :=
  ⟨1, 2, 1, fun _ _ ↦ 1, le_rfl, one_lt_two, one_pos, fun _ _ ↦ zero_le_one,
    fun _ ↦ monotone_const, fun a ↦ by
      rw [Finset.sum_const, nsmul_one]
      exact_mod_cast Finset.card_pos.2 ⟨a, Finset.mem_Ici.2 le_rfl⟩,
    fun a ↦ by simp [Subsingleton.elim a 0]⟩

/-- `goods_values` (lem:goods and thm:price (iii)) has no hypothesis but `d ≥ 1`. -/
lemma goods_values_satisfiable : ∃ d : ℕ, 1 ≤ d := ⟨1, le_rfl⟩

/-- Hypotheses of `monotone_purchases` (lem:paths): two goods, all the horizons, and the points of
cost at least `u`, which change with `u`. -/
lemma monotone_purchases_satisfiable :
    ∃ (d : ℕ) (δ : Fin d → ℝ) (J : Set ℕ) (S : ℕ → Set (Fin d → ℝ)), 1 ≤ d ∧ (∀ k, 0 < δ k) ∧
      J.OrdConnected ∧ J.Nonempty ∧ (∀ u ∈ J, (S u).Nonempty) ∧ (∀ u ∈ J, IsClosed (S u)) ∧
      (∀ u ∈ J, Convex ℝ (S u)) ∧ (∀ u ∈ J, S u ⊆ Set.Ici 0) ∧ AntitoneOn S J ∧
      ∀ u ∈ J, S u + Set.Ici 0 ⊆ S u := by
  refine ⟨2, fun _ ↦ 1, Set.univ, fun u ↦ Set.Ici fun _ ↦ (u : ℝ), one_le_two, fun _ ↦ one_pos,
    Set.ordConnected_univ, Set.univ_nonempty, fun u _ ↦ ⟨_, Set.self_mem_Ici⟩,
    fun u _ ↦ isClosed_Ici, fun u _ ↦ convex_Ici _, fun u _ ↦ Set.Ici_subset_Ici.2 fun _ ↦ ?_,
    fun u _ v _ huv ↦ Set.Ici_subset_Ici.2 fun _ ↦ ?_, fun u _ ↦ ?_⟩
  · simp
  · simpa using huv
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_Ici.2 (le_add_of_le_of_nonneg (Set.mem_Ici.1 hx) (Set.mem_Ici.1 hy))

/-! ### Consistent anytime learners -/

/-- The learner that ignores its prior data and plays KL-UCB is an anytime learner, consistent for
all the source data. For two arms and one stack per arm this is
`Incognita.P016.klucbLearner_isConsistentUnder`. -/
lemma isConsistentLearner_klucb {Θ α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace ι]
    (hK : 2 ≤ Fintype.card α) (M : StructuredModel Θ α ι) (ρ : ℕ → SourceSpace ι → ι → ℕ) :
    M.IsConsistentLearner (M.sourcePrior ρ)
      fun _ ↦ PriorDataAlgorithm.ofAlgorithm (Source ι) LMLExplore.Bandits.klucb := by
  rw [StructuredModel.isConsistentLearner_sourcePrior_iff]
  rintro _ _ ⟨θ, hθ⟩ k hk c hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hθ
  refine (P008.ofAlgorithm_isConsistentOn_unitBandits hK Relations.isConsistentOnUnit_klucb
    (M.target θ) (M.target θ) ⟨M.target_mem θ, M.target_mem θ⟩ (fun _ ↦ constSize 0)
    (fun _ ↦ isSizeRule_constSize 0) k ((lt_bestMean_iff _ k).1 hk) c hc).congr fun T ↦ ?_
  have h (s : Source ι) : (PriorDataAlgorithm.ofAlgorithm (Source ι)
      LMLExplore.Bandits.klucb).onlineKernel (M.target θ) T = Kernel.const _ (onlineKernel
        (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) (M.target θ) T (0 : Source α)) :=
    Kernel.ext fun z ↦ PriorDataAlgorithm.onlineKernel_ofAlgorithm _ _ T z _
  have h' : onlineKernel (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) (M.target θ) T =
      Kernel.const _ (onlineKernel (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb)
        (M.target θ) T (0 : Source α)) :=
    Kernel.ext fun s ↦ (PriorDataAlgorithm.onlineKernel_ofAlgorithm _ _ T s s).symm.trans
      (PriorDataAlgorithm.onlineKernel_ofAlgorithm _ _ T s _)
  congr 1
  rw [gameMeasure, h', sourceGame, priorGame, h 0, Measure.compProd_const, Measure.compProd_const,
    integral_fun_snd fun h : Fin T → α × ℝ ↦ (onlineCount k h : ℝ),
    integral_fun_snd fun h : Fin T → α × ℝ ↦ (onlineCount k h : ℝ)]
  simp

/-- Hypotheses of `generic_lower` (thm:generic): the sizes `0` and `c = 0`. -/
lemma generic_lower_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (n : ℕ → Bool → ℕ) (c : Bool → ℝ≥0)
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧
      (∀ j, Tendsto (fun T : ℕ ↦ (n T j : ℝ) / Real.log T) atTop (𝓝 (c j))) ∧
      M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π ∧
      M.uniqueOptimal.Nonempty :=
  ⟨pairModel, 0, 0, _, le_rfl, pairModel_continuous, fun _ ↦ by simp,
    isConsistentLearner_klucb le_rfl _ _, pairZero, pairZero_mem⟩

/-- `no_uniform_learner` (prop:frontier) has no hypothesis. The learners of its claim (ii) exist in
every model with two arms and no source. -/
lemma no_uniform_learner_satisfiable (M : StructuredModel (Bool → TwoPoints) Bool Empty) :
    ∃ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π :=
  ⟨_, isConsistentLearner_klucb le_rfl _ _⟩

/-- Hypotheses of `price_upper` (thm:price (i)), those of its conclusion included. -/
lemma price_upper_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (ρ : ℕ → SourceSpace Bool → Bool → ℕ),
      2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ IsSourceStrategy ρ ∧
      M.uniqueOptimal.Nonempty :=
  ⟨pairModel, noSamples, le_rfl, pairModel_continuous, isSourceStrategy_noSamples, pairZero,
    pairZero_mem⟩

/-- Hypotheses of `price_lower` (thm:price (ii)): two arms and `β = 1/2`. The learners of its
conclusion exist in every model (`isConsistentLearner_klucb`). -/
lemma price_lower_satisfiable :
    ∃ β : ℝ≥0∞, 2 ≤ Fintype.card Bool ∧ 0 < β ∧ β < priceOfGoods (Fintype.card Bool - 1) :=
  ⟨2⁻¹, le_rfl, by simp, ENNReal.one_half_lt_one.trans_le (one_le_priceOfGoods _)⟩

/-- Hypotheses of `three_scenarios` (prop:three): the sizes of the statement, and KL-UCB. -/
lemma three_scenarios_satisfiable :
    ∃ (r : Fin 3 → ℝ) (n : ℕ → ℕ) (π : PriorDataAlgorithm (Source (Fin 1)) (Fin 3)),
      (∀ k, r k =
        gap (threeScenarioModel.target 0) k / (threeScenarioModel.targetKL k 0 1).toReal) ∧
      (∀ T < 2 ^ 4 ^ 1, n T = 0) ∧
      (∀ i ≥ 1, ∀ T, 2 ^ 4 ^ i ≤ T → T < 2 ^ 4 ^ (i + 1) →
        n T = ⌈Real.log (2 ^ 4 ^ i) / (threeScenarioModel.sourceKL 0 0 2).toReal⌉₊) ∧
      threeScenarioModel.IsConsistentLearner
        (threeScenarioModel.sourcePrior fun T ↦ constSize fun _ ↦ n T) fun _ ↦ π := by
  refine ⟨_, fun T ↦ if T < 2 ^ 4 ^ 1 then 0 else ⌈Real.log (2 ^ 4 ^ (Nat.log 4 (Nat.log 2 T))) /
      (threeScenarioModel.sourceKL 0 0 2).toReal⌉₊, _, fun _ ↦ rfl, fun T hT ↦ ite_eq_left hT,
    fun i hi T h1 h2 ↦ ?_, isConsistentLearner_klucb (by simp) _ _⟩
  have hT : ¬ T < 2 ^ 4 ^ 1 := not_lt.2 ((Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right (by norm_num) hi)).trans h1)
  have h0 : T ≠ 0 := by rintro rfl; exact hT (by norm_num)
  have h3 : Nat.log 4 (Nat.log 2 T) = i := Nat.log_eq_of_pow_le_of_lt_pow
    (Nat.le_log_of_pow_le one_lt_two h1) (Nat.log_lt_of_lt_pow h0 h2)
  simp only [hT, ite_false, h3]

/-! ### Finite classes, constant parameters and the corollaries -/

/-- Hypotheses of `finite_upper` (thm:finite (ii)), those of its conclusion included, with trivial
prior data. That the evidence is a prior evidence for all prior data is
`isPriorEvidence_mixtureEvidence`. -/
lemma finite_upper_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (S : Schedule Bool) (P : ℕ → Unit → Measure Unit)
      (θ : Unit), Finite Unit ∧ 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      M.IsSlowSchedule S ∧ (∀ T ϑ, IsProbabilityMeasure (P T ϑ)) ∧ θ ∈ M.uniqueOptimal :=
  let ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, S, fun _ _ ↦ Measure.dirac (), (), inferInstance, le_rfl,
    hasContinuousDivergences_unit _, hS, fun _ _ ↦ inferInstance, pairZero_mem⟩

/-- `literal_failure` (prop:literal) has no hypothesis but `c > 0`: that the continuous versions of
the densities exist is one of its claims, and the slow schedules exist by lem:schedule. -/
lemma literal_failure_satisfiable : ∃ c : ℝ, 0 < c := ⟨1, one_pos⟩

/-- Hypotheses of `fixed_parameters` (prop:fixed), those of its claim (ii) included, at a parameter
that has an alternative: as `Θ` is finite, `κ₀ > 0`, and every large `w` satisfies them. -/
lemma fixed_parameters_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (p q : (Bool → TwoPoints) → Bool → I)
      (w r : ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (θ : Bool → TwoPoints) (κ₀ : ℝ≥0∞),
      2 ≤ Fintype.card Bool ∧ (∀ θ k, (p θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ θ j, (q θ j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ M = bernoulliSourceModel p q ∧ 1 ≤ w ∧ 0 < r ∧
      IsSourceStrategy ρ ∧ θ ∈ M.uniqueOptimal ∧ (M.alternatives θ).Nonempty ∧
      κ₀ = sInf {κ | 0 < κ ∧ ∃ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
        κ = M.targetKL (bestArm (M.target θ)) θ ϑ ∨ ∃ j, κ = M.sourceKL j θ ϑ} ∧
      ENNReal.ofReal (1 + w ^ (-(1 / 2) : ℝ)) < ENNReal.ofReal w * κ₀ ∧
      (1 + w ^ (-(1 / 2) : ℝ)) * (M.valueBound θ / BatchedBandits.minGap (M.target θ)) < w := by
  have hI (θ : Bool → TwoPoints) (k : Bool) : (pairPoint θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(pairMean_mem θ k).1, show (pairPoint θ k : ℝ) = pairMean θ k from rfl],
      by linarith [(pairMean_mem θ k).2, show (pairPoint θ k : ℝ) = pairMean θ k from rfl]⟩
  set A : Set ℝ≥0∞ := {κ | 0 < κ ∧
    ∃ ϑ ∈ pairModel.suboptimalAt (bestArm (pairModel.target pairZero)),
      κ = pairModel.targetKL (bestArm (pairModel.target pairZero)) pairZero ϑ ∨
        ∃ j, κ = pairModel.sourceKL j pairZero ϑ} with hA
  have hfin : A.Finite := by
    refine ((Set.finite_range fun ϑ ↦ pairModel.targetKL (bestArm (pairModel.target pairZero))
      pairZero ϑ).union (Set.finite_range fun x : Bool × (Bool → TwoPoints) ↦
        pairModel.sourceKL x.1 pairZero x.2)).subset ?_
    rintro κ ⟨-, ϑ, -, rfl | ⟨j, rfl⟩⟩
    exacts [Or.inl ⟨ϑ, rfl⟩, Or.inr ⟨(j, ϑ), rfl⟩]
  have hκ : sInf A ≠ 0 := by
    rcases A.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (h.csInf_mem hfin).1.ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hκ (ENNReal.ofReal_ne_top (r := 2))
  set b : ℝ := pairModel.valueBound pairZero /
    BatchedBandits.minGap (pairModel.target pairZero) with hb
  have hw : 1 ≤ 1 + n + 2 * |b| := by
    linarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) n]
  refine ⟨pairModel, pairPoint, pairPoint, 1 + n + 2 * |b|, 1, noSamples, pairZero, sInf A, le_rfl,
    hI, hI, rfl, hw, one_pos, isSourceStrategy_noSamples, pairZero_mem, ⟨pairOne, pairOne_mem⟩,
    rfl, ?_, ?_⟩
  · have h1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    refine (ENNReal.ofReal_le_ofReal (by linarith : _ ≤ (2 : ℝ))).trans_lt (hn.trans_le ?_)
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg b])
  · have h1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    have h0 : 0 ≤ (1 + n + 2 * |b|) ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith [le_abs_self b, abs_nonneg b, Nat.cast_nonneg (α := ℝ) n]

/-- Hypotheses of `no_prior_data` (cor:noprior), those of its conclusion included: the arms of
`unitModel`, without sources. -/
lemma no_prior_data_satisfiable :
    ∃ (M : StructuredModel Unit Bool Empty) (θ : Unit) (π : ℕ → PriorDataAlgorithm (Source Empty)
      Bool) (S : Schedule Bool), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧
      θ ∈ M.uniqueOptimal ∧ M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π ∧
      M.IsSlowSchedule S ∧ M.IsRegular θ := by
  let M : StructuredModel Unit Bool Empty :=
    bernoulliSourceModel (fun _ ↦ pairPoint pairZero) fun _ j ↦ j.elim
  obtain ⟨S, hS⟩ := exists_isSlowSchedule_subsingleton M
  refine ⟨M, (), _, S, le_rfl, ⟨fun k θ ϑ ↦ by simp [StructuredModel.targetKL], fun j ↦ j.elim,
    fun _ ↦ continuous_of_discreteTopology, fun j ↦ j.elim⟩, pairZero_mem,
    isConsistentLearner_klucb le_rfl M _, hS, pairZero_mem, fun c ↦ ?_⟩
  simp only [StructuredModel.value, StructuredModel.closedValue, StructuredModel.alternatives,
    StructuredModel.closedAlternatives, (isClosed_discrete _).closure_eq]

/-- Hypotheses of `source_budget` (cor:budget), those of its conclusion included: the budget
`b = 1`, and the sizes `0`. -/
lemma source_budget_satisfiable :
    ∃ (M : StructuredModel Unit Bool Unit) (θ : Unit) (b : Unit → ℝ≥0)
      (ρ : ℕ → SourceSpace Unit → Unit → ℕ) (π : ℕ → PriorDataAlgorithm (Source Unit) Bool)
      (S : Schedule Bool), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsRegular θ ∧
      IsSourceStrategy ρ ∧ (∀ j, ∀ T : ℕ, 2 ≤ T →
        ∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure (M.source θ)) ≤
          ENNReal.ofReal (b j * Real.log T)) ∧
      M.IsConsistentLearner (M.sourcePrior ρ) π ∧ M.IsSlowSchedule S :=
  let ⟨S, hS, _⟩ := exists_isSlowSchedule_unit unitModel
  ⟨unitModel, (), 1, fun _ ↦ constSize 0, _, S, le_rfl, hasContinuousDivergences_unit _,
    unitModel_isRegular, fun _ ↦ isSizeRule_constSize 0, fun _ _ _ ↦ by simp [constSize],
    isConsistentLearner_klucb le_rfl _ _, hS⟩

/-! ### The claims of the text that follows the results -/

/-- `pairZero` is regular, since the parameters of `pairModel` are finitely many. -/
lemma pairModel_isRegular : pairModel.IsRegular pairZero :=
  (regular_of_dense le_rfl pairModel_continuous pairZero_mem).2.2 inferInstance

/-- Hypotheses of `expected_regret` (the paragraph "In expectation" after thm:main), those of its
conclusion included: `pairModel` at `pairZero`, which has an alternative, with one sample of each
source. -/
lemma expected_regret_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (θ : Bool → TwoPoints)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool)
      (S : Schedule Bool), 2 ≤ Fintype.card Bool ∧ M.HasContinuousDivergences ∧ M.IsRegular θ ∧
      (M.alternatives θ).Nonempty ∧ IsSourceStrategy ρ ∧
      M.IsConsistentLearner (M.sourcePrior ρ) π ∧ M.IsSlowSchedule S :=
  let ⟨S, hS⟩ := slow_schedule le_rfl pairModel_continuous
  ⟨pairModel, pairZero, fun _ ↦ constSize 1, _, S, le_rfl, pairModel_continuous,
    pairModel_isRegular, ⟨_, pairOne_mem⟩, fun _ ↦ isSizeRule_constSize 1,
    isConsistentLearner_klucb le_rfl _ _, hS⟩

/-- Hypotheses of `value_countable` (the sentence on a countable `Θ_1` after thm:almost), those of
its conclusion included: `pairModel`, with one sample of each source. -/
lemma value_countable_satisfiable :
    ∃ (M : StructuredModel (Bool → TwoPoints) Bool Bool) (S : Schedule Bool)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (θ : Bool → TwoPoints), 2 ≤ Fintype.card Bool ∧
      M.HasContinuousDivergences ∧ M.uniqueOptimal.Countable ∧ M.IsSlowSchedule S ∧
      IsSourceStrategy ρ ∧ θ ∈ M.uniqueOptimal ∧ (M.alternatives θ).Nonempty :=
  let ⟨S, hS⟩ := slow_schedule le_rfl pairModel_continuous
  ⟨pairModel, S, fun _ ↦ constSize 1, pairZero, le_rfl, pairModel_continuous, Set.to_countable _,
    hS, fun _ ↦ isSizeRule_constSize 1, pairZero_mem, ⟨_, pairOne_mem⟩⟩

/-- Hypotheses of `pair_price` (Step 4 of the proof of lem:goods): the points `(1, 0)` and `(0, 2)`,
of which neither is below the other. -/
lemma pair_price_satisfiable :
    ∃ (d : ℕ) (p : Fin 2 → Fin d → ℝ), 1 ≤ d ∧ 0 ≤ p ∧ ∑ k, p 0 k ≤ ∑ k, p 1 k ∧ ¬ p 0 ≤ p 1 := by
  refine ⟨2, ![![1, 0], ![0, 2]], one_le_two, fun i k ↦ ?_, by simp, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> simp
  · simpa using (h 0).trans_lt one_pos

end Incognita.P018
