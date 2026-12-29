/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.Witnesses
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
common shift, `shiftParam` has the means `1/4` and `1/2` and the shift `0`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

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

end Incognita.P018
