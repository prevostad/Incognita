/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # Two Bernoulli models with source laws

The structured models of [INC-P018, def:three and prop:shift] (paper
`P018-structured-prior-data`), built from a general constructor for Bernoulli laws.

## Conventions

* The laws are LMLExplore's `bernoulliBandit`. Real means are projected on `[0, 1]`; the lemmas on
  the means show that the projection does nothing for the parameters of the models.
* The arms `1, 2, 3` and the parameters `θ, ϑ_1, ϑ_2` of the three-scenario model are `0, 1, 2`.

## Main definitions

* `bernoulliSourceModel p q`, `threeScenarioModel`, `CommonShiftParam`, `commonShiftModel`.

## Main statements

* `gap_bernoulliSourceModel`; `gap_threeScenarioModel` and
  `zero_mem_uniqueOptimal_threeScenarioModel` (witness: `Θ_1` is not empty);
  `commonShiftModel_target_mean`, `commonShiftModel_source_mean` (known cases).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits

open scoped unitInterval

namespace Incognita.TransferBandits

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Countable α] [Countable ι]
  [MeasurableSingletonClass α] [MeasurableSingletonClass ι]

/-- The structured model with **Bernoulli laws**, of means `p θ k` for the arms and `q θ j` for the
sources. -/
noncomputable def bernoulliSourceModel (p : Θ → α → I) (q : Θ → ι → I) :
    StructuredModel Θ α ι where
  target θ := LMLExplore.Bandits.bernoulliBandit (p θ)
  source θ := LMLExplore.Bandits.bernoulliBandit (q θ)
  target_mem θ := bernoulliBandit_mem_unitBandits (p θ)
  source_mem θ := bernoulliBandit_mem_unitBandits (q θ)

/-- The gaps of a Bernoulli model, when the arm `a` has the largest mean. -/
lemma gap_bernoulliSourceModel (p : Θ → α → I) (q : Θ → ι → I) {θ : Θ} {a : α}
    (ha : ∀ k, p θ k ≤ p θ a) (k : α) :
    gap ((bernoulliSourceModel p q).target θ) k = (p θ a : ℝ) - p θ k := by
  have : Nonempty α := ⟨a⟩
  simp only [gap, bernoulliSourceModel, LMLExplore.Bandits.integral_id_bernoulliBandit]
  congr 1
  exact le_antisymm (ciSup_le fun k ↦ ha k)
    (le_ciSup (f := fun k ↦ (p θ k : ℝ)) ⟨1, by rintro _ ⟨k, rfl⟩; exact (p θ k).property.2⟩ a)

/-! ### Three scenarios -/

/-- The means of the arms in the three-scenario model [INC-P018, def:three]. -/
noncomputable def threeScenarioMean : Fin 3 → Fin 3 → ℝ :=
  ![![0.6, 0.4, 0.3], ![0.6, 0.9, 0.85], ![0.6, 0.4, 0.7]]

/-- The **three-scenario model** [INC-P018, def:three]: three arms, one source and three parameters
`θ = 0`, `ϑ_1 = 1` and `ϑ_2 = 2`; the source has the means `0.5`, `0.5` and `0.8`. -/
noncomputable def threeScenarioModel : StructuredModel (Fin 3) (Fin 3) (Fin 1) :=
  bernoulliSourceModel (fun θ k ↦ Set.projIcc 0 1 zero_le_one (threeScenarioMean θ k))
    fun θ _ ↦ Set.projIcc 0 1 zero_le_one ((![0.5, 0.5, 0.8] : Fin 3 → ℝ) θ)

lemma coe_projIcc_threeScenarioMean (θ k : Fin 3) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (threeScenarioMean θ k) : ℝ) = threeScenarioMean θ k := by
  rw [Set.projIcc_of_mem]
  fin_cases θ <;> fin_cases k <;> norm_num [threeScenarioMean]

/-- Under `θ` the arm `1` (here `0`) is the best, and the gaps are `0`, `0.2` and `0.3`. -/
lemma gap_threeScenarioModel (k : Fin 3) :
    gap (threeScenarioModel.target 0) k = 0.6 - threeScenarioMean 0 k := by
  rw [threeScenarioModel, gap_bernoulliSourceModel (a := 0), coe_projIcc_threeScenarioMean,
    coe_projIcc_threeScenarioMean]
  · simp [threeScenarioMean]
  · intro k
    rw [← Subtype.coe_le_coe, coe_projIcc_threeScenarioMean, coe_projIcc_threeScenarioMean]
    fin_cases k <;> norm_num [threeScenarioMean]

/-- Witness: the parameter `θ` has a single optimal arm. -/
lemma zero_mem_uniqueOptimal_threeScenarioModel :
    (0 : Fin 3) ∈ threeScenarioModel.uniqueOptimal := by
  intro k hk
  have h := gap_bestArm (ν := threeScenarioModel.target 0)
  rw [gap_threeScenarioModel] at h ⊢
  generalize bestArm (threeScenarioModel.target 0) = a at h hk
  revert h hk
  fin_cases a <;> fin_cases k <;> norm_num [threeScenarioMean]

/-! ### A common shift -/

/-- The parameters `(μ, b)` of the common-shift model [INC-P018, sec:shift]: the means `μ_k` of the
arms and the shift `b`, with `μ_k` and `μ_k + b` in `[μlow, 1 - μlow]` and `|b| ≤ bmax`. -/
abbrev CommonShiftParam (α : Type*) (μlow bmax : ℝ) : Type _ :=
  {θ : (α → ℝ) × ℝ // (∀ k, θ.1 k ∈ Set.Icc μlow (1 - μlow)) ∧ θ.2 ∈ Set.Icc (-bmax) bmax ∧
    ∀ k, θ.1 k + θ.2 ∈ Set.Icc μlow (1 - μlow)}

/-- The **common-shift model** [INC-P018, prop:shift]: the arm `k` has the law `Ber(μ_k)`, and the
source of the arm `k ∈ J` has the law `Ber(μ_k + b)`, with the same unknown error `b` for all. -/
noncomputable def commonShiftModel (J : Set α) (μlow bmax : ℝ) :
    StructuredModel (CommonShiftParam α μlow bmax) α J :=
  bernoulliSourceModel (fun θ k ↦ Set.projIcc 0 1 zero_le_one (θ.val.1 k))
    fun θ j ↦ Set.projIcc 0 1 zero_le_one (θ.val.1 j + θ.val.2)

/-- Known case: the arm `k` has the mean `μ_k`. -/
lemma commonShiftModel_target_mean (J : Set α) {μlow bmax : ℝ} (hμ : 0 ≤ μlow)
    (θ : CommonShiftParam α μlow bmax) (k : α) :
    ((commonShiftModel J μlow bmax).target θ k)[id] = θ.val.1 k := by
  have h := θ.property.1 k
  simp only [commonShiftModel, bernoulliSourceModel,
    LMLExplore.Bandits.integral_id_bernoulliBandit]
  rw [Set.projIcc_of_mem _ ⟨hμ.trans h.1, by linarith [h.2]⟩]

/-- Known case: the source of the arm `j` has the mean `μ_j + b`. -/
lemma commonShiftModel_source_mean (J : Set α) {μlow bmax : ℝ} (hμ : 0 ≤ μlow)
    (θ : CommonShiftParam α μlow bmax) (j : J) :
    ((commonShiftModel J μlow bmax).source θ j)[id] = θ.val.1 j + θ.val.2 := by
  have h := θ.property.2.2 j
  simp only [commonShiftModel, bernoulliSourceModel,
    LMLExplore.Bandits.integral_id_bernoulliBandit]
  rw [Set.projIcc_of_mem _ ⟨hμ.trans h.1, by linarith [h.2]⟩]

end Incognita.TransferBandits
