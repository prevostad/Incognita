/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Witnesses
public import Incognita.P008.Classes
public import Incognita.P013.DistanceLSC
public import Incognita.TransferBandits.UnitRelations
public import Incognita.TransferBandits.UnitTvDual

/-! # Joint satisfiability of the hypotheses of the frozen statements of P013

For each frozen statement `Incognita.Statements.P013.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4). For the statements
about an arm, the instance is `ν_a = ν'_a = Ber(0)` (the Dirac mass at `0`), `μ⋆ = 1/2`, `L_a = 1`
and the mean gap; the projection `Q⋆_a` is then `Ber(1/2)`, with
`𝒦_inf(ν_a, μ⋆) = kl(0, 1/2) = log 2` (LMLExplore's `kInfUpper_unitIntervalLaws_bernoulliMeasure`).
For the lower bound, the learner is the source-ignoring KL-UCB of LMLExplore, as for [INC-P002]; the
i.i.d. sequences are those of `Incognita.P002.iid_satisfiable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.P013

/-- The law `Ber(0)`. -/
noncomputable abbrev lawZero : ProbabilityMeasure ℝ := ⟨Ber((1 : ℝ), 0, (0 : I)), inferInstance⟩

/-- The law `Ber(1/2)`. -/
noncomputable abbrev lawHalf : ProbabilityMeasure ℝ :=
  ⟨Ber((1 : ℝ), 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)), inferInstance⟩

lemma lawZero_mem : lawZero ∈ unitIntervalLaws := bernoulliMeasure_mem_unitIntervalLaws _

lemma lawHalf_mem : lawHalf ∈ unitIntervalLaws := bernoulliMeasure_mem_unitIntervalLaws _

lemma mean_lawZero : (lawZero : Measure ℝ)[id] = 0 :=
  TauCeti.Probability.integral_id_bernoulliMeasure 0

lemma mean_lawHalf : (lawHalf : Measure ℝ)[id] = 1 / 2 :=
  TauCeti.Probability.integral_id_bernoulliMeasure _

lemma mean_lawZero_lt : (lawZero : Measure ℝ)[id] < 1 / 2 := by
  rw [mean_lawZero]; norm_num

lemma klDiv_lawZero_lawHalf :
    klDiv (lawZero : Measure ℝ) lawHalf = ENNReal.ofReal (Real.log 2) := by
  refine (klDiv_bernoulliMeasure one_ne_zero _ _).trans ?_
  rw [Set.Icc.coe_zero, klBer_zero_left (by norm_num), ← Real.log_inv]
  norm_num

/-- `Ber(1/2)` is the projection of `Ber(0)` on the laws of mean at least `1/2`. -/
lemma klDiv_lawZero_lawHalf_eq_kInfUpper :
    klDiv (lawZero : Measure ℝ) lawHalf = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) lawZero (1 / 2) :=
  (klDiv_bernoulliMeasure one_ne_zero _ _).trans
    (kInfUpper_unitIntervalLaws_bernoulliMeasure (p := 0) (by norm_num) (by norm_num)).symm

lemma unitMeanClass_mem : unitMeanClass ∈ unitDistanceClasses := by simp [unitDistanceClasses]

/-- The hypotheses common to the statements about an arm with `μ_a < μ⋆ < 1`. -/
lemma arm_hypotheses :
    unitMeanClass ∈ unitDistanceClasses ∧ (0 : ℝ) < 1 ∧ lawZero ∈ unitIntervalLaws ∧
      (lawZero : Measure ℝ)[id] < 1 / 2 ∧ (1 / 2 : ℝ) < 1 :=
  ⟨unitMeanClass_mem, one_pos, lawZero_mem, mean_lawZero_lt, by norm_num⟩

/-! ### The rounding -/

/-- Hypotheses of `hat_functions` (lem:hat), those on `x`, `i`, `f`, `θ` and `P` included. -/
lemma hat_functions_satisfiable :
    ∃ (M i : ℕ) (x θ : ℝ) (f : ℝ → ℝ) (P : ProbabilityMeasure ℝ), 1 ≤ M ∧ i < M ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧ Measurable f ∧
      (∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) ∧ P ∈ unitIntervalLaws :=
  ⟨1, 0, 0, 0, fun _ ↦ 0, lawZero, le_rfl, one_pos, by simp, by simp, measurable_const,
    ⟨0, by simp⟩, lawZero_mem⟩

/-- Hypotheses of `rounding` (lem:rounding), those on `M`, `M'`, `x` and `𝓕` included. -/
lemma rounding_satisfiable :
    ∃ (P Q : ProbabilityMeasure ℝ) (M M' : ℕ) (x : ℝ) (𝓕 : Set (ℝ → ℝ)), P ∈ unitIntervalLaws ∧
      Q ∈ unitIntervalLaws ∧ 1 ≤ M ∧ 1 ≤ M' ∧ M ∣ M' ∧ x ∈ Set.Icc (0 : ℝ) 1 ∧
      𝓕 ∈ unitDistanceClasses :=
  ⟨lawZero, lawHalf, 1, 2, 0, unitMeanClass, lawZero_mem, lawHalf_mem, le_rfl, one_le_two,
    one_dvd 2, by simp, unitMeanClass_mem⟩

/-- Hypotheses of `unrounding` (lem:unround). -/
lemma unrounding_satisfiable :
    ∃ (M : ℕ) (P q : ProbabilityMeasure ℝ), 1 ≤ M ∧ P ∈ unitIntervalLaws ∧
      (q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 ∧ klDiv (roundLaw M (P : Measure ℝ)) q < ∞ := by
  have := isProbabilityMeasure_roundLaw 1 (lawZero : Measure ℝ)
  refine ⟨1, lawZero, ⟨roundLaw 1 lawZero, this⟩, le_rfl, lawZero_mem,
    roundLaw_compl_unitGrid 1 _, ?_⟩
  exact (klDiv_self _).trans_lt ENNReal.zero_lt_top

/-! ### Distances, projection and programme on `[0, 1]` -/

/-- Hypotheses of `distance_lsc` (lem:lsc-d). -/
lemma distance_lsc_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (Pn Qn : ℕ → ProbabilityMeasure ℝ) (P Q : ProbabilityMeasure ℝ),
      𝓕 ∈ unitDistanceClasses ∧ (∀ n, Pn n ∈ unitIntervalLaws) ∧ (∀ n, Qn n ∈ unitIntervalLaws) ∧
      P ∈ unitIntervalLaws ∧ Q ∈ unitIntervalLaws ∧ Tendsto Pn atTop (𝓝 P) ∧
      Tendsto Qn atTop (𝓝 Q) :=
  ⟨unitMeanClass, fun _ ↦ lawZero, fun _ ↦ lawHalf, lawZero, lawHalf, unitMeanClass_mem,
    fun _ ↦ lawZero_mem, fun _ ↦ lawHalf_mem, lawZero_mem, lawHalf_mem, tendsto_const_nhds,
    tendsto_const_nhds⟩

/-- Hypotheses of `projection` (lem:projection). -/
lemma projection_satisfiable :
    ∃ (P : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞), P ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧ K = kInfUpper ProbabilityMeasure.toMeasure
        unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ :=
  ⟨lawZero, 1 / 2, _, lawZero_mem, mean_lawZero_lt, by norm_num, rfl⟩

/-- Hypotheses of `programme_lsc` (lem:lsc-unit), those of its neighbourhoods included (a level
`ℓ < 𝒦_inf(r₀, μ₀) = Ψ_1(r₀, r₀, 0, μ₀)`). -/
lemma programme_lsc_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l x : ℝ) (r₀ : ProbabilityMeasure ℝ) (μ₀ : ℝ) (ℓ : ℝ≥0∞),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ 0 ≤ x ∧ r₀ ∈ unitIntervalLaws ∧
      ℓ < unitProgramme 𝓕 l r₀ r₀ μ₀ x 0 ∧
      ℓ < kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) r₀ μ₀ := by
  have h : 0 < kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) lawZero (1 / 2) := by
    rw [← klDiv_lawZero_lawHalf_eq_kInfUpper, klDiv_lawZero_lawHalf]
    exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)
  refine ⟨unitMeanClass, 1, 1, lawZero, 1 / 2, 0, unitMeanClass_mem, one_pos, zero_le_one,
    lawZero_mem, ?_, h⟩
  rwa [unitProgramme_zero_right _ zero_le_one one_pos, ENNReal.ofReal_one, one_mul]

/-- Hypotheses of `programme_shape` (lem:D-limit). -/
lemma programme_shape_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ c : ℝ), 𝓕 ∈ unitDistanceClasses ∧
      0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ ≤ 1 ∧
      0 ≤ c :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, 0, h1, h2, h3, h3, h4, h5.le, le_rfl⟩

/-- Hypotheses of `programme_growth` (lem:growth): the pair `(Ber(1/2), Ber(1/2))` makes the
programme finite. -/
lemma programme_growth_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ c x : ℝ),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ ≤ 1 ∧ 0 ≤ c ∧
      (∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞) ∧ unitDriftConstant 𝓕 l P P' μ c < x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  refine ⟨_, _, _, lawZero, _, 1, _, h1, h2, h3, h3, h4, h5.le, zero_le_one, fun x _ ↦ ?_,
    lt_add_one _⟩
  refine (iInf₂_le (lawHalf, lawHalf)
    ⟨lawHalf_mem, lawHalf_mem, mean_lawHalf.ge,
      (unitIpm_self _ _).trans_le zero_le_one⟩).trans_lt ?_
  rw [klDiv_lawZero_lawHalf]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-! ### The constant on `[0, 1]` -/

/-- Hypotheses of `constant_continuous` (lem:D-cont). -/
lemma constant_continuous_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ), 𝓕 ∈ unitDistanceClasses ∧
      0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ < 1 :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, h1, h2, h3, h3, h4, h5⟩

/-- Hypotheses of `gain_criterion` (prop:gain (a)): `Q⋆_a = Ber(1/2)`. -/
lemma gain_criterion_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞)
      (Q : ProbabilityMeasure ℝ), 𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧
      P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧
      K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧
      Q ∈ unitIntervalLaws ∧ μ ≤ (Q : Measure ℝ)[id] ∧ klDiv (P : Measure ℝ) Q = K :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, _, lawHalf, h1, h2, h3, h3, h4, h5, rfl, lawHalf_mem, mean_lawHalf.ge,
    klDiv_lawZero_lawHalf_eq_kInfUpper⟩

/-- Hypotheses of `gain_many_samples` (prop:gain (b)). -/
lemma gain_many_samples_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (Kinfty : ℝ≥0∞),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧ Kinfty = kInfUpper ProbabilityMeasure.toMeasure
        {Q ∈ unitIntervalLaws | unitIpm 𝓕 Q P' ≤ l} (fun Q ↦ (Q : Measure ℝ)[id]) P μ :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, _, h1, h2, h3, h3, h4, h5, rfl⟩

/-- Hypotheses of `gain_mean_comparison` (prop:gain (c)), the one of its last claim included
(`L_a = 1/4 < |μ⋆ - μ'_a| = 1/2`). -/
lemma gain_mean_comparison_satisfiable :
    ∃ (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞) (Q : ProbabilityMeasure ℝ),
      0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧
      K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧
      Q ∈ unitIntervalLaws ∧ μ ≤ (Q : Measure ℝ)[id] ∧ klDiv (P : Measure ℝ) Q = K ∧
      l < |μ - (P' : Measure ℝ)[id]| :=
  ⟨1 / 4, lawZero, lawZero, 1 / 2, _, lawHalf, by norm_num, lawZero_mem, lawZero_mem,
    mean_lawZero_lt, by norm_num, rfl, lawHalf_mem, mean_lawHalf.ge,
    klDiv_lawZero_lawHalf_eq_kInfUpper, by rw [mean_lawZero]; norm_num [abs_of_pos]⟩

/-! ### The constants on the grid -/

/-- Hypotheses of `programme_order` (lem:J-order). -/
lemma programme_order_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ x c : ℝ) (M M' : ℕ),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ c ∧ 1 ≤ M ∧ 1 ≤ M' ∧ M ∣ M' :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, 1, 1, 1, 2, h1, h2, h3, h3, h4, h5.le, zero_le_one, zero_le_one, le_rfl,
    one_le_two, one_dvd 2⟩

/-- Hypotheses of `programme_limit` (lem:J-limit). -/
lemma programme_limit_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ x c : ℝ),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ c :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, 1, 1, h1, h2, h3, h3, h4, h5.le, zero_le_one, zero_le_one⟩

/-- Hypotheses of `grid_constant_limit` (thm:main (iii)). -/
lemma grid_constant_limit_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ c : ℝ) (K : ℝ≥0∞) (M M' : ℕ),
      𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ ≤ 1 ∧ K = kInfUpper ProbabilityMeasure.toMeasure
        unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧ 0 ≤ c ∧ 1 ≤ M ∧ 1 ≤ M' ∧ M ∣ M' :=
  have ⟨h1, h2, h3, h4, h5⟩ := arm_hypotheses
  ⟨_, _, _, lawZero, _, 1, _, 1, 2, h1, h2, h3, h3, h4, h5.le, rfl, zero_le_one, le_rfl,
    one_le_two, one_dvd 2⟩

/-- Hypotheses of `grid_strict_loss` (lem:strict-loss): `M = 2`, `j = 0`, `x = 1/4`,
`μ₁ = 1/2`. -/
lemma grid_strict_loss_satisfiable :
    ∃ (M j : ℕ) (u v x θ μ₁ : ℝ), j + 2 ≤ M ∧ u = (j : ℝ) / M ∧ v = ((j : ℝ) + 1) / M ∧
      x ∈ Set.Ioo u v ∧ μ₁ ∈ Set.Ico v 1 ∧ θ = (M : ℝ) * x - j :=
  ⟨2, 0, 0, 1 / 2, 1 / 4, _, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl⟩

/-- Hypotheses of `grid_rate` (prop:rate): the mean gap, `g_a = 1` and `M = 32`, so that
`ε_M = 1/4` and `η_M = log (4/3) < log 2 = 𝒦_inf(ν_a, μ⋆)`. -/
lemma grid_rate_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞) (M : ℕ)
      (g ε η c : ℝ), (𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass) ∧ P ∈ unitIntervalLaws ∧
      P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧ unitIpm 𝓕 P P' < l ∧
      K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧
      1 ≤ M ∧ g = l - unitIpm 𝓕 P P' ∧ ε = 1 / (M : ℝ) * (2 / g + (1 + 2 / g) / (1 - μ)) ∧
      η = Real.log (1 / (1 - ε)) ∧ ε < 1 ∧ η < K.toReal ∧ 0 ≤ c := by
  refine ⟨unitMeanClass, 1, lawZero, lawZero, 1 / 2, _, 32, 1, 1 / 4, _, 0, .inr rfl, lawZero_mem,
    lawZero_mem, mean_lawZero_lt, by norm_num, by rw [unitIpm_self]; exact one_pos, rfl,
    by norm_num, by rw [unitIpm_self, sub_zero], by norm_num, rfl, by norm_num, ?_, le_rfl⟩
  rw [← klDiv_lawZero_lawHalf_eq_kInfUpper, klDiv_lawZero_lawHalf,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-! ### The lower bound -/

/-- The instance `nu01` of [INC-P002] (`δ_1` on arm `true`, `δ_0` on arm `false`) has its laws on
`[0, 1]`. -/
lemma nu01_mem_unitBandits : P002.nu01 ∈ unitBandits Bool := by
  refine ⟨P002.nu01_mem.1, fun b ↦ ?_⟩
  rw [Kernel.deterministic_apply]
  exact (ae_dirac_iff measurableSet_Icc).2 (P002.S01_subset _ (Subtype.property _))

/-- Hypotheses of `lower_bound` (prop:lower): the instance `nu01`, the mean gap, `N' = 0` and
KL-UCB, which is consistent on all pairs of instances. -/
lemma lower_bound_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (N' : ℕ → Bool → ℕ) (π : TransferAlgorithm Bool)
      (ν ν' : Kernel Bool ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧
      (∀ k, 0 < L k) ∧ IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π ∧
      (ν, ν') ∈ unitDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞ :=
  ⟨unitMeanClass, fun _ ↦ 1, fun _ _ ↦ 0, TransferAlgorithm.ofAlgorithm Bandits.klucb,
    P002.nu01, P002.nu01, false, P002.card_bool, unitMeanClass_mem, fun _ ↦ one_pos,
    (P008.isConsistentOn_anti (I₁ := unitDriftClass unitMeanClass fun _ : Bool ↦ (1 : ℝ))
      (I₂ := unitBandits Bool ×ˢ unitBandits Bool) (fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
      (P008.ofAlgorithm_isConsistentOn_unitBandits P002.card_bool
        Relations.isConsistentOnUnit_klucb)).isConsistentOnSizes _,
    mem_unitDriftClass_self (fun _ ↦ one_pos) nu01_mem_unitBandits, P002.false_suboptimal,
    P002.limsup_zero_div_log⟩

/-- Hypotheses of `strict_alternatives` (lem:perturb): `Q = Q' = Ber(1/2)`, `s = 1/4`. -/
lemma strict_alternatives_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ)
      (Q Q' : ProbabilityMeasure ℝ) (s t : ℝ) (Qs Qs' : Measure ℝ), 𝓕 ∈ unitDistanceClasses ∧
      P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ unitIpm 𝓕 P P' < l ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧ Q ∈ unitIntervalLaws ∧ Q' ∈ unitIntervalLaws ∧
      μ ≤ (Q : Measure ℝ)[id] ∧ unitIpm 𝓕 Q Q' ≤ l ∧ klDiv (P : Measure ℝ) Q < ∞ ∧
      s ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ t = s * (1 - μ) / 2 ∧
      Qs = ENNReal.ofReal (1 - t - s) • (Q : Measure ℝ) + ENNReal.ofReal t • (P : Measure ℝ) +
        ENNReal.ofReal s • Measure.dirac 1 ∧
      Qs' = ENNReal.ofReal (1 - t - s) • (Q' : Measure ℝ) +
        ENNReal.ofReal t • (P' : Measure ℝ) + ENNReal.ofReal s • Measure.dirac 1 :=
  ⟨unitMeanClass, 1, lawZero, lawZero, 1 / 2, lawHalf, lawHalf, 1 / 4, _, _, _,
    unitMeanClass_mem, lawZero_mem, lawZero_mem, by rw [unitIpm_self]; exact one_pos,
    mean_lawZero_lt, by norm_num, lawHalf_mem, lawHalf_mem, mean_lawHalf.ge,
    by rw [unitIpm_self]; exact zero_le_one,
    by rw [klDiv_lawZero_lawHalf]; exact ENNReal.ofReal_lt_top, by norm_num, rfl, rfl, rfl⟩

/-! ### Total variation: the dual and the splitting criterion -/

/-- Hypotheses of `tv_dual_integrand` (thm:tv-dual (a)): all the data equal to `1`. -/
lemma tv_dual_integrand_satisfiable :
    ∃ x c p p' A v η : ℝ, 0 < x ∧ 0 < c ∧ 0 ≤ p ∧ 0 ≤ p' ∧ 0 ≤ η ∧ 0 ≤ v ∧ 0 ≤ A + η ∧
      0 ≤ A + v :=
  ⟨1, 1, 1, 1, 1, 1, 1, by norm_num⟩

/-- Hypotheses of `tv_dual` (thm:tv-dual (b)). -/
lemma tv_dual_satisfiable :
    ∃ (P P' : ProbabilityMeasure ℝ) (μ l x c : ℝ) (G : ℝ × ℝ × ℝ → EReal),
      P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ μ ∈ Set.Ico (0 : ℝ) 1 ∧
      l ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < x ∧ 0 < c ∧
      G = tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) :=
  ⟨lawZero, lawHalf, 1 / 2, 1 / 2, 1, 1, _, lawZero_mem, lawHalf_mem, by norm_num, by norm_num,
    one_pos, one_pos, rfl⟩

/-- Hypotheses of `tv_max_mean` (lem:tv-max-mean). -/
lemma tv_max_mean_satisfiable :
    ∃ (Q' : ProbabilityMeasure ℝ) (L : ℝ), Q' ∈ unitIntervalLaws ∧ L ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨lawZero, 1 / 2, lawZero_mem, by norm_num⟩

/-- Hypotheses of `splitting_source_exponent` (prop:splitting (a)). -/
lemma splitting_source_exponent_satisfiable :
    ∃ (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (Lam : ℝ≥0∞) (mTV : ℝ),
      l ∈ Set.Ioo (0 : ℝ) 1 ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧
      Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 ∧
      mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
        ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ)) :=
  ⟨1 / 2, lawZero, lawZero, 1 / 2, _, _, by norm_num, lawZero_mem, lawZero_mem, mean_lawZero_lt,
    by norm_num, rfl, rfl⟩

/-- Hypotheses of `splitting_criterion` (prop:splitting (b)): `Q⋆_a = Ber(1/2)`. -/
lemma splitting_criterion_satisfiable :
    ∃ (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞) (Q : ProbabilityMeasure ℝ)
      (Lam : ℝ≥0∞), l ∈ Set.Ioo (0 : ℝ) 1 ∧ P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧
      K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧
      Q ∈ unitIntervalLaws ∧ μ ≤ (Q : Measure ℝ)[id] ∧ klDiv (P : Measure ℝ) Q = K ∧
      Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 :=
  ⟨1 / 2, lawZero, lawZero, 1 / 2, _, lawHalf, _, by norm_num, lawZero_mem, lawZero_mem,
    mean_lawZero_lt, by norm_num, rfl, lawHalf_mem, mean_lawHalf.ge,
    klDiv_lawZero_lawHalf_eq_kInfUpper, rfl⟩

/-- The Dirac mass at a point of `[0, 1]` is a law on `[0, 1]`. -/
lemma diracProba_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : diracProba x ∈ unitIntervalLaws :=
  mem_unitIntervalLaws_iff.2 ((ae_dirac_iff measurableSet_Icc).2 hx)

/-- Hypotheses of `splitting_strict_coupling` (prop:splitting (c)): `ν_a = Ber(0)`,
`ν'_a = δ_{1/2}` and `μ⋆ = L_a = 1/2`. The source law has the mean `μ⋆`, and is at total variation
`1` from `Q⋆_a = Ber(1/2)`. -/
lemma splitting_strict_coupling_satisfiable :
    ∃ (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ) (K : ℝ≥0∞) (Q : ProbabilityMeasure ℝ)
      (Lam : ℝ≥0∞) (mTV : ℝ), l ∈ Set.Ioo (0 : ℝ) 1 ∧ P ∈ unitIntervalLaws ∧
      P' ∈ unitIntervalLaws ∧ (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧
      K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ∧
      Q ∈ unitIntervalLaws ∧ μ ≤ (Q : Measure ℝ)[id] ∧ klDiv (P : Measure ℝ) Q = K ∧
      Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 ∧
      mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
        ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ)) ∧
      l < unitIpm unitTvClass Q P' ∧ μ ≤ mTV := by
  have hd : diracProba (1 / 2 : ℝ) ∈ unitIntervalLaws := diracProba_mem (by norm_num)
  refine ⟨1 / 2, lawZero, diracProba (1 / 2), 1 / 2, _, lawHalf, _, _, by norm_num, lawZero_mem,
    hd, mean_lawZero_lt, by norm_num, rfl, lawHalf_mem, mean_lawHalf.ge,
    klDiv_lawZero_lawHalf_eq_kInfUpper, rfl, rfl, ?_, le_ciInf fun t ↦ ?_⟩
  · -- the test function `y ↦ |2 y - 1|` is `1` on `{0, 1}` and `0` at `1/2`
    have hf : (fun y : ℝ ↦ |2 * y - 1|) ∈ unitTvClass :=
      ⟨by fun_prop, fun y hy ↦ ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩⟩
    have h1 : ∫ y, |2 * y - 1| ∂(lawHalf : Measure ℝ) = 1 := by
      refine (integral_bernoulliMeasure _ _ _ _).trans ?_
      norm_num
    have h2 : ∫ y, |2 * y - 1| ∂(diracProba (1 / 2 : ℝ) : Measure ℝ) = 0 := by
      refine (integral_dirac _ _).trans ?_
      norm_num
    have h := abs_integral_sub_le_unitIpm subset_rfl lawHalf_mem hd hf
    rw [h1, h2] at h
    norm_num at h
    exact lt_of_lt_of_le (by norm_num) h
  · have h : ∫ y, max y (t : ℝ) ∂(diracProba (1 / 2 : ℝ) : Measure ℝ) = max (1 / 2) (t : ℝ) :=
      integral_dirac _ _
    rw [h]
    rcases le_total (1 / 2 : ℝ) t with ht | ht
    · rw [max_eq_right ht]; linarith
    · rw [max_eq_left ht]; linarith [t.property.2]

/-- Hypotheses of `dirac_constant` (prop:dirac), those of its last claim included: `z = 1/4`,
`μ₁ = 1/2` and `L = 1/4 < (μ₁ - z)/(1 - z) = 1/3`. -/
lemma dirac_constant_satisfiable :
    ∃ (i a : Bool) (z μ₁ : ℝ) (L : Bool → ℝ) (ν : Kernel Bool ℝ), Fintype.card Bool = 2 ∧ i ≠ a ∧
      0 < z ∧ z < μ₁ ∧ μ₁ < 1 ∧ (∀ k, 0 < L k) ∧ ν i = Measure.dirac μ₁ ∧
      ν a = Measure.dirac z ∧ μ₁ - z ≤ L a ∧ L a < (μ₁ - z) / (1 - z) :=
  ⟨true, false, 1 / 4, 1 / 2, fun _ ↦ 1 / 4,
    Kernel.deterministic (fun b ↦ if b then 1 / 2 else 1 / 4) (measurable_of_countable _),
    by simp, by simp, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    by simp [Kernel.deterministic_apply], by simp [Kernel.deterministic_apply], by norm_num,
    by norm_num⟩

/-! ### Empty indices -/

/-- Hypotheses of `empty_index` (lem:empty): `δ_0` and `δ_1`, `n = n' = 1`, `δ = 1/8`,
`L = 1/2`. -/
lemma empty_index_satisfiable :
    ∃ (Ph Ph' : ProbabilityMeasure ℝ) (A A' : Finset ℝ) (n n' : ℕ) (δ L : ℝ),
      Ph ∈ unitIntervalLaws ∧ Ph' ∈ unitIntervalLaws ∧ (Ph : Measure ℝ) (↑A : Set ℝ)ᶜ = 0 ∧
      (Ph' : Measure ℝ) (↑A' : Set ℝ)ᶜ = 0 ∧ Disjoint A A' ∧ 1 ≤ n ∧ 1 ≤ n' ∧ 0 < δ ∧
      L ∈ Set.Ioo (0 : ℝ) 1 ∧ δ / n + δ / n' < 1 - L :=
  ⟨diracProba 0, diracProba 1, {0}, {1}, 1, 1, 1 / 8, 1 / 2, diracProba_mem (by simp),
    diracProba_mem (by simp), by simp [diracProba], by simp [diracProba], by simp, le_rfl, le_rfl,
    by norm_num, by norm_num, by norm_num⟩

/-- Hypotheses of `almost_empty_index` (lem:almost-empty): `δ_0` and `δ_1`, `A' = {1}`, `ϑ = 0`,
`n = n' = 1`, `δ = 1/8`, `L = 1/2`. -/
lemma almost_empty_index_satisfiable :
    ∃ (Ph Ph' : ProbabilityMeasure ℝ) (A' : Set ℝ) (ϑ : ℝ) (n n' : ℕ) (δ L : ℝ),
      Ph ∈ unitIntervalLaws ∧ Ph' ∈ unitIntervalLaws ∧ MeasurableSet A' ∧
      A' ⊆ Set.Icc (0 : ℝ) 1 ∧ ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ 1 ≤ n ∧ 1 ≤ n' ∧ 0 < δ ∧
      L ∈ Set.Ioo (0 : ℝ) 1 ∧ (Ph' : Measure ℝ).real A' = 1 ∧ (Ph : Measure ℝ).real A' ≤ ϑ ∧
      ϑ + √(δ / (2 * n)) + δ / n' < 1 - L := by
  refine ⟨diracProba 0, diracProba 1, {1}, 0, 1, 1, 1 / 8, 1 / 2, diracProba_mem (by simp),
    diracProba_mem (by simp), measurableSet_singleton _, by simp, by simp, le_rfl, le_rfl,
    by norm_num, by norm_num, by simp [diracProba, Measure.real],
    by simp [diracProba, Measure.real], ?_⟩
  have h : √((1 / 8 : ℝ) / (2 * (1 : ℕ))) = 1 / 4 := by
    rw [show (1 / 8 : ℝ) / (2 * (1 : ℕ)) = (1 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  norm_num

/-! ### Types on the grid and empirical laws -/

/-- An i.i.d. sequence with values in the grid `S_1 = {0, 1}`. -/
lemma grid_iid_satisfiable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : Measure ℝ) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑(unitGrid 1) : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ := by
  have h : unitGrid 1 = P002.S01 := by
    ext y
    simp [unitGrid, P002.S01, Finset.range_add_one, or_comm]
  rw [h]
  exact P002.iid_satisfiable

/-- Hypotheses of `types_count` (lem:types-count): `m = n = 1`, `b = 1`. -/
lemma types_count_satisfiable :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : Measure ℝ)
      (X : ℕ → Ω → ℝ) (n : ℕ) (b : ℝ), 1 ≤ m ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      P (↑(unitGrid m) : Set ℝ)ᶜ = 0 ∧ (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧
      iIndepFun X μ ∧ 1 ≤ n ∧ 0 < b := by
  obtain ⟨Ω, mΩ, μ, P, X, h1, h2, h3, h4, h5, h6⟩ := grid_iid_satisfiable
  exact ⟨1, Ω, mΩ, μ, P, X, 1, 1, le_rfl, h1, h2, h3, h4, h5, h6, le_rfl, one_pos⟩

/-- Hypotheses of `types_source` (lem:types-source): `m = 1`, the mean gap, `η = 1`. -/
lemma types_source_satisfiable :
    ∃ (m : ℕ) (𝓕 : Set (ℝ → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Measure ℝ) (X : ℕ → Ω → ℝ) (η : ℝ), 1 ≤ m ∧ 𝓕 ∈ unitDistanceClasses ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑(unitGrid m) : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ ∧ 0 < η ∧ η ≤ 1 := by
  obtain ⟨Ω, mΩ, μ, P, X, h1, h2, h3, h4, h5, h6⟩ := grid_iid_satisfiable
  exact ⟨1, unitMeanClass, Ω, mΩ, μ, P, X, 1, le_rfl, unitMeanClass_mem, h1, h2, h3, h4, h5, h6,
    one_pos, le_rfl⟩

/-- Hypotheses of `types_dev` (lem:types-dev): `m = 1`, the mean gap, `ε = ϱ = 1`, `u = 0`. -/
lemma types_dev_satisfiable :
    ∃ (m : ℕ) (𝓕 : Set (ℝ → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Measure ℝ) (X : ℕ → Ω → ℝ) (ε ϱ θ u : ℝ), 1 ≤ m ∧ 𝓕 ∈ unitDistanceClasses ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑(unitGrid m) : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ ∧
      ε ∈ Set.Ioc (0 : ℝ) 1 ∧ ϱ ∈ Set.Ioc (0 : ℝ) 1 ∧ θ = min ε ϱ ∧ 0 ≤ u := by
  obtain ⟨Ω, mΩ, μ, P, X, h1, h2, h3, h4, h5, h6⟩ := grid_iid_satisfiable
  exact ⟨1, unitMeanClass, Ω, mΩ, μ, P, X, 1, 1, _, 0, le_rfl, unitMeanClass_mem, h1, h2, h3, h4,
    h5, h6, by simp, by simp, rfl, le_rfl⟩

/-- Hypotheses of `w1_empirical` (lem:w1-emp), (a) and (b): the points `x i = w i = 0`, `M = n = 1`,
and an i.i.d. sequence with values in `{0, 1}`, `ϱ = 1`. -/
lemma w1_empirical_satisfiable :
    ∃ (x w : ℕ → ℝ) (M n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (ϱ : ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧ 1 ≤ M ∧ 1 ≤ n ∧ IsProbabilityMeasure μ ∧
      P ∈ unitIntervalLaws ∧ (∀ i, Measurable (X i)) ∧ (∀ i, μ.map (X i) = P) ∧ iIndepFun X μ ∧
      ϱ ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨Ω, mΩ, μ, P, X, h1, h2, h3, h4, h5, h6⟩ := P002.iid_satisfiable
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, 1, 1, Ω, mΩ, μ, ⟨P, h2⟩, X, 1, by simp, by simp, le_rfl, le_rfl,
    h1, ?_, h4, h5, h6, by simp⟩
  exact mem_unitIntervalLaws_of_compl_eq_zero P002.S01_subset h3

end Incognita.P013
