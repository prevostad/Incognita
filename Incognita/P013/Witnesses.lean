/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRelations

/-! # Joint satisfiability of the hypotheses of the frozen statements of P013

For each frozen statement `Incognita.Statements.P013.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4). For the statements
about an arm, the instance is `ν_a = ν'_a = Ber(0)` (the Dirac mass at `0`), `μ⋆ = 1/2`, `L_a = 1`
and the mean gap; the projection `Q⋆_a` is then `Ber(1/2)`, with
`𝒦_inf(ν_a, μ⋆) = kl(0, 1/2) = log 2` (LMLExplore's `kInfUpper_unitIntervalLaws_bernoulliMeasure`).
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

end Incognita.P013
