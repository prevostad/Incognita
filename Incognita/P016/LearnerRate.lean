/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.SamplePathLowerBound

/-! # P016, prop:scale: a rate for each learner

Proof of `Incognita.Statements.P016.learner_rate` [INC-P016, Proposition `prop:scale`], following
the paper.

* `exists_monotone_tendsto_eventually`: a diagonal argument, from a sequence of eventual properties
  to one property at a rate that tends to infinity.
* `hasTightRatio_constSize`: deterministic sizes at most `B log T` have tight ratios.
* `eventually_constant_le` (Step 1): for each `B`, the lower bound of [INC-P016, Theorem `thm:main`]
  (iii) holds uniformly over the deterministic sizes with `n_a ≤ B log T`.
* `learner_rate` (Step 2): the proposition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Identification
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

/-- **Diagonal argument.** If each property `p i` holds eventually, then `p (g T) T` holds
eventually for some nondecreasing `g` that tends to infinity. -/
lemma exists_monotone_tendsto_eventually {p : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ T in atTop, p i T) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧ ∀ᶠ T in atTop, p (g T) T := by
  obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually fun i ↦ eventually_forall_ge_atTop.2 (h i)
  refine ⟨fun T ↦ Nat.findGreatest (fun i ↦ φ i ≤ T) T,
    fun T T' hT ↦ Nat.findGreatest_mono (fun i hi ↦ hi.trans hT) hT,
    tendsto_atTop.2 fun i ↦ ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop i, eventually_ge_atTop (φ i)] with T h1 h2
    exact Nat.le_findGreatest h1 h2
  · filter_upwards [eventually_ge_atTop (φ 0)] with T hT
    exact hφ _ T (Nat.findGreatest_spec (P := fun i ↦ φ i ≤ T) (Nat.zero_le T) hT)

/-- Deterministic sizes with `n_j(T) ≤ B log T` for every `T ≥ 2` have tight ratios. -/
lemma hasTightRatio_constSize {ι : Type*} [MeasurableSpace ι] (ν' : Kernel ι ℝ) [IsMarkovKernel ν']
    {n : ℕ → ι → ℕ} {j : ι} {B : ℝ} (hn : ∀ T : ℕ, 2 ≤ T → (n T j : ℝ) ≤ B * Real.log T) :
    HasTightRatio ν' (fun T ↦ constSize (n T)) j := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦
    ⟨Set.Icc 0 B, isCompact_Icc, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast (Set.mem_Ici.1 hT : 2 ≤ T))
  have hmem : (n T j : ℝ) / Real.log T ∈ Set.Icc 0 B :=
    ⟨by positivity, (div_le_iff₀ hl).2 (hn T hT)⟩
  simp only [constSize, Measure.map_const, measure_univ, one_smul]
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem (by simpa using hmem)]
  exact zero_le

/-- With deterministic sizes, a function of the size `N'_j(T)` is integrated as a constant. -/
lemma lintegral_comp_sourceCount_constSize {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    (ν : Kernel α ℝ) (ν' : Kernel ι ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν'] (n : ℕ → ι → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ) (j : ι) (f : ℕ → ℝ≥0∞) :
    ∫⁻ x, f (sourceCount j x.1) ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T) = f (n T j) := by
  have hf : Measurable fun d : Source ι ↦ f (sourceCount j d) :=
    measurable_from_top.comp ((measurable_pi_apply j).comp measurable_fst)
  rw [← lintegral_map hf measurable_fst, ← Measure.fst, sourceGame, priorGame,
    Measure.fst_compProd, sourceLaw,
    lintegral_map hf (measurable_sourceData (isSizeRule_constSize (n T)).measurable)]
  -- the size read in the source data is `n T j` at every point
  exact (lintegral_const (f (n T j))).trans (by simp)

section Rate

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)} {ν ν' : Kernel α ℝ} {a : α}
  {π : ℕ → PriorDataAlgorithm (Source α) α}

/-- [INC-P016, proof of Proposition `prop:scale`, Step 1] For fixed `B` and `ε`, at every large
horizon `T`, the lower bound `D_a(n_a/log T) - ε` on `E[N_a(T)]/log T` holds for all deterministic
sizes `n` with `n_a ≤ B log T` at once: otherwise, sizes that break it at infinitely many horizons
would contradict [INC-P016, Theorem `thm:main`(iii)]. -/
lemma eventually_constant_le (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L)
    (hνν' : (ν, ν') ∈ I) (ha : (ν a)[id] < bestMean ν) (hπ : IsConsistentOnAllSizes I π) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ n : α → ℕ, (n a : ℝ) ≤ B * Real.log T →
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n a / Real.log T)) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun _ ↦ constSize n) ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  classical
  have hν1 : IsMarkovKernel ν := (class_subset hI hνν').1.1
  have hν'1 : IsMarkovKernel ν' := (class_subset hI hνν').2.1
  obtain ⟨p, hp⟩ : ∃ p : ℕ → (α → ℕ) → Prop, ∀ (T : ℕ) (n : α → ℕ), p T n ↔
      (n a : ℝ) ≤ B * Real.log T ∧
      ¬ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n a / Real.log T)) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun _ ↦ constSize n) ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := ⟨_, fun _ _ ↦ Iff.rfl⟩
  -- the worst sizes at each horizon, if some sizes break the bound
  obtain ⟨n, hn⟩ : ∃ n : ℕ → α → ℕ, ∀ T, (n T a : ℝ) ≤ B * Real.log T ∧
      ((∃ m, p T m) → p T (n T)) := by
    refine ⟨fun T ↦ if h : ∃ m, p T m then h.choose else 0, fun T ↦ ?_⟩
    dsimp only
    split_ifs with h
    · exact ⟨((hp _ _).1 h.choose_spec).1, fun _ ↦ h.choose_spec⟩
    · exact ⟨by simpa using mul_nonneg hB (Real.log_natCast_nonneg T), fun h' ↦ absurd h' h⟩
  filter_upwards [(sample_path_lower_bound hK h𝓕 hL hI hνν' (hπ.sourceAssumption ν' n) ha).2.2
    (.inr (hasTightRatio_constSize ν' fun T _ ↦ (hn T).1)) ε hε] with T hT m hm
  by_contra hlt
  have h := (hp _ _).1 ((hn T).2 ⟨m, (hp _ _).2 ⟨hm, hlt⟩⟩)
  refine h.2 (le_trans (le_of_eq ?_) hT)
  exact (lintegral_comp_sourceCount_constSize ν ν' n π T a fun k ↦
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (k / Real.log T))).symm

omit [Fintype α] [MeasurableSingletonClass α] in
/-- [INC-P013, Proposition `prop:gain`(b)] in the form of [INC-P016, Definition `def:constant`]:
`D_a(c) ≥ 1/𝒦^∞_a` for every `c ≥ 0`, also when `μ⋆ = 1`, where `𝒦^∞_a = ∞`. -/
lemma inv_unitLimitKinf_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : ∀ k, 0 < L k)
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (ha : (ν a)[id] < bestMean ν) {c : ℝ}
    (hc : 0 ≤ c) :
    (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ≤
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have : Nonempty α := ⟨a⟩
  obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a := ⟨⟨ν a, inferInstance⟩, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ProbabilityMeasure ℝ, (P' : Measure ℝ) = ν' a :=
    ⟨⟨ν' a, inferInstance⟩, rfl⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hP'm : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' ▸ hν'.2 a)
  rw [unitArmConstant, ← hP, ← hP', unitLimitKinf_eq_kInfUpper]
  rcases (P008.bestMean_le_one hν).lt_or_eq with hμ | hμ
  · exact (P013.gain_many_samples h𝓕 (hL a) hPm hP'm (hP ▸ ha) hμ rfl).1 c hc
  · have h : kInfUpper ProbabilityMeasure.toMeasure
        {Q ∈ unitIntervalLaws | unitIpm 𝓕 Q P' ≤ L a} (fun Q ↦ (Q : Measure ℝ)[id]) P
          (bestMean ν) = ∞ := by
      rw [← top_le_iff, ← P013.kInfUpper_one_eq_top (P := P) (by rwa [hP, ← hμ]), hμ]
      exact le_kInfUpper_iff.2 fun Q hQ hQμ ↦ kInfUpper_le hQ.1 hQμ
    rw [h, ENNReal.inv_top]
    exact zero_le

end Rate

/-- [INC-P016, Proposition `prop:scale`] For each learner consistent for all deterministic sizes
there is a rate `g(T) → ∞` such that the lower bound `D_a(N'_a(T)/log T) log T`, hence
`log T/𝒦^∞_a`, holds to first order for all deterministic sizes with `N'_a(T) ≤ g(T) log T`. -/
theorem learner_rate {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν)
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hπ : IsConsistentOnAllSizes I π) :
    ∃ g : ℕ → ℝ, Monotone g ∧ (∀ T, 1 ≤ g T) ∧ Tendsto g atTop atTop ∧
      ∀ n : ℕ → α → ℕ, (∀ T : ℕ, 2 ≤ T → (n T a : ℝ) ≤ g T * Real.log T) →
        let E : ℕ → ℝ≥0∞ := fun T ↦
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) /
            ENNReal.ofReal (Real.log T)
        (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
          ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n T a / Real.log T)) ≤
            E T + ENNReal.ofReal ε) ∧
        (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ≤ liminf E atTop := by
  obtain ⟨g, hg, hgt, hgp⟩ := exists_monotone_tendsto_eventually fun i : ℕ ↦
    eventually_constant_le hK h𝓕 hL hI hνν' ha hπ (B := i + 1) (ε := 1 / (i + 1))
      (by positivity) (by positivity)
  refine ⟨fun T ↦ g T + 1, fun T T' h ↦ by simpa using hg h, fun T ↦ by simp,
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hgt), fun n hn ↦ ?_⟩
  intro E
  have hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n T a / Real.log T)) ≤
        E T + ENNReal.ofReal ε := fun ε hε ↦ by
    have hinv := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hgt
    filter_upwards [hgp, eventually_ge_atTop 2, hinv.eventually_le_const hε] with T h1 h2 h3
    refine (h1 (n T) (hn T h2)).trans (add_le_add_right (ENNReal.ofReal_le_ofReal h3) _)
  refine ⟨hE, ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  rw [← tsub_le_iff_right]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hE ε (NNReal.coe_pos.2 hε)] with T hT
  rw [tsub_le_iff_right, ← ENNReal.ofReal_coe_nnreal]
  exact (inv_unitLimitKinf_le h𝓕 hL (class_subset hI hνν').1 (class_subset hI hνν').2 ha
    (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T))).trans hT

end Incognita.P016
