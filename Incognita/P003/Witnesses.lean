/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.Relations
public import Incognita.TransferBandits.UnitStacksChecks
public import LMLExplore.Bandits.AsymptoticOptimality
public import Mathlib.Probability.HasCondDistrib

/-! # Joint satisfiability of the hypotheses of the frozen statements of P003

For each frozen statement `Incognita.Statements.P003.<name>`, the lemma
`Incognita.P003.<name>_satisfiable` gives an explicit instance satisfying all its hypotheses at
once. The instances use the arms `Bool` (two arms) or `Fin 3` (three arms),
Dirac and Bernoulli laws, constant size rules, and constant learners. The hypothesis "`σ` is
consistent on `𝒫^K`" of `ofAlgorithm_isConsistent` is satisfied by LMLExplore's KL-UCB
(`Incognita.TransferBandits.Relations.isConsistentOnUnit_klucb`, from
`LMLExplore.Bandits.KLUCB.isConsistent`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Filter Incognita.TransferBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.P003

/-- The instance `δ_0` on every arm. -/
noncomputable abbrev diracZero (α : Type*) [MeasurableSpace α] : Kernel α ℝ :=
  Kernel.const α (Measure.dirac 0)

lemma diracZero_mem (α : Type*) [MeasurableSpace α] : diracZero α ∈ unitBandits α :=
  const_dirac_mem_unitBandits ⟨le_rfl, zero_le_one⟩

lemma lintegral_constSize_lt_top {α : Type*} [MeasurableSpace α] (n : α → ℕ) (ν' : Kernel α ℝ)
    [IsMarkovKernel ν'] (a : α) :
    ∫⁻ ω, ((constSize n : SourceSpace α → α → ℕ) ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ := by
  simp [constSize, lintegral_const]

/-- Hypotheses of `divergence_decomposition` (thm:main (a)). -/
lemma divergence_decomposition_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_π : TransferAlgorithm Bool) (ν ν' ν₂ ν₂' : Kernel Bool ℝ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧
        ν₂ ∈ unitBandits Bool ∧ ν₂' ∈ unitBandits Bool ∧
        ∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ :=
  ⟨constSize fun _ ↦ 1, TransferAlgorithm.constArm true, diracZero Bool, diracZero Bool,
    diracZero Bool, diracZero Bool, by simp, isSizeRule_constSize _, diracZero_mem _,
    diracZero_mem _, diracZero_mem _, diracZero_mem _,
    fun a ↦ lintegral_constSize_lt_top _ _ a⟩

/-- Hypotheses of `fundamental_inequality` (cor:fundamental). -/
lemma fundamental_inequality_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_π : TransferAlgorithm Bool) (T : ℕ)
      (ν ν' ν₂ ν₂' : Kernel Bool ℝ) (Z : Source Bool × (Fin T → Bool × ℝ) → ℝ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧
        ν₂ ∈ unitBandits Bool ∧ ν₂' ∈ unitBandits Bool ∧
        (∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) ∧
        Measurable Z ∧ ∀ x, Z x ∈ Set.Icc 0 1 :=
  ⟨constSize fun _ ↦ 1, TransferAlgorithm.constArm true, 1, diracZero Bool, diracZero Bool,
    diracZero Bool, diracZero Bool, fun _ ↦ 0, by simp, isSizeRule_constSize _, diracZero_mem _,
    diracZero_mem _, diracZero_mem _, diracZero_mem _, fun a ↦ lintegral_constSize_lt_top _ _ a,
    measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The point `1/4` of `[0,1]`. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The point `1/2` of `[0,1]`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Hypotheses of `lookahead_divergence` (thm:main (b)). -/
lemma lookahead_divergence_satisfiable :
    ∃ (a₁ : Bool) (p q : I) (_π : TransferAlgorithm Bool) (_T : ℕ) (ν ν' ν₂' : Kernel Bool ℝ),
      2 ≤ Fintype.card Bool ∧ (p : ℝ) ∈ Set.Ioo 0 1 ∧ (q : ℝ) ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
        ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧ ν' a₁ = Ber((1 : ℝ), 0, p) ∧
        ν₂' a₁ = Ber((1 : ℝ), 0, q) ∧ ∀ a, a ≠ a₁ → ν₂' a = ν' a := by
  refine ⟨true, quarter, half, TransferAlgorithm.constArm true, 1, diracZero Bool,
    LMLExplore.Bandits.bernoulliBandit fun _ ↦ quarter,
    LMLExplore.Bandits.bernoulliBandit fun a ↦ if a = true then half else quarter, by simp,
    ?_, ?_, ?_, diracZero_mem _, bernoulliBandit_mem_unitBandits _, by simp, by simp, ?_⟩
  · simp only [quarter, Set.mem_Ioo]
    norm_num
  · simp only [half, Set.mem_Ioo]
    norm_num
  · intro h
    have := congrArg Subtype.val h
    simp only [quarter, half] at this
    norm_num at this
  · intro a ha
    simp [ha]

/-- Hypotheses of `lookahead_not_isSizeRule` (lem:lookahead). -/
lemma lookahead_not_isSizeRule_satisfiable : ∃ _a₁ : Bool, 2 ≤ Fintype.card Bool :=
  ⟨true, by simp⟩

/-- Hypotheses of `constSize_isSizeRule` (lem:prior-game (a)). -/
lemma constSize_isSizeRule_satisfiable : ∃ _n : Bool → ℕ, 2 ≤ Fintype.card Bool :=
  ⟨fun _ ↦ 1, by simp⟩

/-- Hypotheses of `priorCounts_isSizeRule` (lem:prior-game (b)). -/
lemma priorCounts_isSizeRule_satisfiable :
    ∃ (_g : PriorStrategy Bool) (_T' : ℕ), 2 ≤ Fintype.card Bool :=
  ⟨PriorStrategy.constArm true, 3, by simp⟩

/-- Hypotheses of `stoppedCounts_isSizeRule` (prop:stopped-games (a)). -/
lemma stoppedCounts_isSizeRule_satisfiable :
    ∃ (g : PriorStrategy Bool) (T' : ℕ) (τ : SourceSpace Bool → ℕ),
      2 ≤ Fintype.card Bool ∧ g.IsStoppingTime T' τ :=
  ⟨PriorStrategy.constArm true, 3, fun _ ↦ 3, by simp,
    PriorStrategy.isStoppingTime_const _ _⟩

/-- Hypotheses of `two_arms_sizeRule_eq_stoppedCounts` (prop:stopped-games (b)). -/
lemma two_arms_sizeRule_eq_stoppedCounts_satisfiable :
    ∃ N : SourceSpace Bool → Bool → ℕ, Fintype.card Bool = 2 ∧ IsSizeRule N ∧
      ∃ M : ℕ, ∀ ω, ∑ a, N ω a ≤ M :=
  ⟨constSize fun _ ↦ 1, by simp, isSizeRule_constSize _, 2, fun _ ↦ by simp [constSize]⟩

/-- Hypotheses of `cyclicSize_not_stoppedCounts` (prop:stopped-games (c)). -/
lemma cyclicSize_not_stoppedCounts_satisfiable :
    ∃ a₁ a₂ a₃ : Fin 3, 3 ≤ Fintype.card (Fin 3) ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ :=
  ⟨0, 1, 2, by simp, by decide, by decide, by decide⟩

/-- Hypotheses of `learner_exclusion` (lem:learner-exclusion). -/
lemma learner_exclusion_satisfiable : ∃ a₁ a₂ : Bool, 2 ≤ Fintype.card Bool ∧ a₁ ≠ a₂ :=
  ⟨true, false, by simp, by decide⟩

/-- Hypotheses of `drift_of_twoSided` (prop:drift (a)). -/
lemma drift_of_twoSided_satisfiable :
    ∃ (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ), 2 ≤ Fintype.card Bool ∧ (∀ a, 0 < L a) ∧
      ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧ TwoSidedDriftBound L ν ν' :=
  ⟨fun _ ↦ 1, diracZero Bool, diracZero Bool, by simp, fun _ ↦ one_pos, diracZero_mem _,
    diracZero_mem _, twoSidedDriftBound_self (fun _ ↦ one_pos) _⟩

/-- Hypotheses of `drift_of_mem_meanBand` (prop:drift (b)). -/
lemma drift_of_mem_meanBand_satisfiable :
    ∃ (L L' : Bool → ℝ) (ν ν' : Kernel Bool ℝ), 2 ≤ Fintype.card Bool ∧ (∀ a, 0 < L a) ∧
      (∀ a, L a < L' a) ∧ (ν, ν') ∈ meanBand L :=
  ⟨fun _ ↦ 1, fun _ ↦ 2, diracZero Bool, diracZero Bool, by simp, fun _ ↦ one_pos,
    fun _ ↦ one_lt_two, mem_meanBand_self (fun _ ↦ zero_le_one) (diracZero_mem _)⟩

/-- Hypotheses of `drift_meanBand_inclusions` (prop:drift (c)). -/
lemma drift_meanBand_inclusions_satisfiable :
    ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ a, 0 < L a :=
  ⟨fun _ ↦ 1, by simp, fun _ ↦ one_pos⟩

/-- Hypotheses of `drift_all_pairs` (prop:drift (d)). -/
lemma drift_all_pairs_satisfiable : ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ a, 0 < L a :=
  ⟨fun _ ↦ 1, by simp, fun _ ↦ one_pos⟩

/-- Hypotheses of `drift_witness_exclusion` (prop:drift (e)). -/
lemma drift_witness_exclusion_satisfiable :
    ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ a, 0 < L a :=
  ⟨fun _ ↦ 1, by simp, fun _ ↦ one_pos⟩

/-- Hypotheses of `isConsistent_anti` (prop:classes (a)). -/
lemma isConsistent_anti_satisfiable :
    ∃ L L' : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ (∀ a, 0 < L a) ∧ (∀ a, 0 < L' a) ∧
      ∀ a, L a ≤ L' a :=
  ⟨fun _ ↦ 1, fun _ ↦ 2, by simp, fun _ ↦ one_pos, fun _ ↦ two_pos, fun _ ↦ one_le_two⟩

/-- Hypotheses of `isConsistent_one` (prop:classes (b)). -/
lemma isConsistent_one_satisfiable : ∃ _π : TransferAlgorithm Bool, 2 ≤ Fintype.card Bool :=
  ⟨TransferAlgorithm.constArm true, by simp⟩

/-- Hypotheses of `exists_isConsistent` (prop:witness, last claim). -/
lemma exists_isConsistent_satisfiable : ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ a, 0 < L a :=
  ⟨fun _ ↦ 1, by simp, fun _ ↦ one_pos⟩

/-- Hypotheses of `ucb_isConsistentOnUnit` (prop:witness, second claim). -/
lemma ucb_isConsistentOnUnit_satisfiable : ∃ (K : ℕ) (c : ℝ), NeZero K ∧ 2 ≤ K ∧ 1 / 2 < c :=
  ⟨2, 1, inferInstance, le_rfl, by norm_num⟩

/-- Hypotheses of `followSource_not_isConsistent` (prop:exclusion). -/
lemma followSource_not_isConsistent_satisfiable :
    2 ≤ Fintype.card Bool ∧ Nonempty Bool :=
  ⟨by simp, ⟨true⟩⟩

/-- Hypotheses of `followSource_not_isConsistent_v2` (prop:exclusion, correction SC1): the arms
`Bool`, a finite linear order with two elements and measurable singletons. -/
lemma followSource_not_isConsistent_v2_satisfiable :
    2 ≤ Fintype.card Bool ∧ Nonempty Bool ∧ MeasurableSingletonClass Bool :=
  ⟨by simp, ⟨true⟩, inferInstance⟩

@[deprecated (since := "2026-11-19")]
alias isConsistentOnUnit_of_isConsistent := LMLExplore.Bandits.IsConsistent.isConsistentOnUnit

@[deprecated (since := "2026-11-19")]
alias isConsistentOnUnit_klucb := Relations.isConsistentOnUnit_klucb

/-- Hypotheses of `ofAlgorithm_isConsistent` (prop:witness, first claim). -/
lemma ofAlgorithm_isConsistent_satisfiable :
    ∃ alg : Algorithm Unit Bool ℝ, 2 ≤ Fintype.card Bool ∧ IsConsistentOnUnit alg :=
  ⟨LMLExplore.Bandits.klucb, by simp, Relations.isConsistentOnUnit_klucb⟩

/-- Hypotheses of `kl_neg` (lem:kl-neg). -/
lemma kl_neg_satisfiable :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q :=
  ⟨Measure.dirac true, Measure.dirac true, inferInstance, inferInstance,
    Measure.AbsolutelyContinuous.rfl⟩

/-- Hypotheses of `source_law` (lem:source-law). -/
lemma source_law_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_n : Bool → ℕ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N :=
  ⟨constSize fun _ ↦ 1, fun _ ↦ 1, by simp, isSizeRule_constSize _⟩

/-- Hypotheses of `wald_lintegral` (lem:wald, nonnegative part). -/
lemma wald_lintegral_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (ν' : Kernel Bool ℝ) (_k : Bool) (φ : ℝ → ℝ≥0∞),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ ν' ∈ unitBandits Bool ∧ Measurable φ :=
  ⟨constSize fun _ ↦ 1, diracZero Bool, true, fun _ ↦ 1, by simp, isSizeRule_constSize _,
    diracZero_mem _, measurable_const⟩

/-- Hypotheses of `wald_integral` (lem:wald, integrable real part). -/
lemma wald_integral_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (ν' : Kernel Bool ℝ) (k : Bool) (φ : ℝ → ℝ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ ν' ∈ unitBandits Bool ∧
        ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ ∧ Integrable φ (ν' k) :=
  ⟨constSize fun _ ↦ 1, diracZero Bool, true, fun _ ↦ 1, by simp, isSizeRule_constSize _,
    diracZero_mem _, lintegral_constSize_lt_top _ _ true, integrable_const 1⟩

/-- Hypotheses of `source_kl` (prop:source-kl). -/
lemma source_kl_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (ν' ν₂' : Kernel Bool ℝ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ ν' ∈ unitBandits Bool ∧ ν₂' ∈ unitBandits Bool ∧
        ∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ :=
  ⟨constSize fun _ ↦ 1, diracZero Bool, diracZero Bool, by simp, isSizeRule_constSize _,
    diracZero_mem _, diracZero_mem _, fun a ↦ lintegral_constSize_lt_top _ _ a⟩

/-- Hypotheses of `mixture_over_source` (lem:mixture). -/
lemma mixture_over_source_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_π : TransferAlgorithm Bool) (ν ν' : Kernel Bool ℝ)
      (_T : ℕ), 2 ≤ Fintype.card Bool ∧ Measurable N ∧ ν ∈ unitBandits Bool ∧
        ν' ∈ unitBandits Bool :=
  ⟨constSize fun _ ↦ 1, TransferAlgorithm.constArm true, diracZero Bool, diracZero Bool, 1,
    by simp, (isSizeRule_constSize _).measurable, diracZero_mem _, diracZero_mem _⟩

/-- Hypotheses of `lml_history_condDistrib` (lem:lml-history, first paragraph). -/
lemma lml_history_condDistrib_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (P : Measure Unit)
      (A : ℕ → Unit → Bool) (Y : ℕ → Unit → ℝ),
      2 ≤ Fintype.card Bool ∧ ν ∈ unitBandits Bool ∧ IsProbabilityMeasure P ∧
      (∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
        ((alg.policy t).comap (fun h ↦ (pairsHist h, ()))
          ((measurable_pairsHist t).prodMk measurable_const)) P) ∧
      (∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
        (ν.prodMkLeft (Fin t → Bool × ℝ)) P) := by
  refine ⟨{ policy := fun _ ↦ Kernel.const _ (Measure.dirac true)
            isMarkovKernel_policy := fun _ ↦ inferInstance },
    diracZero Bool, Measure.dirac (), fun _ _ ↦ true, fun _ _ ↦ 0, by simp, diracZero_mem _,
    inferInstance, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    have hc : (Kernel.const (Hist Unit Bool ℝ t × Unit) (Measure.dirac true)).comap
        (fun h : Fin t → Bool × ℝ ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const) =
        Kernel.const (Fin t → Bool × ℝ) (Measure.dirac true) := rfl
    rw [hc, Measure.compProd_const, Measure.dirac_prod_dirac]
  · refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    have hc : (diracZero Bool).prodMkLeft (Fin t → Bool × ℝ) =
        Kernel.const ((Fin t → Bool × ℝ) × Bool) (Measure.dirac 0) := rfl
    rw [hc, Measure.compProd_const, Measure.dirac_prod_dirac]

/-- Hypotheses of `lml_history_isAlgEnvSeq` (lem:lml-history, second paragraph). -/
lemma lml_history_isAlgEnvSeq_satisfiable :
    ∃ (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (P : Measure (ℕ → Round Unit Bool ℝ))
      (O : ℕ → (ℕ → Round Unit Bool ℝ) → Unit) (A : ℕ → (ℕ → Round Unit Bool ℝ) → Bool)
      (Y : ℕ → (ℕ → Round Unit Bool ℝ) → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1) ∧ IsProbabilityMeasure P ∧
      IsAlgEnvSeq O A Y alg (Environment.bandit ν) P :=
  ⟨LMLExplore.Bandits.klucb, diracZero Bool, inferInstance,
    trajMeasure LMLExplore.Bandits.klucb (Environment.bandit (diracZero Bool)),
    IT.obs, IT.action, IT.feedback, by simp, (diracZero_mem Bool).2, inferInstance,
    IT.isAlgEnvSeq_trajMeasure _ _⟩

/-- Hypotheses of `online_kl` (lem:online-kl). -/
lemma online_kl_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_π : TransferAlgorithm Bool) (ν ν₂ ν' : Kernel Bool ℝ)
      (_T : ℕ), 2 ≤ Fintype.card Bool ∧ Measurable N ∧ ν ∈ unitBandits Bool ∧
        ν₂ ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool :=
  ⟨constSize fun _ ↦ 1, TransferAlgorithm.constArm true, diracZero Bool, diracZero Bool,
    diracZero Bool, 1, by simp, (isSizeRule_constSize _).measurable, diracZero_mem _,
    diracZero_mem _, diracZero_mem _⟩

/-! ### Statements on the stacks with values in `[0,1]` (corrections SC2, SC3 and SC4) -/

/-- Hypotheses of `isUnitSizeRule_iff_exists_isSizeRule` (correction SC2), with both sides of the
equivalence true: the constant map `1`. -/
lemma isUnitSizeRule_iff_exists_isSizeRule_satisfiable :
    ∃ N : unitSourceSpace Bool → Bool → ℕ, 2 ≤ Fintype.card Bool ∧ IsUnitSizeRule N ∧
      ∃ N' : SourceSpace Bool → Bool → ℕ, IsSizeRule N' ∧ ∀ ω : unitSourceSpace Bool, N' ω = N ω :=
  ⟨fun ω ↦ constSize (fun _ ↦ 1) ω, by simp, isUnitSizeRule_constSize _, constSize fun _ ↦ 1,
    isSizeRule_constSize _, fun _ ↦ rfl⟩

/-- Hypotheses of `lookahead_not_isUnitSizeRule` (lem:lookahead, correction SC2). -/
lemma lookahead_not_isUnitSizeRule_satisfiable : ∃ _a₁ : Bool, 2 ≤ Fintype.card Bool :=
  ⟨true, by simp⟩

/-- Hypotheses of `two_arms_unitSizeRule_eq_stoppedCounts` (prop:stopped-games (b), correction
SC2). -/
lemma two_arms_unitSizeRule_eq_stoppedCounts_satisfiable :
    ∃ N : unitSourceSpace Bool → Bool → ℕ, Fintype.card Bool = 2 ∧ IsUnitSizeRule N ∧
      ∃ M : ℕ, ∀ ω, ∑ a, N ω a ≤ M :=
  ⟨fun ω ↦ constSize (fun _ ↦ 1) ω, by simp, isUnitSizeRule_constSize _, 2,
    fun _ ↦ by simp [constSize]⟩

/-- Hypotheses of `unitStoppedCounts_isUnitSizeRule` (prop:stopped-games (a), correction SC4). -/
lemma unitStoppedCounts_isUnitSizeRule_satisfiable :
    ∃ (g : PriorStrategy Bool) (T' : ℕ) (τ : unitSourceSpace Bool → ℕ),
      2 ≤ Fintype.card Bool ∧ g.IsUnitStoppingTime T' τ :=
  ⟨PriorStrategy.constArm true, 3, fun _ ↦ 3, by simp, PriorStrategy.isUnitStoppingTime_const _ _⟩

/-- Hypotheses of `cyclicSize_not_unitStoppedCounts` (prop:stopped-games (c), correction SC4). -/
lemma cyclicSize_not_unitStoppedCounts_satisfiable :
    ∃ a₁ a₂ a₃ : Fin 3, 3 ≤ Fintype.card (Fin 3) ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ :=
  ⟨0, 1, 2, by simp, by decide, by decide, by decide⟩

/-- Hypotheses of `learner_exclusion_unit` (lem:learner-exclusion, correction SC3). -/
lemma learner_exclusion_unit_satisfiable : ∃ a₁ a₂ : Bool, 2 ≤ Fintype.card Bool ∧ a₁ ≠ a₂ :=
  ⟨true, false, by simp, by decide⟩

end Incognita.P003
