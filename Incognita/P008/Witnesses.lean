/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.SourceIgnoring
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import Incognita.TransferBandits.Means

/-! # Joint satisfiability of the hypotheses of the frozen statements of P008

For each frozen statement `Incognita.Statements.P008.<name>`, the lemma
`Incognita.P008.<name>_satisfiable` gives an explicit instance on `Bool` satisfying all its
hypotheses at once. The instances use Dirac laws on `[0, 1]` matching the means of
[INC-P008, Example `ex:bernoulli`] (`μ = (7/10, 1/2)`, `L = (1/4, 1/4)`), constant zero source
sizes (or zero-round prior bandit games), and the source-ignoring learner of LMLExplore's KL-UCB
(consistent by [INC-P003, Proposition `prop:witness`]).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P008

private noncomputable def twoArmDirac (p q : ℝ) : Kernel Bool ℝ :=
  Kernel.deterministic (fun b : Bool ↦ if b then p else q) (measurable_of_countable _)

private lemma twoArmDirac_mem_unitBandits {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : twoArmDirac p q ∈ unitBandits Bool := by
  refine ⟨by unfold twoArmDirac; infer_instance, fun b ↦ ?_⟩
  cases b <;> simpa [twoArmDirac, Kernel.deterministic_apply, ae_dirac_iff measurableSet_Icc]

private lemma twoArmDirac_mean_true (p q : ℝ) : (twoArmDirac p q true)[id] = p := by
  simp [twoArmDirac, Kernel.deterministic_apply]

private lemma twoArmDirac_mean_false (p q : ℝ) : (twoArmDirac p q false)[id] = q := by
  simp [twoArmDirac, Kernel.deterministic_apply]

private lemma bestMean_twoArmDirac {p q : ℝ} (hqp : q ≤ p) :
    bestMean (twoArmDirac p q) = p := by
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · cases b
    · rw [twoArmDirac_mean_false]; exact hqp
    · rw [twoArmDirac_mean_true]
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove true (by rw [twoArmDirac_mean_true])

private lemma klucb_isConsistentOn {I : Set (Kernel Bool ℝ × Kernel Bool ℝ)}
    (hI : I ⊆ unitBandits Bool ×ˢ unitBandits Bool) :
    IsConsistentOn I (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) := by
  have h1 : IsConsistent (fun _ ↦ (1 : ℝ))
      (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) :=
    (Incognita.P003.ofAlgorithm_isConsistent (by simp : 2 ≤ Fintype.card Bool)
      Relations.isConsistentOnUnit_klucb).1
  intro ν ν' hνν'
  exact h1 ν ν' (by rw [meanBand_eq_of_one_le (fun _ ↦ le_rfl)]; exact hI hνν')

private lemma mem_meanBand_twoArmDirac {p q p' q' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1)
    {L : Bool → ℝ} (ht : |p - p'| ≤ L true) (hf : |q - q'| ≤ L false) :
    (twoArmDirac p q, twoArmDirac p' q') ∈ meanBand L := by
  refine ⟨twoArmDirac_mem_unitBandits hp hq, twoArmDirac_mem_unitBandits hp' hq', fun b ↦ ?_⟩
  cases b
  · rw [twoArmDirac_mean_false, twoArmDirac_mean_false]; exact hf
  · rw [twoArmDirac_mean_true, twoArmDirac_mean_true]; exact ht

private lemma lintegral_constZero_lt_top (ν' : Kernel Bool ℝ) (k : Bool) :
    ∫⁻ ω, ((constSize (0 : Bool → ℕ) : SourceSpace Bool → Bool → ℕ) ω k : ℝ≥0∞)
      ∂(sourceMeasure ν') < ∞ := by
  simp [constSize]

/-- Hypotheses of `lower_bound_lt` (`thm:main`(i)), using `strictMeanBand L`. -/
lemma lower_bound_lt_satisfiable :
    ∃ (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (π : TransferAlgorithm Bool)
      (ν ν' : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
        I = strictOneSidedMeanBand L) ∧
      IsConsistentOn I π ∧ (ν, ν') ∈ I ∧ IsSourceStrategy ρ ∧
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) ∧
      (ν a)[id] < bestMean ν ∧ (ν' a)[id] < bestMean ν - L a := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  let ν' := twoArmDirac (3 / 5) (3 / 10)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  have hbm : bestMean ν = 7 / 10 := bestMean_twoArmDirac (by norm_num)
  refine ⟨L, strictMeanBand L, TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν',
    fun _ ↦ constSize 0, false, by simp, hL, Or.inr (Or.inl rfl),
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    fun _ ↦ isSizeRule_constSize 0, fun _ _ k ↦ lintegral_constZero_lt_top ν' k, ?_, ?_⟩
  · refine ⟨twoArmDirac_mem_unitBandits (by norm_num) (by norm_num),
      twoArmDirac_mem_unitBandits (by norm_num) (by norm_num), fun b ↦ ?_⟩
    cases b
    · rw [twoArmDirac_mean_false, twoArmDirac_mean_false]; norm_num [L]
    · rw [twoArmDirac_mean_true, twoArmDirac_mean_true]; norm_num [L]
  · rw [hbm, twoArmDirac_mean_false]; norm_num
  · rw [hbm, twoArmDirac_mean_false]; norm_num [L]

/-- Hypotheses of `lower_bound_gt` (`thm:main`(ii)), using `oneSidedMeanBand L`. -/
lemma lower_bound_gt_satisfiable :
    ∃ (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (π : TransferAlgorithm Bool)
      (ν ν' : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
        I = strictOneSidedMeanBand L) ∧
      IsConsistentOn I π ∧ (ν, ν') ∈ I ∧ IsSourceStrategy ρ ∧
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) ∧
      (ν a)[id] < bestMean ν ∧ bestMean ν - L a < (ν' a)[id] := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  have hbm : bestMean ν = 7 / 10 := bestMean_twoArmDirac (by norm_num)
  refine ⟨L, oneSidedMeanBand L, TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν,
    fun _ ↦ constSize 0, false, by simp, hL, Or.inr (Or.inr (Or.inl rfl)),
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    fun _ ↦ isSizeRule_constSize 0, fun _ _ k ↦ lintegral_constZero_lt_top ν k, ?_, ?_⟩
  · exact mem_oneSidedMeanBand_self (fun k ↦ (hL k).le)
      (twoArmDirac_mem_unitBandits (by norm_num) (by norm_num))
  · rw [hbm, twoArmDirac_mean_false]; norm_num
  · rw [hbm, twoArmDirac_mean_false]; norm_num [L]

/-- Hypotheses of `lower_bound_eq` (`thm:main`(iii)), using `strictOneSidedMeanBand L`, together
with the antecedent `limsup … < ∞` of its last conjunct, so that the bound is not vacuous. -/
lemma lower_bound_eq_satisfiable :
    ∃ (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (π : TransferAlgorithm Bool)
      (ν ν' : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
        I = strictOneSidedMeanBand L) ∧
      IsConsistentOn I π ∧ (ν, ν') ∈ I ∧ IsSourceStrategy ρ ∧
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) ∧
      (ν a)[id] < bestMean ν ∧ (ν' a)[id] = bestMean ν - L a ∧
      limsup (fun T : ℕ ↦
        (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop < ∞ := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  let ν' := twoArmDirac (7 / 10) (9 / 20)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  have hbm : bestMean ν = 7 / 10 := bestMean_twoArmDirac (by norm_num)
  refine ⟨L, strictOneSidedMeanBand L,
    TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν',
    fun _ ↦ constSize 0, false, by simp, hL, Or.inr (Or.inr (Or.inr rfl)),
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    fun _ ↦ isSizeRule_constSize 0, fun _ _ k ↦ lintegral_constZero_lt_top ν' k, ?_, ?_, ?_⟩
  · refine ⟨twoArmDirac_mem_unitBandits (by norm_num) (by norm_num),
      twoArmDirac_mem_unitBandits (by norm_num) (by norm_num), fun b ↦ ?_⟩
    cases b
    · rw [twoArmDirac_mean_false, twoArmDirac_mean_false]; norm_num [L]
    · rw [twoArmDirac_mean_true, twoArmDirac_mean_true]; norm_num [L]
  · rw [hbm, twoArmDirac_mean_false]; norm_num
  · rw [hbm, twoArmDirac_mean_false]; norm_num [L]
  · simp [constSize]

/-- Hypotheses of `change_of_measure` (`prop:fixed`). -/
lemma change_of_measure_satisfiable :
    ∃ (N : SourceSpace Bool → Bool → ℕ) (_π : TransferAlgorithm Bool) (T : ℕ) (a : Bool)
      (ν ν' ν₂ ν₂' : Kernel Bool ℝ),
      2 ≤ Fintype.card Bool ∧ IsSizeRule N ∧ 1 ≤ T ∧
      ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧
      ν₂ ∈ unitBandits Bool ∧ ν₂' ∈ unitBandits Bool ∧
      (∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k) ∧
      (∀ k, ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) := by
  let ν : Kernel Bool ℝ := Kernel.const Bool (Measure.dirac 0)
  have hν : ν ∈ unitBandits Bool := const_dirac_mem_unitBandits ⟨le_rfl, zero_le_one⟩
  exact ⟨constSize 0, TransferAlgorithm.constArm true, 1, false, ν, ν, ν, ν, by simp,
    isSizeRule_constSize 0, le_rfl, hν, hν, hν, hν, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun k ↦ lintegral_constZero_lt_top ν k⟩

/-- Hypotheses of `lower_bound_concentrated` (`cor:concentration`). -/
lemma lower_bound_concentrated_satisfiable :
    ∃ (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (π : TransferAlgorithm Bool)
      (ν ν' : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
        I = strictOneSidedMeanBand L) ∧
      IsConsistentOn I π ∧ (ν, ν') ∈ I ∧ IsSourceStrategy ρ ∧
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) ∧
      (ν a)[id] < bestMean ν ∧
      ((ν' a)[id] ≠ bestMean ν - L a ∨
        limsup (fun T : ℕ ↦
          (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop < ∞) ∧
      Tendsto (fun T : ℕ ↦
        (∫ ω, |(ρ T ω a : ℝ) - ∫ ω', (ρ T ω' a : ℝ) ∂(sourceMeasure ν')| ∂(sourceMeasure ν')) /
          Real.log T) atTop (𝓝 0) := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  let ν' := twoArmDirac (3 / 5) (3 / 10)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  have hbm : bestMean ν = 7 / 10 := bestMean_twoArmDirac (by norm_num)
  refine ⟨L, meanBand L, TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν',
    fun _ ↦ constSize 0, false, by simp, hL, Or.inl rfl,
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    fun _ ↦ isSizeRule_constSize 0, fun _ _ k ↦ lintegral_constZero_lt_top ν' k, ?_, ?_, ?_⟩
  · exact mem_meanBand_twoArmDirac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [L]) (by norm_num [L])
  · rw [hbm, twoArmDirac_mean_false]; norm_num
  · left; rw [hbm, twoArmDirac_mean_false]; norm_num [L]
  · simp [constSize]

/-- Hypotheses of `source_lower_bound_le` (`cor:source`(i)). -/
lemma source_lower_bound_le_satisfiable :
    ∃ (L : Bool → ℝ) (π : TransferAlgorithm Bool) (ν ν' : Kernel Bool ℝ) (aStar : Bool)
      (f : ℕ → ℕ) (g : ℕ → PriorStrategy Bool) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧ IsConsistent L π ∧ (ν, ν') ∈ meanBand L ∧
      (∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id]) ∧ a ≠ aStar ∧
      (ν' a)[id] ≤ (ν aStar)[id] - L a ∧
      limsup (fun T : ℕ ↦
        (∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
          ENNReal.ofReal (Real.log T)) atTop < ∞ := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  let ν' := twoArmDirac (3 / 5) (3 / 10)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  refine ⟨L, TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν', true,
    fun _ ↦ 0, fun _ ↦ PriorStrategy.constArm true, false, by simp, hL,
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    ?_, by decide, ?_, ?_⟩
  · exact mem_meanBand_twoArmDirac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [L]) (by norm_num [L])
  · intro k hk
    cases k
    · rw [twoArmDirac_mean_false, twoArmDirac_mean_true]; norm_num
    · exact absurd rfl hk
  · rw [twoArmDirac_mean_false, twoArmDirac_mean_true]; norm_num [L]
  · simp [PriorStrategy.counts_zero]

/-- Hypotheses of `source_lower_bound_gt` (`cor:source`(ii)). -/
lemma source_lower_bound_gt_satisfiable :
    ∃ (L : Bool → ℝ) (π : TransferAlgorithm Bool) (ν ν' : Kernel Bool ℝ) (aStar : Bool)
      (_f : ℕ → ℕ) (_g : ℕ → PriorStrategy Bool) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧ IsConsistent L π ∧ (ν, ν') ∈ meanBand L ∧
      (∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id]) ∧ a ≠ aStar ∧
      (ν aStar)[id] - L a < (ν' a)[id] := by
  let L : Bool → ℝ := fun _ ↦ 1 / 4
  let ν := twoArmDirac (7 / 10) (1 / 2)
  have hL : ∀ k : Bool, 0 < L k := fun _ ↦ by norm_num [L]
  refine ⟨L, TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, ν, ν, true,
    fun _ ↦ 0, fun _ ↦ PriorStrategy.constArm true, false, by simp, hL,
    klucb_isConsistentOn (fun _ hp ↦ ⟨hp.1, hp.2.1⟩), ?_,
    ?_, by decide, ?_⟩
  · exact mem_meanBand_self (fun k ↦ (hL k).le)
      (twoArmDirac_mem_unitBandits (by norm_num) (by norm_num))
  · intro k hk
    cases k
    · rw [twoArmDirac_mean_false, twoArmDirac_mean_true]; norm_num
    · exact absurd rfl hk
  · rw [twoArmDirac_mean_false, twoArmDirac_mean_true]; norm_num [L]

/-- Hypotheses of `drift_classes` (`lem:classes`). -/
lemma drift_classes_satisfiable :
    ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ k, 0 < L k :=
  ⟨fun _ ↦ 1, by simp, fun _ ↦ one_pos⟩

end Incognita.P008
