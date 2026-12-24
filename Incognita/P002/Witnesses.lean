/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftChecks
public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.P003.SourceIgnoring
public import Incognita.TransferBandits.LawDriftRate
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import Mathlib.Probability.Independence.InfinitePi

/-! # Joint satisfiability of the hypotheses of the frozen statements of P002

For each frozen statement `Incognita.Statements.P002.<name>`, the lemma
`Incognita.P002.<name>_satisfiable` gives an explicit instance satisfying all its hypotheses at
once (AGENTS.md §6.4). The instance: two arms `Bool`, the support `S = {0, 1}`, the mean gap
(`meanClass S`), the bounds `L ≡ 1`, the target `ν = ν'` with `ν true = δ_1` and
`ν false = δ_0` (so `μ⋆ = 1`, arm `true` optimal, arm `false` suboptimal), source sizes `N' ≡ 0`
and the rate `c = 0`. The hypothesis `π ∈ Cons(N')` is satisfied by the source-ignoring KL-UCB of
LMLExplore (`isLawConsistent_klucb`, from [INC-P003]'s `ofAlgorithm_isConsistent`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

/-- The support `{0, 1}`. -/
noncomputable abbrev S01 : Finset ℝ := {0, 1}

lemma S01_subset : ∀ y ∈ S01, y ∈ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> norm_num

lemma S01_card : 2 ≤ S01.card := by
  rw [S01, Finset.card_pair (by norm_num)]

lemma meanClass_isTestClass {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) :
    IsTestClass (meanClass S) := by
  refine ⟨Set.singleton_nonempty _, fun f hf y ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hf]
  exact hS y y.property

/-- The point `1` of `S01`. -/
noncomputable abbrev one01 : S01 := ⟨1, by simp⟩
/-- The point `0` of `S01`. -/
noncomputable abbrev zero01 : S01 := ⟨0, by simp⟩

/-- The instance `δ_1` on arm `true`, `δ_0` on arm `false`. -/
noncomputable abbrev nu01 : Kernel Bool ℝ :=
  Kernel.deterministic (fun b ↦ ((if b then one01 else zero01 : S01) : ℝ))
    (measurable_of_countable _)

lemma nu01_mem : nu01 ∈ supportBandits S01 Bool :=
  deterministic_mem_supportBandits _

lemma mean_nu01 (b : Bool) : (nu01 b)[id] = if b then 1 else 0 := by
  rw [Kernel.deterministic_apply, integral_dirac]
  cases b <;> simp

lemma bestMean_nu01 : bestMean nu01 = 1 := by
  unfold bestMean
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · rw [mean_nu01]; split_ifs <;> norm_num
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove true ?_
    rw [mean_nu01]; simp

lemma false_suboptimal : (nu01 false)[id] < bestMean nu01 := by
  rw [mean_nu01, bestMean_nu01]; norm_num

lemma true_optimal :
    ∃ i, (nu01 i)[id] = bestMean nu01 ∧
      ipm (meanClass S01) (lawVec S01 (nu01 i)) (lawVec S01 (nu01 i)) < (fun _ ↦ (1 : ℝ)) i :=
  ⟨true, by rw [mean_nu01, bestMean_nu01]; simp,
    by rw [ipm_self]; norm_num⟩

lemma nu01_mem_lawDriftClass :
    (nu01, nu01) ∈ lawDriftClass (meanClass S01) (fun _ : Bool ↦ (1 : ℝ)) :=
  self_mem_lawDriftClass (fun _ ↦ one_pos) nu01_mem

lemma tendsto_zero_div_log :
    Tendsto (fun T : ℕ ↦ (((fun _ _ ↦ 0 : ℕ → Bool → ℕ) T false : ℕ) : ℝ) / Real.log T) atTop
      (𝓝 0) := by
  simp

lemma limsup_zero_div_log :
    limsup (fun T : ℕ ↦ ((((fun _ _ ↦ 0 : ℕ → Bool → ℕ) T false : ℕ) : ℝ≥0∞) /
      ENNReal.ofReal (Real.log T))) atTop < ∞ := by
  simp

/-- Witness of `Cons(N')`: the source-ignoring learner of LMLExplore's KL-UCB belongs to
`Cons(N')` for every `S ⊆ [0,1]`, every `𝓕`, `L` and `N'`. -/
lemma isLawConsistent_klucb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (𝓕 : Set (S → ℝ)) (L : α → ℝ) (N' : ℕ → α → ℕ) :
    IsLawConsistent 𝓕 L N' (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) := by
  rcases lt_or_ge (Fintype.card α) 2 with hK | hK
  · -- one arm: no arm is suboptimal
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    intro ν _ _ k hk
    have hbest : bestMean ν = (ν k)[id] := by
      exact le_antisymm (ciSup_le fun j ↦ by rw [Subsingleton.elim j k])
        (le_ciSup (f := fun j ↦ (ν j)[id]) (Set.finite_range _).bddAbove k)
    exact absurd hk (by rw [hbest]; exact lt_irrefl _)
  · exact isLawConsistent_of_isConsistent_one hS N'
      (Incognita.P003.ofAlgorithm_isConsistent hK Relations.isConsistentOnUnit_klucb).1

lemma card_bool : 2 ≤ Fintype.card Bool := by simp

/-- Hypotheses of `upper_bound_klucb` (thm:main (i)). -/
lemma upper_bound_klucb_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧
      (∃ i, (ν i)[id] = bestMean ν ∧ ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i) ∧
      (ν a)[id] < bestMean ν :=
  ⟨S01, meanClass S01, fun _ ↦ 1, nu01, nu01, false, card_bool, S01_subset, S01_card,
    meanClass_isTestClass S01_subset, fun _ ↦ one_pos, nu01_mem, nu01_mem, true_optimal,
    false_suboptimal⟩

/-- Hypotheses of `upper_bound_transfer` (thm:main (ii)). -/
lemma upper_bound_transfer_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (a : Bool) (c : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧
      (∃ i, (ν i)[id] = bestMean ν ∧ ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i) ∧
      (ν a)[id] < bestMean ν ∧
      Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) :=
  ⟨S01, meanClass S01, fun _ ↦ 1, nu01, nu01, fun _ _ ↦ 0, false, 0, card_bool, S01_subset,
    S01_card, meanClass_isTestClass S01_subset, fun _ ↦ one_pos, nu01_mem, nu01_mem,
    true_optimal, false_suboptimal, tendsto_zero_div_log⟩

/-- Hypotheses of `lower_bound` (prop:lower). -/
lemma lower_bound_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (N' : ℕ → Bool → ℕ)
      (π : TransferAlgorithm Bool) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ IsLawConsistent 𝓕 L N' π ∧
      (ν, ν') ∈ lawDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞ :=
  ⟨S01, meanClass S01, fun _ ↦ 1, fun _ _ ↦ 0,
    TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb, nu01, nu01, false, card_bool,
    S01_subset, S01_card, meanClass_isTestClass S01_subset, fun _ ↦ one_pos,
    isLawConsistent_klucb S01_subset _ _ _, nu01_mem_lawDriftClass, false_suboptimal,
    limsup_zero_div_log⟩

/-- Hypotheses shared by the four statements of cor:optimal. -/
lemma optimal_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (c : Bool → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ (ν, ν') ∈ lawDriftClass 𝓕 L ∧
      (∀ k, (ν k)[id] < bestMean ν →
        Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) ∧
      (ν false)[id] < bestMean ν ∧
      IsLawConsistent 𝓕 L N' (TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb) :=
  ⟨S01, meanClass S01, fun _ ↦ 1, nu01, nu01, fun _ _ ↦ 0, fun _ ↦ 0, card_bool, S01_subset,
    S01_card, meanClass_isTestClass S01_subset, fun _ ↦ one_pos, nu01_mem_lawDriftClass,
    fun _ _ ↦ by simp, false_suboptimal, isLawConsistent_klucb S01_subset _ _ _⟩

/-- Hypotheses of `optimal_isLawConsistent` (cor:optimal, first claim). -/
lemma optimal_isLawConsistent_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (c : Bool → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ (ν, ν') ∈ lawDriftClass 𝓕 L ∧
      ∀ k, (ν k)[id] < bestMean ν →
        Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k)) := by
  obtain ⟨S, 𝓕, L, ν, ν', N', c, h1, h2, h3, h4, h5, h6, h7, -⟩ := optimal_satisfiable
  exact ⟨S, 𝓕, L, ν, ν', N', c, h1, h2, h3, h4, h5, h6, h7⟩

/-- Hypotheses of `optimal_tendsto_pulls` (cor:optimal, second claim). -/
lemma optimal_tendsto_pulls_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (c : Bool → ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ (ν, ν') ∈ lawDriftClass 𝓕 L ∧
      (∀ k, (ν k)[id] < bestMean ν →
        Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) ∧
      (ν a)[id] < bestMean ν := by
  obtain ⟨S, 𝓕, L, ν, ν', N', c, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := optimal_satisfiable
  exact ⟨S, 𝓕, L, ν, ν', N', c, false, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Hypotheses of `optimal_tendsto_regret` (cor:optimal, third claim). -/
lemma optimal_tendsto_regret_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (c : Bool → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ (ν, ν') ∈ lawDriftClass 𝓕 L ∧
      ∀ k, (ν k)[id] < bestMean ν →
        Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k)) :=
  optimal_isLawConsistent_satisfiable

/-- Hypotheses of `optimal_regret_lower` (cor:optimal, fourth claim). -/
lemma optimal_regret_lower_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ)
      (N' : ℕ → Bool → ℕ) (c : Bool → ℝ) (π : TransferAlgorithm Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ (ν, ν') ∈ lawDriftClass 𝓕 L ∧
      (∀ k, (ν k)[id] < bestMean ν →
        Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) ∧
      IsLawConsistent 𝓕 L N' π := by
  obtain ⟨S, 𝓕, L, ν, ν', N', c, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := optimal_satisfiable
  exact ⟨S, 𝓕, L, ν, ν', N', c, _, h1, h2, h3, h4, h5, h6, h7, h9⟩

/-! ### The instance of the structure results

The support `S = {0, 1/2, 1}`, the instance `ν = ν'` with `ν true = δ_{1/2}` and
`ν false = δ_0` (so `μ⋆ = 1/2 < 1 = x_max`, arm `false` suboptimal), the bounds `L ≡ 1` (then
`K'_0 = 0`) or `L ≡ 1/4` (for prop:criteria and prop:tv (a)), the mean gap as `d`, and `c = 1`.
With `L ≡ 1/4` both projections of `δ_0` are in the binding case (`isKLProj_single_zero`):
`Q⋆ = ½ δ_0 + ½ δ_1` at the level `μ⋆ = 1/2` and `Q'⋆ = ¾ δ_0 + ¼ δ_1` at the level
`μ⋆ - L = 1/4`, so `K'_0 = log (4/3) ∈ (0, 1)` and `c = 1` has `c K'_0 < 1`. -/

/-- The support `{0, 1/2, 1}`. -/
noncomputable abbrev S3 : Finset ℝ := {0, 1 / 2, 1}

lemma S3_subset : ∀ y ∈ S3, y ∈ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> norm_num

lemma S3_card : 2 ≤ S3.card := by
  rw [S3, Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  norm_num

lemma S3_nonempty : S3.Nonempty := ⟨0, by simp⟩

/-- The point `1/2` of `S3`. -/
noncomputable abbrev half3 : S3 := ⟨1 / 2, by simp⟩
/-- The point `0` of `S3`. -/
noncomputable abbrev zero3 : S3 := ⟨0, by simp⟩

/-- The instance `δ_{1/2}` on arm `true`, `δ_0` on arm `false`. -/
noncomputable abbrev nu3 : Kernel Bool ℝ :=
  Kernel.deterministic (fun b ↦ ((if b then half3 else zero3 : S3) : ℝ))
    (measurable_of_countable _)

lemma nu3_mem : nu3 ∈ supportBandits S3 Bool :=
  deterministic_mem_supportBandits _

lemma mean_nu3 (b : Bool) : (nu3 b)[id] = if b then 1 / 2 else 0 := by
  rw [Kernel.deterministic_apply, integral_dirac]
  cases b <;> simp

lemma bestMean_nu3 : bestMean nu3 = 1 / 2 := by
  unfold bestMean
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · rw [mean_nu3]; split_ifs <;> norm_num
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove true ?_
    rw [mean_nu3]; simp

lemma false_suboptimal3 : (nu3 false)[id] < bestMean nu3 := by
  rw [mean_nu3, bestMean_nu3]; norm_num

lemma bestMean_lt_max3 : bestMean nu3 < S3.max' S3_nonempty := by
  rw [bestMean_nu3]
  exact lt_of_lt_of_le (by norm_num) (S3.le_max' 1 (by simp))

lemma mean_cond3 : (nu3 false)[id] ≤ bestMean nu3 + (fun _ : Bool ↦ (1 : ℝ)) false := by
  rw [mean_nu3, bestMean_nu3]; norm_num

lemma lawVec_nu3_false : lawVec S3 (nu3 false) = Pi.single zero3 1 := by
  simp only [Kernel.deterministic_apply, Bool.false_eq_true, ↓reduceIte]
  exact lawVec_dirac zero3

/-- The point `1` of `S3`. -/
noncomputable abbrev one3 : S3 := ⟨1, by simp⟩

lemma S3_le : ∀ y ∈ S3, y ≤ 1 := fun y hy ↦ (S3_subset y hy).2

/-- `c K_S(δ_0, ℓ) < 1` for `c = 1` and `ℓ ∈ [0, b/2)`, on a support `S ⊆ (-∞, b]` containing `0`
and `b > 0`: then `K_S(δ_0, ℓ) = log (1 / (1 - ℓ/b)) < log 2 < 1`. -/
lemma one_mul_vecKs_single_zero_lt_one {S : Finset ℝ} {b : ℝ}
    (hS : ∀ y ∈ S, y ≤ b) {y₀ y₁ : S} (hy₀ : (y₀ : ℝ) = 0) (hy₁ : (y₁ : ℝ) = b) {ℓ : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ < b / 2) : ENNReal.ofReal 1 * vecKs S (Pi.single y₀ 1) ℓ < 1 := by
  have hb : 0 < b := by linarith
  rw [ENNReal.ofReal_one, one_mul, vecKs_single_zero hS hy₀ hy₁ hℓ0 (by linarith),
    ENNReal.ofReal_lt_one]
  have ht : ℓ / b < 1 / 2 := by rw [div_lt_iff₀ hb]; linarith
  have hpos : 0 < 1 - ℓ / b := by linarith
  have hx : 1 / (1 - ℓ / b) < 2 := by rw [div_lt_iff₀ hpos]; linarith
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 - ℓ / b))]

/-- The drift bound `1/4` of the instance on `S3`: `μ⋆ - L = 1/4`. -/
lemma level3 : bestMean nu3 - (fun _ : Bool ↦ (1 / 4 : ℝ)) false = 1 / 4 := by
  rw [bestMean_nu3]; norm_num

/-- `Q⋆ = ½ δ_0 + ½ δ_1`, the projection of `ν_false = δ_0` at the level `μ⋆ = 1/2` on `S3`. -/
lemma isKLProj_Q3 : IsKLProj (lawVec S3 (nu3 false)) (bestMean nu3)
    (Pi.single zero3 (1 - 1 / 2 / 1) + Pi.single one3 (1 / 2 / 1)) := by
  rw [lawVec_nu3_false, bestMean_nu3]
  exact isKLProj_single_zero S3_le rfl rfl (by norm_num) (by norm_num)

/-- `Q'⋆ = ¾ δ_0 + ¼ δ_1`, the projection of `ν'_false = δ_0` at the level `μ⋆ - L = 1/4` on
`S3`. -/
lemma isKLProj_Q3' :
    IsKLProj (lawVec S3 (nu3 false)) (bestMean nu3 - (fun _ : Bool ↦ (1 / 4 : ℝ)) false)
      (Pi.single zero3 (1 - 1 / 4 / 1) + Pi.single one3 (1 / 4 / 1)) := by
  rw [lawVec_nu3_false, level3]
  exact isKLProj_single_zero S3_le rfl rfl (by norm_num) (by norm_num)

/-- `K'_0 = log (4/3) < 1` on `S3` with `L ≡ 1/4`, so `c = 1` has `c K'_0 < 1`. -/
lemma K0P3_lt : ENNReal.ofReal 1 *
    vecKs S3 (lawVec S3 (nu3 false)) (bestMean nu3 - (fun _ : Bool ↦ (1 / 4 : ℝ)) false) < 1 := by
  rw [lawVec_nu3_false, level3]
  exact one_mul_vecKs_single_zero_lt_one S3_le rfl (y₁ := one3) rfl (by norm_num)
    (by norm_num)

/-- `K'_0 = log (4/3) > 0` on `S3` with `L ≡ 1/4`. -/
lemma K0P3_pos :
    0 < vecKs S3 (lawVec S3 (nu3 false)) (bestMean nu3 - (fun _ : Bool ↦ (1 / 4 : ℝ)) false) := by
  rw [lawVec_nu3_false, level3]
  exact vecKs_single_zero_pos S3_le rfl (by norm_num) (by norm_num)

lemma mean_cond3' : (nu3 false)[id] ≤ bestMean nu3 + (fun _ : Bool ↦ (1 / 4 : ℝ)) false := by
  rw [mean_nu3, bestMean_nu3]; norm_num

lemma pair_subset3 : ({0, 1} : Finset ℝ) ⊆ S3 := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> simp

lemma carried01 : nu3 false ({0, 1} : Set ℝ)ᶜ = 0 := by
  rw [Kernel.deterministic_apply,
    Measure.dirac_apply' _ ((Set.finite_singleton (1 : ℝ)).insert 0).measurableSet.compl]
  simp

/-- Hypotheses of `order_mean` (prop:order (a)). -/
lemma order_mean_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      (ν' a)[id] ≤ bestMean ν + L a :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, mean_cond3⟩

/-- Hypotheses of `order_le_mean` (prop:order (b)). -/
lemma order_le_mean_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      IsTestClass 𝓕 ∧ HasMeanProperty 𝓕 :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, meanClass S3, card_bool, S3_subset, S3_card, fun _ ↦
    one_pos, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, meanClass_isTestClass S3_subset,
    hasMeanProperty_meanClass⟩

/-- Hypotheses of `order_chain` (prop:order (c)). -/
lemma order_chain_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3⟩

/-- Hypotheses of `criteria_gain_over_mean` (prop:criteria (a)), with the premises of its
conclusion: the projections `Q⋆ = ½ δ_0 + ½ δ_1` and `Q'⋆ = ¾ δ_0 + ¼ δ_1` (both in the binding
case, `L ≡ 1/4`, `K'_0 = log (4/3)`) and `c = 1`, with `c K'_0 < 1`. -/
lemma criteria_gain_over_mean_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)) (c : ℝ) (Q Q' : S → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      IsTestClass 𝓕 ∧ HasMeanProperty 𝓕 ∧ (ν' a)[id] ≤ bestMean ν + L a ∧ 0 < c ∧
      ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 ∧
      IsKLProj (lawVec S (ν a)) (bestMean ν) Q ∧ IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' :=
  ⟨S3, S3_nonempty, fun _ ↦ 1 / 4, nu3, nu3, false, meanClass S3, 1, _, _, card_bool, S3_subset,
    S3_card, fun _ ↦ by norm_num, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3,
    meanClass_isTestClass S3_subset, hasMeanProperty_meanClass, mean_cond3', one_pos, K0P3_lt,
    isKLProj_Q3, isKLProj_Q3'⟩

/-- Hypotheses of `criteria_source_helps` (prop:criteria (b)), with the projection
`Q⋆ = ½ δ_0 + ½ δ_1` of its conclusion. -/
lemma criteria_source_helps_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)) (c : ℝ) (Q : S → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      IsTestClass 𝓕 ∧ 0 < c ∧ IsKLProj (lawVec S (ν a)) (bestMean ν) Q :=
  ⟨S3, S3_nonempty, fun _ ↦ 1 / 4, nu3, nu3, false, meanClass S3, 1, _, card_bool, S3_subset,
    S3_card, fun _ ↦ by norm_num, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3,
    meanClass_isTestClass S3_subset, one_pos, isKLProj_Q3⟩

/-- Hypotheses of `criteria_source_helps_mean` (prop:criteria (b), mean gap). -/
lemma criteria_source_helps_mean_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (c : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ 0 < c :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, 1, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, one_pos⟩

/-- Hypotheses of `threshold_iff` (prop:threshold (a)). -/
lemma threshold_iff_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ IsTestClass 𝓕 :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, meanClass S3, card_bool, S3_subset, S3_card, fun _ ↦
    one_pos, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, meanClass_isTestClass S3_subset⟩

/-- Hypotheses of `threshold_mean_w1` (prop:threshold (b)). -/
lemma threshold_mean_w1_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3⟩

/-- Hypotheses of `threshold_tv` (prop:threshold (c)). -/
lemma threshold_tv_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3⟩

/-- Hypotheses of `threshold_attained` (prop:threshold, the definitions of `ω_d` and `G^d`): those
of `threshold_iff`. -/
lemma threshold_attained_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ IsTestClass 𝓕 :=
  threshold_iff_satisfiable

/-- Hypotheses of `threshold_tv_attained` (prop:threshold (c)): those of `threshold_tv`. -/
lemma threshold_tv_attained_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne :=
  threshold_tv_satisfiable

/-- Hypotheses of `bernoulli_no_gain` (prop:bernoulli). -/
lemma bernoulli_no_gain_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      (ν' a)[id] ≤ bestMean ν + L a ∧ {0, 1} ⊆ S ∧ ν a ({0, 1} : Set ℝ)ᶜ = 0 ∧
      ν' a ({0, 1} : Set ℝ)ᶜ = 0 ∧ IsTestClass 𝓕 ∧ HasMeanProperty 𝓕 :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, meanClass S3, card_bool, S3_subset, S3_card, fun _ ↦
    one_pos, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, mean_cond3, pair_subset3,
    carried01, carried01, meanClass_isTestClass S3_subset, hasMeanProperty_meanClass⟩

/-- Hypotheses of `w1_no_gain` (prop:w1). -/
lemma w1_no_gain_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ ν' a = ν a :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, card_bool, S3_subset, S3_card, fun _ ↦ one_pos,
    nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, rfl⟩

/-- Hypotheses of `tv_projections` (prop:tv (a)), with the projections `Q⋆ = ½ δ_0 + ½ δ_1` and
`Q'⋆ = ¾ δ_0 + ¼ δ_1` of its conclusion. -/
lemma tv_projections_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (Q Q' : S → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a) ∧
      IsKLProj (lawVec S (ν a)) (bestMean ν) Q ∧ IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' :=
  ⟨S3, S3_nonempty, fun _ ↦ 1 / 4, nu3, nu3, false, _, _, card_bool, S3_subset, S3_card, fun _ ↦ by
    norm_num, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, K0P3_pos, isKLProj_Q3,
    isKLProj_Q3'⟩

/-! ### The instance of prop:tv (b)

The support `S = {0, 1/4, 1/2}` (so `x_max - x_min = 1/2 < 1`), the instance `ν = ν'` with
`ν true = δ_{1/4}` and `ν false = δ_0` (so `μ⋆ = 1/4 < 1/2 = x_max`), the bounds `L ≡ 1/8`. The
projections of `δ_0` are `Q⋆ = ½ δ_0 + ½ δ_{1/2}` (level `1/4`) and `Q'⋆ = ¾ δ_0 + ¼ δ_{1/2}`
(level `1/8`), so `K'_0 = log (4/3) ∈ (0, 1)` and `c = 1` has `c K'_0 < 1`. -/

/-- The support `{0, 1/4, 1/2}`. -/
noncomputable abbrev S4 : Finset ℝ := {0, 1 / 4, 1 / 2}

lemma S4_subset : ∀ y ∈ S4, y ∈ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> norm_num

lemma S4_le : ∀ y ∈ S4, y ≤ 1 / 2 := by
  intro y hy
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> norm_num

lemma S4_card : 2 ≤ S4.card := by
  rw [S4, Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  norm_num

lemma S4_nonempty : S4.Nonempty := ⟨0, by simp⟩

lemma S4_max : S4.max' S4_nonempty = 1 / 2 :=
  le_antisymm (S4.max'_le _ _ S4_le) (S4.le_max' _ (by simp))

lemma S4_min : S4.min' S4_nonempty = 0 := by
  refine le_antisymm (S4.min'_le _ (by simp)) (S4.le_min' _ _ fun y hy ↦ (S4_subset y hy).1)

/-- The point `1/4` of `S4`. -/
noncomputable abbrev quarter4 : S4 := ⟨1 / 4, by simp⟩
/-- The point `1/2` of `S4`. -/
noncomputable abbrev half4 : S4 := ⟨1 / 2, by simp⟩
/-- The point `0` of `S4`. -/
noncomputable abbrev zero4 : S4 := ⟨0, by simp⟩

/-- The instance `δ_{1/4}` on arm `true`, `δ_0` on arm `false`. -/
noncomputable abbrev nu4 : Kernel Bool ℝ :=
  Kernel.deterministic (fun b ↦ ((if b then quarter4 else zero4 : S4) : ℝ))
    (measurable_of_countable _)

lemma nu4_mem : nu4 ∈ supportBandits S4 Bool :=
  deterministic_mem_supportBandits _

lemma mean_nu4 (b : Bool) : (nu4 b)[id] = if b then 1 / 4 else 0 := by
  rw [Kernel.deterministic_apply, integral_dirac]
  cases b <;> simp

lemma bestMean_nu4 : bestMean nu4 = 1 / 4 := by
  unfold bestMean
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · rw [mean_nu4]; split_ifs <;> norm_num
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove true ?_
    rw [mean_nu4]; simp

lemma lawVec_nu4_false : lawVec S4 (nu4 false) = Pi.single zero4 1 := by
  simp only [Kernel.deterministic_apply, Bool.false_eq_true, ↓reduceIte]
  exact lawVec_dirac zero4

lemma level4 : bestMean nu4 - (fun _ : Bool ↦ (1 / 8 : ℝ)) false = 1 / 8 := by
  rw [bestMean_nu4]; norm_num

/-- Hypotheses of `tv_strict_gain` (prop:tv (b)), with the premises of its conclusion: the
projections `Q⋆ = ½ δ_0 + ½ δ_{1/2}` and `Q'⋆ = ¾ δ_0 + ¼ δ_{1/2}`, the first disjunct
`x_max - x_min = 1/2 < 1`, and `c = 1` with `c K'_0 = log (4/3) < 1`. -/
lemma tv_strict_gain_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (Q Q' : S → ℝ) (c : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧
      0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a) ∧
      IsKLProj (lawVec S (ν a)) (bestMean ν) Q ∧ IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' ∧
      (S.max' hSne - S.min' hSne < 1 ∨
        ∃ y : S, S.min' hSne < y ∧ (y : ℝ) < S.max' hSne ∧ Q y ≠ Q' y) ∧
      0 < c ∧ ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 := by
  refine ⟨S4, S4_nonempty, fun _ ↦ 1 / 8, nu4, nu4, false,
    Pi.single zero4 (1 - 1 / 4 / (1 / 2)) + Pi.single half4 (1 / 4 / (1 / 2)),
    Pi.single zero4 (1 - 1 / 8 / (1 / 2)) + Pi.single half4 (1 / 8 / (1 / 2)), 1, card_bool,
    S4_subset, S4_card, fun _ ↦ by norm_num, nu4_mem, nu4_mem, ?_, ?_, ?_, ?_, ?_, ?_, one_pos, ?_⟩
  · rw [mean_nu4, bestMean_nu4]; norm_num
  · rw [bestMean_nu4, S4_max]; norm_num
  · rw [lawVec_nu4_false, level4]
    exact vecKs_single_zero_pos S4_le rfl (by norm_num) (by norm_num)
  · rw [lawVec_nu4_false, bestMean_nu4]
    exact isKLProj_single_zero S4_le rfl rfl (by norm_num) (by norm_num)
  · rw [lawVec_nu4_false, level4]
    exact isKLProj_single_zero S4_le rfl rfl (by norm_num) (by norm_num)
  · left
    rw [S4_max, S4_min]
    norm_num
  · rw [lawVec_nu4_false, level4]
    exact one_mul_vecKs_single_zero_lt_one S4_le rfl (y₁ := half4) rfl (by norm_num)
      (by norm_num)

/-! ### The instance of prop:tv (c)

The support `S = {0, 1/8, 1/4, 1/2, 1}`, the instance `ν = ν'` with `ν true = δ_{1/2}` and
`ν false = (δ_{1/8} + δ_{1/4}) / 2` (two interior atoms, mean `3/16`), the bounds `L ≡ 1/8`: then
`μ⋆ - L = 3/8 > 1/4`, so `K'_0 > 0` (`vecKs_pos_of_support_le`). -/

/-- The support `{0, 1/8, 1/4, 1/2, 1}`. -/
noncomputable abbrev S5 : Finset ℝ := {0, 1 / 8, 1 / 4, 1 / 2, 1}

lemma S5_subset : ∀ y ∈ S5, y ∈ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma S5_card : 2 ≤ S5.card := by
  calc 2 = ({0, 1} : Finset ℝ).card := (Finset.card_pair (by norm_num)).symm
    _ ≤ S5.card := Finset.card_le_card (by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp)

lemma S5_nonempty : S5.Nonempty := ⟨0, by simp⟩

/-- The law `(δ_{1/8} + δ_{1/4}) / 2`. -/
noncomputable abbrev mix5 : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 / 8 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 / 4 : ℝ)

lemma isProbabilityMeasure_mix5 : IsProbabilityMeasure mix5 :=
  ⟨by simp [mix5, ENNReal.inv_two_add_inv_two]⟩

/-- The instance `δ_{1/2}` on arm `true`, `(δ_{1/8} + δ_{1/4}) / 2` on arm `false`. -/
noncomputable abbrev nu5 : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b ↦ if b then Measure.dirac (1 / 2 : ℝ) else mix5

lemma nu5_apply (b : Bool) : nu5 b = if b then Measure.dirac (1 / 2 : ℝ) else mix5 := rfl

lemma isMarkovKernel_nu5 : IsMarkovKernel nu5 := by
  refine ⟨fun b ↦ ?_⟩
  rw [nu5_apply]
  cases b
  · exact isProbabilityMeasure_mix5
  · simp only [↓reduceIte]
    infer_instance

lemma nu5_mem : nu5 ∈ supportBandits S5 Bool := by
  refine ⟨isMarkovKernel_nu5, fun b ↦ ?_⟩
  rw [nu5_apply]
  cases b
  · simp [mix5]
  · simp

lemma mean_nu5 (b : Bool) : (nu5 b)[id] = if b then 1 / 2 else 3 / 16 := by
  rw [nu5_apply]
  cases b
  · have hi : ∀ x : ℝ, Integrable id ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) :=
      fun x ↦ (integrable_dirac (by simp)).smul_measure (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, mix5]
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  · simp

lemma bestMean_nu5 : bestMean nu5 = 1 / 2 := by
  unfold bestMean
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · rw [mean_nu5]; split_ifs <;> norm_num
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove true ?_
    rw [mean_nu5]; simp

lemma lawVec_nu5_mem : lawVec S5 (nu5 false) ∈ probVecs S5 := by
  have := isProbabilityMeasure_mix5
  exact lawVec_mem_probVecs (nu5_mem.2 false)

lemma lawVec_nu5_supp : ∀ y : S5, 0 < lawVec S5 (nu5 false) y → (y : ℝ) ≤ 1 / 4 := by
  intro y hy
  by_contra h
  have h8 : (1 / 8 : ℝ) ≠ y := by intro e; rw [← e] at h; norm_num at h
  have h4 : (1 / 4 : ℝ) ≠ y := by intro e; rw [← e] at h; norm_num at h
  have h0 : nu5 false {(y : ℝ)} = 0 := by
    rw [nu5_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, mix5, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (show (1 / 8 : ℝ) ∉ ({(y : ℝ)} : Set ℝ) from
        fun e ↦ h8 (Set.mem_singleton_iff.mp e)),
      Set.indicator_of_notMem (show (1 / 4 : ℝ) ∉ ({(y : ℝ)} : Set ℝ) from
        fun e ↦ h4 (Set.mem_singleton_iff.mp e)), smul_zero, add_zero]
  unfold lawVec at hy
  rw [h0] at hy
  simp at hy

lemma K0P5_pos :
    0 < vecKs S5 (lawVec S5 (nu5 false)) (bestMean nu5 - (fun _ : Bool ↦ (1 / 8 : ℝ)) false) := by
  rw [bestMean_nu5]
  exact vecKs_pos_of_support_le S5_subset lawVec_nu5_mem (b := 1 / 4) (by norm_num)
    lawVec_nu5_supp

/-- Hypotheses of `tv_strict_gain_self` (prop:tv (c)). -/
lemma tv_strict_gain_self_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ 0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a) ∧
      ν' a = ν a ∧
      ∃ y z : ℝ, y ≠ z ∧ S.min' hSne < y ∧ y < S.max' hSne ∧
        S.min' hSne < z ∧ z < S.max' hSne ∧ 0 < ν a {y} ∧ 0 < ν a {z} := by
  have hmin : S5.min' S5_nonempty < 1 / 8 := (S5.min'_le 0 (by simp)).trans_lt (by norm_num)
  have hmax : (1 / 2 : ℝ) < S5.max' S5_nonempty :=
    lt_of_lt_of_le (by norm_num) (S5.le_max' 1 (by simp))
  refine ⟨S5, S5_nonempty, fun _ ↦ 1 / 8, nu5, nu5, false, card_bool, S5_subset, S5_card,
    fun _ ↦ by norm_num, nu5_mem, nu5_mem, ?_, ?_, K0P5_pos, rfl, 1 / 8, 1 / 4, by norm_num,
    hmin, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [mean_nu5, bestMean_nu5]; norm_num
  · rw [bestMean_nu5]; exact hmax
  · rw [nu5_apply]; simp [mix5, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · rw [nu5_apply]; simp [mix5, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-! ### The instance of the lemmas on the simplex

The support `S3 = {0, 1/2, 1}`, the mean gap as `d`, every law `δ_0`, the drift bound `l = 1`, the
level `μ = 1/2` (`m(δ_0) = 0 < 1/2 < 1 = x_max`) and `c = 0`. -/

/-- The law `δ_0` on `S3`. -/
noncomputable abbrev delta3 : S3 → ℝ := Pi.single zero3 1

lemma delta3_mem : delta3 ∈ probVecs S3 := single_mem_probVecs _

lemma vecMean_delta3 : vecMean delta3 = 0 := by
  rw [vecMean_single]; simp

lemma half_lt_max3 : (1 / 2 : ℝ) < S3.max' S3_nonempty :=
  lt_of_lt_of_le (by norm_num) (S3.le_max' 1 (by simp))

lemma meanClass3 : IsTestClass (meanClass S3) := meanClass_isTestClass S3_subset

/-- Hypotheses of `ipm_pseudometric` (lem:ipm (a)). -/
lemma ipm_pseudometric_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (q q' r : S → ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧
      q ∈ probVecs S ∧ q' ∈ probVecs S ∧ r ∈ probVecs S :=
  ⟨S3, meanClass S3, delta3, delta3, delta3, S3_subset, S3_card, meanClass3, delta3_mem,
    delta3_mem, delta3_mem⟩

/-- Hypotheses of `ipm_convex` (lem:ipm (b)). -/
lemma ipm_convex_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (q q' r r' : S → ℝ) (τ : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧
      q ∈ probVecs S ∧ q' ∈ probVecs S ∧ r ∈ probVecs S ∧ r' ∈ probVecs S ∧
      τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨S3, meanClass S3, delta3, delta3, delta3, delta3, 0, S3_subset, S3_card, meanClass3,
    delta3_mem, delta3_mem, delta3_mem, delta3_mem, by norm_num⟩

/-- Hypotheses of `ipm_tv` (lem:ipm (c)). -/
lemma ipm_tv_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (q q' : S → ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧
      q ∈ probVecs S ∧ q' ∈ probVecs S :=
  ⟨S3, meanClass S3, delta3, delta3, S3_subset, S3_card, meanClass3, delta3_mem, delta3_mem⟩

/-- Hypotheses of `ipm_continuous` (lem:ipm (d)). -/
lemma ipm_continuous_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 :=
  ⟨S3, meanClass S3, S3_subset, S3_card, meanClass3⟩

/-- The increasing enumeration `0 < 1` of `S01`. -/
noncomputable def enum01 : Fin 2 → S01 := ![zero01, one01]

/-- Hypotheses of `ipm_order_abel` (lem:ipm-order, Abel identity). -/
lemma ipm_order_abel_satisfiable :
    ∃ (S : Finset ℝ) (M : ℕ) (e : Fin (M + 1) → S) (q q' : S → ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ StrictMono (fun i ↦ (e i : ℝ)) ∧
      Function.Surjective e ∧ q ∈ probVecs S ∧ q' ∈ probVecs S := by
  refine ⟨S01, 1, enum01, Pi.single zero01 1, Pi.single zero01 1, S01_subset, S01_card, ?_, ?_,
    single_mem_probVecs _, single_mem_probVecs _⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    simp [enum01]
  · rintro ⟨y, hy⟩
    simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Hypotheses of `ipm_order` (lem:ipm-order, order) and of `lsc_vecKL` (lem:lsc (a)). -/
lemma ipm_order_satisfiable :
    ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card :=
  ⟨S3, S3_subset, S3_card⟩

/-- Hypotheses of `lsc_vecKL` (lem:lsc (a)). -/
lemma lsc_vecKL_satisfiable :
    ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card :=
  ipm_order_satisfiable

/-- Hypotheses of `lsc_inf` (lem:lsc (b)): `𝒳 = 𝒵 = Unit` and `h = 0`. -/
lemma lsc_inf_satisfiable :
    ∃ h : Unit × Unit → EReal, LowerSemicontinuous h ∧ ∀ p, h p ≠ ⊥ :=
  ⟨fun _ ↦ 0, lowerSemicontinuous_const, fun _ ↦ EReal.zero_ne_bot⟩

/-- [INC-P002, lem:lsc (b)] as printed, without `𝒵` nonempty, is false (errata `E1`): over the
empty space `𝒵` the infimum is `∞` and no point attains it. (Not named `lsc_inf_false`: the frozen
`Incognita.Statements.P002.lsc_inf` carries the hypothesis `[Nonempty Z]` and is not refuted.) -/
lemma lsc_inf_empty_fails :
    ¬ ∀ h : Unit × Empty → EReal, LowerSemicontinuous h → (∀ p, h p ≠ ⊥) →
      ∀ θ : Unit, ∃ z : Empty, h (θ, z) = ⨅ z' : Empty, h (θ, z') := fun H ↦
  (H (fun _ ↦ 0) lowerSemicontinuous_const (fun _ ↦ EReal.zero_ne_bot) ()).elim
    fun z _ ↦ z.elim

/-- Hypotheses of `projection` (lem:projection, binding case): `ρ = δ_0`, `ℓ = 1/2`. -/
lemma projection_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (ρ : S → ℝ) (ℓ : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ ρ ∈ probVecs S ∧ vecMean ρ < ℓ ∧
      ℓ < S.max' hSne :=
  ⟨S3, S3_nonempty, delta3, 1 / 2, S3_subset, S3_card, delta3_mem,
    by rw [vecMean_delta3]; norm_num, half_lt_max3⟩

/-- Hypotheses of `projection_of_le` (lem:projection, case `ℓ ≤ m(ρ)`): `ρ = δ_0`, `ℓ = 0`. -/
lemma projection_of_le_satisfiable :
    ∃ (S : Finset ℝ) (ρ : S → ℝ) (ℓ : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ ρ ∈ probVecs S ∧ ℓ ≤ vecMean ρ :=
  ⟨S3, delta3, 0, S3_subset, S3_card, delta3_mem, by rw [vecMean_delta3]⟩

/-- Hypotheses of `lr_order` (lem:lr): `P = Q = δ_0`. -/
lemma lr_order_satisfiable :
    ∃ (S : Finset ℝ) (P Q : S → ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ P ∈ probVecs S ∧ Q ∈ probVecs S ∧
      ∀ y y' : S, (y : ℝ) < y' → P y' * Q y ≤ P y * Q y' :=
  ⟨S3, delta3, delta3, S3_subset, S3_card, delta3_mem, delta3_mem,
    fun _ _ _ ↦ (mul_comm _ _).le⟩

/-- Hypotheses of `programme_attained` (lem:J (a), (b)), `programme_concave` (lem:J (c)) and
`programme_tendsto_zero` (lem:J-zero). -/
lemma programme_attained_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (μ c : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧ 0 < l ∧
      r ∈ probVecs S ∧ r' ∈ probVecs S ∧ vecMean r < μ ∧ μ < S.max' hSne ∧ 0 ≤ c :=
  ⟨S3, S3_nonempty, meanClass S3, 1, delta3, delta3, 1 / 2, 0, S3_subset, S3_card, meanClass3,
    one_pos, delta3_mem, delta3_mem, by rw [vecMean_delta3]; norm_num, half_lt_max3, le_rfl⟩

/-- Hypotheses of `programme_concave` (lem:J (c)). -/
lemma programme_concave_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (μ c : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧ 0 < l ∧
      r ∈ probVecs S ∧ r' ∈ probVecs S ∧ vecMean r < μ ∧ μ < S.max' hSne ∧ 0 ≤ c :=
  programme_attained_satisfiable

/-- Hypotheses of `programme_tendsto_zero` (lem:J-zero). -/
lemma programme_tendsto_zero_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (μ c : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧ 0 < l ∧
      r ∈ probVecs S ∧ r' ∈ probVecs S ∧ vecMean r < μ ∧ μ < S.max' hSne ∧ 0 ≤ c :=
  programme_attained_satisfiable

/-- On `S3`, `J(2, 0; 1/2) ≥ 2 K_S(δ_0, 1/2) = 2 log 2 ≥ 1` for the instance `nu3`. -/
lemma one_le_programme3 :
    1 ≤ programme (meanClass S3) ((fun _ : Bool ↦ (1 : ℝ)) false) (lawVec S3 (nu3 false))
      (lawVec S3 (nu3 false)) (bestMean nu3) 2 0 := by
  refine le_trans ?_ ((le_add_self).trans (programme_add_mul_vecKs_le (meanClass S3) _ _ _ _
    le_rfl (by norm_num : (0 : ℝ) ≤ 2) 0))
  rw [lawVec_nu3_false, bestMean_nu3,
    vecKs_single_zero S3_le (y₁ := one3) rfl rfl (by norm_num) (by norm_num), sub_zero,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : (1 : ℝ) / (1 - 1 / 2 / 1) = 2 := by norm_num
  rw [h]
  linarith [Real.log_two_gt_d9]

/-- Hypotheses of `criterion_point` (lem:criterion-point): the instance `nu3` with `L ≡ 1`, the
mean gap, `c = 0` and `x₀ = 2`. -/
lemma criterion_point_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)) (c x₀ : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ IsTestClass 𝓕 ∧ 0 ≤ c ∧ 0 < x₀ ∧
      1 ≤ programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, meanClass S3, 0, 2, card_bool, S3_subset,
    S3_card, fun _ ↦ one_pos, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3, meanClass3,
    le_rfl, two_pos, one_le_programme3⟩

/-- Hypotheses of `kl_lower` (lem:kl-lower): `p = p̃ = 1/2`. -/
lemma kl_lower_satisfiable :
    ∃ p p' : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ p' ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num⟩

/-- Hypotheses of `weak_duality` (lem:weak-duality): `x = c = 1`, `μ = 0`, `λ = σ = 0`,
`g = id` (the function of the mean gap), `ζ = ζ' = 1`, so `φ = φ' = 1`. -/
lemma weak_duality_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (x c lam σ : ℝ) (g : S → ℝ)
      (ζ ζ' : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧ 0 < l ∧
      r ∈ probVecs S ∧ r' ∈ probVecs S ∧ 0 < x ∧ 0 < c ∧ 0 ≤ lam ∧ 0 ≤ σ ∧
      g ∈ convexHull ℝ (𝓕 ∪ (fun f ↦ 1 - f) '' 𝓕) ∧
      (∀ y : S, 0 < (σ * g y - lam * y) / x + ζ) ∧ (∀ y : S, 0 < ζ' - σ * g y / c) := by
  refine ⟨S3, meanClass S3, 1, delta3, delta3, 1, 1, 0, 0, fun y ↦ (y : ℝ), 1, 1, S3_subset,
    S3_card, meanClass3, one_pos, delta3_mem, delta3_mem, one_pos, one_pos, le_rfl, le_rfl,
    subset_convexHull ℝ _ (Or.inl rfl), fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-! ### The lemmas of the proof of thm:main

For the lemmas on i.i.d. draws (lem:types, lem:deviation, lem:source): the support `{0, 1}`, the
law `P = δ_0` (the law of arm `false` of `nu01`), and the coordinates `X j ω = ω j` of the product
space `ℝ^ℕ` under `P^{⊗ℕ}`. For the lemmas of the game (def:proof-notation): the instance of
`upper_bound_klucb_satisfiable` (arm `i⋆ = true`, `a = false`, `Δ_a = 1`) with `ε = 1/2`; for
lem:sub-constant, the instance `nu3` (`μ⋆ = 1/2 < 1 = x_max`) with the sizes `N'(T) = ⌈log T⌉`
(`c_a = 1`). -/

/-- The draws of the lemmas on i.i.d. samples: the coordinates of `ℝ^ℕ` under `δ_0^{⊗ℕ}`. -/
lemma iid_satisfiable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : Measure ℝ) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑S01 : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ := by
  have := nu01_mem.1
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ ↦ nu01 false, nu01 false,
    fun j ω ↦ ω j, inferInstance, inferInstance, nu01_mem.2 false,
    fun j ↦ measurable_pi_apply j, fun j ↦ Measure.infinitePi_map_eval _ j,
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id⟩

/-- Hypotheses of `types` (lem:types): `n = 1`. -/
lemma types_satisfiable :
    ∃ (S : Finset ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : Measure ℝ)
      (X : ℕ → Ω → ℝ) (n : ℕ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsProbabilityMeasure μ ∧
      IsProbabilityMeasure P ∧ P (↑S : Set ℝ)ᶜ = 0 ∧ (∀ j, Measurable (X j)) ∧
      (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ ∧ 1 ≤ n := by
  obtain ⟨Ω, mΩ, μ, P, X, h⟩ := iid_satisfiable
  exact ⟨S01, Ω, mΩ, μ, P, X, 1, S01_subset, S01_card, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2, le_rfl⟩

/-- Hypotheses of `deviation` (lem:deviation): the mean gap, `ε = ϱ = 1`. -/
lemma deviation_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Measure ℝ) (X : ℕ → Ω → ℝ) (ε ϱ : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑S : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ ∧
      0 < ε ∧ ε ≤ 1 ∧ 0 < ϱ ∧ ϱ ≤ 1 := by
  obtain ⟨Ω, mΩ, μ, P, X, h⟩ := iid_satisfiable
  exact ⟨S01, meanClass S01, Ω, mΩ, μ, P, X, 1, 1, S01_subset, S01_card,
    meanClass_isTestClass S01_subset, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    one_pos, le_rfl, one_pos, le_rfl⟩

/-- Hypotheses of `source_moment` (lem:source): the mean gap, `η = 1`. -/
lemma source_moment_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Measure ℝ) (X : ℕ → Ω → ℝ) (η : ℝ),
      (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ IsTestClass 𝓕 ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ P (↑S : Set ℝ)ᶜ = 0 ∧
      (∀ j, Measurable (X j)) ∧ (∀ j, μ.map (X j) = P) ∧ iIndepFun X μ ∧ 0 < η ∧ η ≤ 1 := by
  obtain ⟨Ω, mΩ, μ, P, X, h⟩ := iid_satisfiable
  exact ⟨S01, meanClass S01, Ω, mΩ, μ, P, X, 1, S01_subset, S01_card,
    meanClass_isTestClass S01_subset, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    one_pos, le_rfl⟩

/-- Hypotheses of `constant_sup` (lem:D (a), (b)): the instance `nu3`, the mean gap, `c = 0`. -/
lemma constant_sup_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)) (c : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ IsTestClass 𝓕 ∧ 0 ≤ c :=
  ⟨S3, S3_nonempty, fun _ ↦ 1, nu3, nu3, false, meanClass S3, 0, card_bool, S3_subset,
    S3_card, fun _ ↦ one_pos, nu3_mem, nu3_mem, false_suboptimal3, bestMean_lt_max3,
    meanClass_isTestClass S3_subset, le_rfl⟩

lemma S01_nonempty : S01.Nonempty := ⟨0, by simp⟩

lemma bestMean_eq_max01 : bestMean nu01 = S01.max' S01_nonempty := by
  rw [bestMean_nu01]
  refine le_antisymm (S01.le_max' 1 (by simp)) (S01.max'_le _ _ fun y hy ↦ ?_)
  exact (S01_subset y hy).2

/-- Hypotheses of `constant_degenerate` (lem:D, case `μ⋆ = x_max`): the instance `nu01`
(`μ⋆ = 1 = x_max`), the mean gap, `c = 0`. -/
lemma constant_degenerate_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (𝓕 : Set (S → ℝ)) (c : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧ (∀ k, 0 < L k) ∧
      ν ∈ supportBandits S Bool ∧ ν' ∈ supportBandits S Bool ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν = S.max' hSne ∧ IsTestClass 𝓕 ∧ 0 ≤ c :=
  ⟨S01, S01_nonempty, fun _ ↦ 1, nu01, nu01, false, meanClass S01, 0, card_bool, S01_subset,
    S01_card, fun _ ↦ one_pos, nu01_mem, nu01_mem, false_suboptimal, bestMean_eq_max01,
    meanClass_isTestClass S01_subset, le_rfl⟩

/-- Hypotheses of `index_attained` (lem:index): `t = K = 2`, any data. -/
lemma index_attained_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (t : ℕ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ Fintype.card Bool ≤ t :=
  ⟨S01, meanClass S01, fun _ ↦ 1, 2, card_bool, S01_subset, S01_card,
    meanClass_isTestClass S01_subset, fun _ ↦ one_pos, le_rfl⟩

lemma true_optimal_mean : (nu01 true)[id] = bestMean nu01 := by
  rw [mean_nu01, bestMean_nu01]; simp

lemma true_drift :
    ipm (meanClass S01) (lawVec S01 (nu01 true)) (lawVec S01 (nu01 true)) <
      (fun _ : Bool ↦ (1 : ℝ)) true := by
  rw [ipm_self]; norm_num

lemma half_admissible : (1 / 2 : ℝ) < bestMean nu01 - (nu01 false)[id] := by
  rw [mean_nu01, bestMean_nu01]; norm_num

/-- The setting of def:proof-notation with an admissible `ε`, shared by the witnesses of the
lemmas of the proof of thm:main: the instance `nu01` with the mean gap, `i⋆ = true`, `a = false`,
`ε = 1/2`. -/
lemma proof_setting_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i a : Bool)
      (ε : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] :=
  ⟨S01, meanClass S01, fun _ ↦ 1, nu01, nu01, true, false, 1 / 2, card_bool, S01_subset,
    S01_card, meanClass_isTestClass S01_subset, fun _ ↦ one_pos, nu01_mem, nu01_mem,
    true_optimal_mean, true_drift, false_suboptimal, by norm_num, by norm_num, half_admissible⟩

/-- Hypotheses of `decomposition` (lem:decomposition): `proof_setting_satisfiable`, `T = K = 2`
(the sizes `N'` are not constrained). -/
lemma decomposition_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i a : Bool)
      (ε : ℝ) (T : ℕ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] ∧ Fintype.card Bool ≤ T := by
  obtain ⟨S, 𝓕, L, ν, ν', i, a, ε, h⟩ := proof_setting_satisfiable
  exact ⟨S, 𝓕, L, ν, ν', i, a, ε, 2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2, le_rfl⟩

/-- Hypotheses of `optimal_arm` (lem:optimal-arm): `proof_setting_satisfiable`. -/
lemma optimal_arm_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i a : Bool)
      (ε : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] :=
  proof_setting_satisfiable

/-- Hypotheses of `sub_kl` (lem:sub-kl): `proof_setting_satisfiable` (`N'` not constrained). -/
lemma sub_kl_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i a : Bool)
      (ε : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] :=
  proof_setting_satisfiable

/-- Hypotheses of `sub_reduction` (lem:sub-reduction): `proof_setting_satisfiable`, `N' ≡ 0`,
`T = 2`, the empty source data and the section of the learner at it
(`exists_algorithm_section`). -/
lemma sub_reduction_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i : Bool)
      (N' : ℕ → Bool → ℕ) (a : Bool) (ε : ℝ) (T : ℕ) (s : Source Bool)
      (alg : Algorithm Unit Bool ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] ∧ s.1 = N' T ∧
      ∀ n (x : Fin n → Bool × ℝ),
        alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x) := by
  obtain ⟨S, 𝓕, L, ν, ν', i, a, ε, h⟩ := proof_setting_satisfiable
  obtain ⟨alg, halg⟩ := exists_algorithm_section (klucbLawTransfer 𝓕 L)
    ((fun _ ↦ 0, fun _ _ ↦ 0) : Source Bool)
  exact ⟨S, 𝓕, L, ν, ν', i, fun _ _ ↦ 0, a, ε, 2, (fun _ ↦ 0, fun _ _ ↦ 0), alg, h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, rfl, halg⟩

/-- Hypotheses of `sub_reduction_attained` (lem:sub-reduction, the definition of `Φ_s`): those of
`sub_reduction`, without the learner. -/
lemma sub_reduction_attained_satisfiable :
    ∃ (S : Finset ℝ) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (i : Bool)
      (N' : ℕ → Bool → ℕ) (a : Bool) (ε : ℝ) (T : ℕ) (s : Source Bool),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      0 < ε ∧ ε ≤ 1 ∧ ε < bestMean ν - (ν a)[id] ∧ s.1 = N' T := by
  obtain ⟨S, 𝓕, L, ν, ν', i, N', a, ε, T, s, _, hK, hS, hS2, h𝓕, hL, hν, hν', hi, hid, ha, hε,
    hε1, hεa, hs, _⟩ := sub_reduction_satisfiable
  exact ⟨S, 𝓕, L, ν, ν', i, N', a, ε, T, s, hK, hS, hS2, h𝓕, hL, hν, hν', hi, hid, ha, hε, hε1,
    hεa, hs⟩

lemma true_optimal_mean3 : (nu3 true)[id] = bestMean nu3 := by
  rw [mean_nu3, bestMean_nu3]; simp

/-- `⌈log T⌉ / log T → 1`. -/
lemma tendsto_ceil_log_div_log :
    Tendsto (fun T : ℕ ↦ ((⌈Real.log T⌉₊ : ℕ) : ℝ) / Real.log T) atTop (𝓝 1) :=
  (tendsto_nat_ceil_div_atTop (R := ℝ)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Hypotheses of `sub_constant` (lem:sub-constant): the instance `nu3` (`μ⋆ = 1/2 < 1 = x_max`)
with the mean gap, `L ≡ 1`, `i⋆ = true`, `a = false`, the sizes `N'(T) = ⌈log T⌉` (`c_a = 1`),
`γ = 1`. -/
lemma sub_constant_satisfiable :
    ∃ (S : Finset ℝ) (hSne : S.Nonempty) (𝓕 : Set (S → ℝ)) (L : Bool → ℝ)
      (ν ν' : Kernel Bool ℝ) (i : Bool) (N' : ℕ → Bool → ℕ) (a : Bool) (c γ : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) ∧ 2 ≤ S.card ∧
      IsTestClass 𝓕 ∧ (∀ k, 0 < L k) ∧ ν ∈ supportBandits S Bool ∧
      ν' ∈ supportBandits S Bool ∧ (ν i)[id] = bestMean ν ∧
      ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i ∧ (ν a)[id] < bestMean ν ∧
      bestMean ν < S.max' hSne ∧ 0 < c ∧
      Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) ∧ 0 < γ :=
  ⟨S3, S3_nonempty, meanClass S3, fun _ ↦ 1, nu3, nu3, true, fun T _ ↦ ⌈Real.log T⌉₊, false, 1,
    1, card_bool, S3_subset, S3_card, meanClass_isTestClass S3_subset, fun _ ↦ one_pos, nu3_mem,
    nu3_mem, true_optimal_mean3, by rw [ipm_self]; norm_num, false_suboptimal3, bestMean_lt_max3,
    one_pos, tendsto_ceil_log_div_log, one_pos⟩

end Incognita.P002
