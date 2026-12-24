/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.WitnessesStacks
public import Incognita.P003.SourceIgnoring
public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift
public import Incognita.TransferBandits.SourceClasses

/-! # Joint satisfiability of the hypotheses of the frozen statements of P010

For each frozen statement `Incognita.Statements.P010.<name>`, the lemma
`Incognita.P010.<name>_satisfiable` gives an explicit instance on the two arms `Bool` satisfying
all its hypotheses at once (and, for the statements whose conclusion quantifies over pairs,
arms and horizons, the hypotheses of that quantifier too). The instances use `L ≡ 1/2`, the
enumeration `(Fintype.equivFin Bool).symm`, the pair `(ν, ν)` with `ν true = δ_1`,
`ν false = δ_0` (the arm `false` is suboptimal, `true` optimal), the horizon `T = 3`, the
instance of [INC-P010, Theorem `thm:main`(c)] on `Bool` (`a₁ = true`, `a₂ = false`), constant
zero source sizes, the source-ignoring learner of KL-UCB (in `𝒞_L` by [INC-P003,
`prop:witness`]) and i.i.d. stacks on `Bool × ℕ → ℝ` (`Incognita.P000.iid_stacks`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.P010

/-- The instance `ν true = δ_1`, `ν false = δ_0`. -/
noncomputable abbrev twoArm : Kernel Bool ℝ :=
  Kernel.deterministic (fun b : Bool ↦ if b then (1 : ℝ) else 0) (measurable_of_countable _)

lemma twoArm_mem_unitBandits : twoArm ∈ unitBandits Bool := by
  refine ⟨inferInstance, fun b ↦ ?_⟩
  cases b <;> simp [Kernel.deterministic_apply]

lemma twoArm_mean (b : Bool) : (twoArm b)[id] = if b then 1 else 0 := by
  simp [Kernel.deterministic_apply]

lemma bestMean_twoArm : bestMean twoArm = 1 := by
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · cases b <;> simp
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove true (by simp)

/-- The vector `L ≡ 1/2`. -/
noncomputable abbrev half : Bool → ℝ := fun _ ↦ 1 / 2

lemma half_mem (k : Bool) : half k ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

lemma twoArm_mem_meanBand : (twoArm, twoArm) ∈ meanBand half :=
  mem_meanBand_self (fun _ ↦ by norm_num) twoArm_mem_unitBandits

lemma false_suboptimal : ∃ b, (twoArm false)[id] < (twoArm b)[id] :=
  ⟨true, by simp⟩

/-- Hypotheses of `classes_nested` (`thm:main`(a)). -/
lemma classes_nested_satisfiable :
    ∃ L : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨half, by simp, half_mem⟩

/-- Hypotheses of `decomposition`, `online_term`, `cap_term`, `cap_term_sum` and `sub_term`
(Definition `def:terms`): `K = 2`, `L ≡ 1/2`, the pair `(ν, ν)`, the suboptimal arm `false`, the
optimal arm `true` and `T = 3` (the source data, the stacks and the sizes are arbitrary). -/
lemma terms_satisfiable :
    ∃ (_e : Fin (Fintype.card Bool) ≃ Bool) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a k₀ : Bool)
      (T : ℕ), 2 ≤ Fintype.card Bool ∧ (∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) ∧
        (ν, ν') ∈ meanBand L ∧ (∃ b, (ν a)[id] < (ν b)[id]) ∧ (ν k₀)[id] = bestMean ν ∧
        3 ≤ T :=
  ⟨(Fintype.equivFin Bool).symm, half, twoArm, twoArm, false, true, 3, by simp, half_mem,
    twoArm_mem_meanBand, false_suboptimal, by rw [bestMean_twoArm, twoArm_mean]; simp, le_rfl⟩

/-- Hypotheses of `decomposition` (`lem:decomposition`): `terms_satisfiable`. -/
alias decomposition_satisfiable := terms_satisfiable

/-- Hypotheses of `online_term` (`lem:termA`): `terms_satisfiable`. -/
alias online_term_satisfiable := terms_satisfiable

/-- Hypotheses of `cap_term` (`lem:termB`): `terms_satisfiable`. -/
alias cap_term_satisfiable := terms_satisfiable

/-- Hypotheses of `cap_term_sum` (`lem:termB`, the bound by the series): `terms_satisfiable`. -/
alias cap_term_sum_satisfiable := terms_satisfiable

/-- Hypotheses of `sub_term` (`lem:termC`): `terms_satisfiable`. -/
alias sub_term_satisfiable := terms_satisfiable

/-- Hypotheses of `bcucb_fixed_sizes` (`thm:main`(b)), with those of its first claim: the
instance of `terms_satisfiable`. -/
alias bcucb_fixed_sizes_satisfiable := terms_satisfiable

/-- The instance of `thm:main`(c) on `Bool`, with `a₁ = true` and `a₂ = false`:
`ν true = Ber(1 - w)` and `ν false = δ_{1 - 2w}`, `w = bcucbMargin L`. -/
noncomputable def separationInstance (L : Bool → ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b ↦ if b then
    bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin L))
  else Measure.dirac (1 - 2 * bcucbMargin L)

/-- Hypotheses of `separation` (`thm:main`(c)). -/
lemma separation_satisfiable :
    ∃ (_e : Fin (Fintype.card Bool) ≃ Bool) (L : Bool → ℝ) (a₁ a₂ : Bool) (ν : Kernel Bool ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) ∧ a₁ ≠ a₂ ∧
      ν a₁ = bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin L)) ∧
      ν a₂ = Measure.dirac (1 - 2 * bcucbMargin L) ∧
      ∀ k, k ≠ a₁ → k ≠ a₂ → ν k = Measure.dirac 0 :=
  ⟨(Fintype.equivFin Bool).symm, half, true, false, separationInstance half, by simp, half_mem,
    by simp, by simp [separationInstance], by simp [separationInstance],
    fun k h₁ h₂ ↦ by cases k <;> simp_all⟩

/-- Hypotheses of `subpolynomial_sizes` (`prop:subpoly`), with a suboptimal arm: the
source-ignoring learner of KL-UCB (in `𝒞_L`, hence in `𝒞^det_L`), the pair `(ν, ν)`, the constant
zero sizes and `n̄ ≡ 0`. -/
lemma subpolynomial_sizes_satisfiable :
    ∃ (L : Bool → ℝ) (π : TransferAlgorithm Bool) (ν ν' : Kernel Bool ℝ)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (nbar : ℕ → ℕ),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      IsConsistentAgainst L deterministicStrategies π ∧ (ν, ν') ∈ meanBand L ∧
      IsSourceStrategy ρ ∧ (∀ T ω k, ρ T ω k ≤ nbar T) ∧
      Tendsto (fun T : ℕ ↦ Real.log ((nbar T : ℝ) + 1) / Real.log T) atTop (𝓝 0) ∧
      ∃ a, ∃ b, (ν a)[id] < (ν b)[id] := by
  obtain ⟨π, hπ⟩ := Incognita.P003.exists_isConsistent (by simp : 2 ≤ Fintype.card Bool)
    (L := half) (fun _ ↦ by norm_num)
  refine ⟨half, π, twoArm, twoArm, fun _ ↦ constSize 0, fun _ ↦ 0, by simp,
    fun _ ↦ by norm_num, hπ.isConsistentAgainst deterministicStrategies_subset,
    twoArm_mem_meanBand, fun _ ↦ isSizeRule_constSize 0, fun _ _ _ ↦ by simp [constSize], ?_,
    false, false_suboptimal⟩
  simp

/-- Hypotheses of `stack_model` (`lem:stack`): the learner `constArm true` (deterministic, with
the choice functions `fun _ _ ↦ true`), the instance `twoArm`, and the coordinates of
`⊗_{(k,u)} ν_k` on `Bool × ℕ → ℝ` as stacks. -/
lemma stack_model_satisfiable :
    ∃ (π : TransferAlgorithm Bool) (s : Source Bool) (f : (n : ℕ) → (Fin n → Bool × ℝ) → Bool)
      (ν : Kernel Bool ℝ) (P : Measure (Bool × ℕ → ℝ)) (X : Bool → ℕ → (Bool × ℕ → ℝ) → ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ n h, π.policy n (s, h) = Measure.dirac (f n h)) ∧
      ν ∈ unitBandits Bool ∧ IsProbabilityMeasure P ∧ (∀ k u, Measurable (X k u)) ∧
      iIndepFun (fun p : Bool × ℕ ↦ X p.1 p.2) P ∧ ∀ k u, HasLaw (X k u) (ν k) P :=
  ⟨TransferAlgorithm.constArm true, (0, 0), fun _ _ ↦ true, twoArm,
    Measure.infinitePi fun p : Bool × ℕ ↦ twoArm p.1, fun k u ω ↦ ω (k, u), by simp,
    fun n h ↦ TransferAlgorithm.constArm_policy true n _, twoArm_mem_unitBandits, inferInstance,
    fun _ _ ↦ measurable_pi_apply _, (Incognita.P000.iid_stacks twoArm).1,
    fun k u ↦ (Incognita.P000.iid_stacks twoArm).2 k u⟩

end Incognita.P010
