/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import Incognita.BatchedBandits.Consistency

/-! # P007, `lem:classes` and `lem:family`: inclusions between the classes of learners

Proofs of the frozen statements of [INC-P007, Lemma `lem:classes`] and [INC-P007, Lemma
`lem:family`], each with exactly the type of `Incognita.Statements.P007.<name>`:

* `classes_mono` (item (i)): every class of learners on `E'` is a class on a subclass `E ⊆ E'`;
* `isAlphaConsistent_mono` (item (ii)): `γ`-consistency implies `γ'`-consistency for `γ ≤ γ'`;
* `isConsistent_isUniformlyFastConvergent` (item (iii)): a consistent learner is uniformly fast
  convergent, from `Δ_a E[N_a(T)] ≤ R_T` (`tendsto_integral_pullCount_div_rpow_of_isConsistent`);
* `isUniformlySuperFastConvergent_isConsistent` (item (iv)): a uniformly super-fast convergent
  learner is consistent and uniformly fast convergent (the library lemmas
  `IsUniformlySuperFastConvergent.isConsistent` and `.isUniformlyFastConvergent`);
* `isConsistentFamily_const` (item (v)): the constant family of a consistent learner is consistent;
* `family_const_iff` (`lem:family`): the constant family has a family property if and only if the
  learner has the anytime property (the checks `*Family_const_iff` of `LearnerClasses.lean`).

Some hypotheses of the frozen statements are not used (`C > 0`, `γ ∈ [0, 1)`, `[Nontrivial α]`,
`[DecidableEq α]` where no count appears); the theorems that carry them are marked
`nolint unusedArguments`: their signature is fixed by the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:classes`(i)] For classes `E ⊆ E'`, each of `γ`-consistency, consistency,
uniform fast convergence, uniform super-fast convergence with the constant `C` and being smarter
than the uniform learner on `E'` implies the same property on `E`: each property is a statement for
every instance of the class. The hypotheses `C > 0` and `γ ∈ [0, 1)` are not used. -/
@[nolint unusedArguments]
theorem classes_mono {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E E' : Set (ProbabilityTheory.Kernel α ℝ)} (hEE' : E ⊆ E')
    (π : Learning.Algorithm Unit α ℝ) {C : ℝ} (_hC : 0 < C) {γ : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) :
    (Incognita.StochasticBandits.IsAlphaConsistent γ π E' →
        Incognita.StochasticBandits.IsAlphaConsistent γ π E) ∧
      (LMLExplore.Bandits.IsConsistent π E' → LMLExplore.Bandits.IsConsistent π E) ∧
      (Incognita.StochasticBandits.IsUniformlyFastConvergent π E' →
        Incognita.StochasticBandits.IsUniformlyFastConvergent π E) ∧
      (Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E' C →
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) ∧
      (Incognita.StochasticBandits.IsSmarterThanUniform π E' →
        Incognita.StochasticBandits.IsSmarterThanUniform π E) :=
  ⟨fun h ν hν ↦ h ν (hEE' hν), fun h ↦ h.mono hEE', fun h ν hν ↦ h ν (hEE' hν),
    fun h ν hν ↦ h ν (hEE' hν), fun h ν hν ↦ h ν (hEE' hν)⟩

/-- [INC-P007, Lemma `lem:classes`(ii)] For `0 ≤ γ ≤ γ' < 1`, a `γ`-consistent learner on `E` is
`γ'`-consistent on `E`: every `p > γ'` satisfies `p > γ`. The bounds `0 ≤ γ` and `γ' < 1` are not
used. -/
@[nolint unusedArguments]
theorem isAlphaConsistent_mono {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ} {γ γ' : ℝ}
    (_hγ0 : 0 ≤ γ) (hγγ' : γ ≤ γ') (_hγ'1 : γ' < 1)
    (h : Incognita.StochasticBandits.IsAlphaConsistent γ π E) :
    Incognita.StochasticBandits.IsAlphaConsistent γ' π E :=
  fun ν hν _ p hp ↦ h ν hν p (hγγ'.trans_lt hp)

/-- [INC-P007, Lemma `lem:classes`(iii)] A learner consistent on `E` is uniformly fast convergent
on `E`: for a suboptimal arm `a`, `E[N_a(T)] / T^p ≤ R_T / (Δ_a T^p) → 0`
(`Incognita.BatchedBandits.tendsto_integral_pullCount_div_rpow_of_isConsistent`). -/
@[nolint unusedArguments]
theorem isConsistent_isUniformlyFastConvergent {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ}
    (h : LMLExplore.Bandits.IsConsistent π E) :
    Incognita.StochasticBandits.IsUniformlyFastConvergent π E :=
  fun _ hν _ _ ha _ hp _ ↦
    BatchedBandits.tendsto_integral_pullCount_div_rpow_of_isConsistent h hν ha hp

/-- [INC-P007, Lemma `lem:classes`(iv)] A learner uniformly super-fast convergent on `E` with a
constant `C > 0` is consistent and uniformly fast convergent on `E` (the library lemmas
`Incognita.StochasticBandits.IsUniformlySuperFastConvergent.isConsistent` and
`.isUniformlyFastConvergent`). The hypothesis `C > 0` is not used. -/
@[nolint unusedArguments]
theorem isUniformlySuperFastConvergent_isConsistent {α : Type*}
    [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ} {C : ℝ}
    (_hC : 0 < C) (h : Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) :
    LMLExplore.Bandits.IsConsistent π E ∧
      Incognita.StochasticBandits.IsUniformlyFastConvergent π E :=
  ⟨h.isConsistent, h.isUniformlyFastConvergent⟩

/-- [INC-P007, Lemma `lem:classes`(v)] If `π` is consistent on `E`, the constant horizon-dependent
learner `(π)_{T ≥ 1}` is consistent on `E`: its regret at the horizon `T` is `R_T(π, ν)`
(`isAlphaConsistentFamily_const_iff` and `isAlphaConsistent_zero_iff`). -/
@[nolint unusedArguments]
theorem isConsistentFamily_const {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ}
    (h : LMLExplore.Bandits.IsConsistent π E) :
    Incognita.StochasticBandits.IsAlphaConsistentFamily 0 (fun _ ↦ π) E :=
  StochasticBandits.isAlphaConsistentFamily_const_iff.2
    (StochasticBandits.isAlphaConsistent_zero_iff.2 h)

/-- [INC-P007, Lemma `lem:family`] The constant horizon-dependent learner `(π)_{T ≥ 1}` has each
property of Definition `def:family` on `E` if and only if `π` has the anytime property on `E`: at
every horizon the run of the family is the run of `π` (the eight checks `*Family_const_iff` of
`Incognita.StochasticBandits`). -/
@[nolint unusedArguments]
theorem family_const_iff {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) (π : Learning.Algorithm Unit α ℝ) (γ C : ℝ)
    (f : ℕ → ℝ) :
    (Incognita.StochasticBandits.IsAlphaConsistentFamily γ (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsAlphaConsistent γ π E) ∧
      (Incognita.StochasticBandits.IsUniformlyFastConvergentFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsUniformlyFastConvergent π E) ∧
      (Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily (fun _ ↦ π) E C ↔
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) ∧
      (Incognita.StochasticBandits.IsSmarterThanUniformFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsSmarterThanUniform π E) ∧
      (Incognita.StochasticBandits.IsPairwiseSymmetricOptimalFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsPairwiseSymmetricOptimal π E) ∧
      (Incognita.StochasticBandits.IsMonotonicFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsMonotonic π E) ∧
      (Incognita.StochasticBandits.HasUpperTailedPullCountFamily f (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.HasUpperTailedPullCount f π E) ∧
      (Incognita.StochasticBandits.HasUpperTailedRegretFamily f (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.HasUpperTailedRegret f π E) :=
  ⟨StochasticBandits.isAlphaConsistentFamily_const_iff,
    StochasticBandits.isUniformlyFastConvergentFamily_const_iff,
    StochasticBandits.isUniformlySuperFastConvergentFamily_const_iff,
    StochasticBandits.isSmarterThanUniformFamily_const_iff,
    StochasticBandits.isPairwiseSymmetricOptimalFamily_const_iff,
    StochasticBandits.isMonotonicFamily_const_iff,
    StochasticBandits.hasUpperTailedPullCountFamily_const_iff,
    StochasticBandits.hasUpperTailedRegretFamily_const_iff⟩

end Incognita.P007
