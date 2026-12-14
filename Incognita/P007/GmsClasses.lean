/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import Incognita.StochasticBandits.GravesLai

/-! # P007, `lem:gms-classes`(ii): always pulling `b` is not pairwise symmetric

Proofs of two frozen statements of [INC-P007, Lemma `lem:gms-classes`(ii)], each with exactly the
type of `Incognita.Statements.P007.<name>`:

* `not_isPairwiseSymmetricOptimal_const`: the library exclusion
  `StochasticBandits.not_isPairwiseSymmetricOptimal_const` (almost surely
  `(N_a(1), N_b(1)) = (0, 1)`, whose swap has another law);
* `not_isPairwiseSymmetricOptimal_const_bernoulli`: the same on `ℬ^α`, at the Bernoulli instance in
  which every arm has the same law (every arm is then optimal, `gap_bernoulliBandit_const`).

The finite means `_hν1`, `[Nontrivial α]` (for the first) and `[DecidableEq α]` beyond counting
the pulls are not used; the theorems are marked `nolint unusedArguments`: their signature is fixed
by the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:gms-classes`(ii)] The learner `Cons^b` that always pulls `b` is not
pairwise symmetric for optimal arms on any class `E` that contains an instance `ν` in which `b` and
another arm `a` are optimal with `ν_a = ν_b`. The finite means `_hν1` are not used. -/
@[nolint unusedArguments]
theorem not_isPairwiseSymmetricOptimal_const {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {a b : α} (hab : a ≠ b)
    (ha : Bandits.gap ν a = 0) (hb : Bandits.gap ν b = 0) (hlaw : ν a = ν b) :
    ¬ Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E :=
  StochasticBandits.not_isPairwiseSymmetricOptimal_const hνE hab ha hb hlaw

/-- On the Bernoulli instance in which every arm has the mean `p`, every arm has gap `0`. -/
lemma gap_bernoulliBandit_const {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : unitInterval) (c : α) :
    Bandits.gap (LMLExplore.Bandits.bernoulliBandit fun _ : α ↦ p) c = 0 := by
  simp only [Bandits.gap, LMLExplore.Bandits.integral_id_bernoulliBandit, ciSup_const, sub_self]

/-- [INC-P007, Lemma `lem:gms-classes`(ii), the example "for example `ℬ^α`"] The learner `Cons^b`
is not pairwise symmetric for optimal arms on the class `ℬ^α` of Bernoulli instances: item (ii) at
the instance in which every arm has the law `Ber(0)` and an arm `a ≠ b`. -/
theorem not_isPairwiseSymmetricOptimal_const_bernoulli {α : Type*}
    [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : α) :
    ¬ Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  obtain ⟨a, hab⟩ := exists_ne b
  exact not_isPairwiseSymmetricOptimal_const
    (ν := LMLExplore.Bandits.bernoulliBandit fun _ : α ↦ (0 : unitInterval))
    (fun c ↦ ⟨_, (LMLExplore.Bandits.bernoulliBandit_apply _ c).symm⟩)
    (fun c ↦ LMLExplore.Bandits.integrable_id_bernoulliBandit _ c) hab
    (gap_bernoulliBandit_const _ a) (gap_bernoulliBandit_const _ b)
    (by rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply])

end Incognita.P007
