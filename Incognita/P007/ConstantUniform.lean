/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.KnownCases

/-! # P007, `lem:constant`: the constant and uniform learners, items (i), (ii) and consequences

Proofs of seven frozen statements of [INC-P007, Lemma `lem:constant`], each with exactly the type of
`Incognita.Statements.P007.<name>`: items (i) and (ii) (`const_pullCount_regret`,
`uniform_pullCount_regret`), the exclusions of `Cons^b` for `γ`-consistency and for being smarter
than the uniform learner (`not_isAlphaConsistent_const`, `not_isSmarterThanUniform_const`), the
example `ℬ^α` (`bernoulli_exists_suboptimal`), and the two claims on the uniform learner
(`isSmarterThanUniform_uniform`, `not_isAlphaConsistent_uniform`). The three other exclusions of
`Cons^b` are in `Incognita.P007.Constant`.

Each one follows from a lemma of `Incognita.StochasticBandits` or of `Incognita.P007.KnownCases`
that has fewer hypotheses. The hypotheses that are not used (the finite means `_hν1`, `1 ≤ T`,
`0 ≤ γ`, and `[Nontrivial α]` in most statements) are fixed by the frozen statements, hence
`nolint unusedArguments`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:constant`(i)] For every instance `ν` and every `T ≥ 1`, the learner
`Cons^b` that always pulls `b` has `E[N_b(T)] = T` and `R_T(Cons^b, ν) = Δ_b T`. The hypotheses
`_hν1` and `_hT` are not used. -/
@[nolint unusedArguments]
theorem const_pullCount_regret {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) (b : α) {T : ℕ} (_hT : 1 ≤ T) :
    ∫ ω, (Learning.pullCount Learning.IT.action b T ω : ℝ)
        ∂(Learning.trajMeasure (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
          (Learning.Environment.bandit ν)) = T ∧
      ∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
          (Learning.Environment.bandit ν)) = Bandits.gap ν b * T :=
  ⟨StochasticBandits.integral_pullCount_const_self b ν T, KnownCases.integral_regret_const ν b T⟩

/-- [INC-P007, Lemma `lem:constant`(ii)] For every instance `ν` and every `T ≥ 1`, the uniform
learner `π^u` has `E[N_a(T)] = T / K` for every arm `a`, and `R_T(π^u, ν) = (T / K) ∑_a Δ_a`. The
hypotheses `_hν1` and `_hT` are not used. -/
@[nolint unusedArguments]
theorem uniform_pullCount_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {T : ℕ} (_hT : 1 ≤ T) :
    (∀ a, ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)) = (T : ℝ) / Fintype.card α) ∧
      ∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)) =
        (T : ℝ) / Fintype.card α * ∑ a, Bandits.gap ν a :=
  ⟨fun a ↦ KnownCases.integral_pullCount_uniform_eq ν a T,
    (KnownCases.integral_regret_uniform ν T).trans (by ring)⟩

/-- [INC-P007, Lemma `lem:constant`, its consequence on `Cons^b`, "neither `γ`-consistent for any
`γ ∈ [0, 1)`"] On every class `E` that contains an instance `ν` in which the arm `b` is suboptimal,
the learner `Cons^b` that always pulls `b` is not `γ`-consistent on `E`, for any `γ ∈ [0, 1)`. The
hypotheses `_hν1` and `_hγ0` are not used. -/
@[nolint unusedArguments]
theorem not_isAlphaConsistent_const {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {b : α} (hb : 0 < Bandits.gap ν b)
    {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ¬ Incognita.StochasticBandits.IsAlphaConsistent γ
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E :=
  KnownCases.not_isAlphaConsistent_const hνE hb hγ1

/-- [INC-P007, Lemma `lem:constant`, its consequence on `Cons^b`, "nor smarter than the uniform
learner"] On every class `E` that contains an instance `ν` in which the arm `b` is suboptimal, the
learner `Cons^b` that always pulls `b` is not smarter than the uniform learner on `E`. The finite
means `_hν1` are not used. -/
@[nolint unusedArguments]
theorem not_isSmarterThanUniform_const {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {b : α} (hb : 0 < Bandits.gap ν b) :
    ¬ Incognita.StochasticBandits.IsSmarterThanUniform
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E :=
  StochasticBandits.not_isSmarterThanUniform_const hνE hb

/-- [INC-P007, Lemma `lem:constant`, the example "for example `ℬ^α`"] For every arm `b`, the class
`ℬ^α` of Bernoulli instances contains an instance in which `b` is suboptimal: mean `1` at an arm
`a ≠ b` and `0` elsewhere. -/
theorem bernoulli_exists_suboptimal {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] (b : α) :
    ∃ ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
        Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p,
      ProbabilityTheory.IsMarkovKernel ν ∧ (∀ a, MeasureTheory.Integrable id (ν a)) ∧
        0 < Bandits.gap ν b := by
  classical
  obtain ⟨a, hab⟩ := exists_ne b
  exact ⟨LMLExplore.Bandits.bernoulliBandit fun x : α ↦ if x = a then (1 : unitInterval) else 0,
    fun c ↦ ⟨_, (LMLExplore.Bandits.bernoulliBandit_apply _ c).symm⟩, inferInstance,
    fun c ↦ LMLExplore.Bandits.integrable_id_bernoulliBandit _ c,
    by simp [gap_bernoulliBandit_ite, hab.symm]⟩

/-- [INC-P007, Lemma `lem:constant`, its consequence on `π^u`, "smarter than the uniform learner on
every class"] The uniform learner `π^u` is smarter than the uniform learner on every class. -/
theorem isSmarterThanUniform_uniform {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) :
    Incognita.StochasticBandits.IsSmarterThanUniform
      (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E :=
  KnownCases.isSmarterThanUniform_uniform E

/-- [INC-P007, Lemma `lem:constant`, its consequence on `π^u`, "not `γ`-consistent for any
`γ ∈ [0, 1)`"] On every class `E` that contains an instance `ν` with a suboptimal arm `a`, the
uniform learner `π^u` is not `γ`-consistent on `E`, for any `γ ∈ [0, 1)`. The hypotheses `_hν1` and
`_hγ0` are not used. -/
@[nolint unusedArguments]
theorem not_isAlphaConsistent_uniform {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {a : α} (ha : 0 < Bandits.gap ν a)
    {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ¬ Incognita.StochasticBandits.IsAlphaConsistent γ
      (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E :=
  KnownCases.not_isAlphaConsistent_uniform hνE ha hγ1

end Incognita.P007
