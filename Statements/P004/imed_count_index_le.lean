/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P004, `lem:sup`(a): the rounds at which the minimal index is at most `x` are at most `e^x`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:sup`(a)] Let `ν ∈ 𝒮^α` and consider IMED with any tie rule. Then, for
every outcome, every arm `i` and every `x ∈ ℝ`, `|{t ≥ K : A_t = i, I⋆(t) ≤ x}| ≤ e^x`.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| = Fintype.card α ≥ 2`,
  Definition `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  An instance is a kernel `ν : Kernel α ℝ` with `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`
  (`ν ∈ 𝒮^α`); `[IsMarkovKernel ν]` follows from it and is needed to form the run.
* The run is that of Definition `def:run`, in LML's array model: the outcome is
  `ω : Bandits.ArrayModel.ProbSpace α ℝ`, `ω = (U, X)` with the uniform seeds `ω.1` and the
  reward array `ω.2`, the paper's `X_{a,s}` being `ω.2 (s - 1) a`, under the law
  `Bandits.ArrayModel.arrayMeasure ν`; `A_t` is `Bandits.ArrayModel.action alg t ω` (rounds from
  `0`) and the history before round `t` is `Bandits.ArrayModel.hist alg ω t`.
* "IMED with any tie rule" is every LML learner `alg` with `IsIMED alg` (Definition `def:imed`:
  after every history its policy is concentrated on the arms of minimal index; the tie rule is the
  policy). The index `I_a(t)` is `imedIndex t (hist alg ω t) a` in `EReal`, and
  `I⋆(t) = min_a I_a(t)` is the infimum over the arms.
* "For every outcome" is "for almost every outcome" (`∀ᵐ ω ∂arrayMeasure ν`): the policy of a
  learner is a kernel, so the arm drawn minimises the index only almost surely. The almost sure
  event is the same for every `i` and `x`.
* The number of rounds is `Set.encard` of the set of rounds, in `ℕ∞ ⊆ ℝ≥0∞` (the set may be
  infinite a priori), and `e^x` is `ENNReal.ofReal (Real.exp x)`. -/
theorem Incognita.Statements.P004.imed_count_index_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ (i : α) (x : ℝ),
      (({t : ℕ | Fintype.card α ≤ t ∧ Bandits.ArrayModel.action alg t ω = i ∧
          (⨅ a, Incognita.StochasticBandits.imedIndex t (Bandits.ArrayModel.hist alg ω t) a) ≤
            (x : EReal)}.encard : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (Real.exp x) := by
  sorry
