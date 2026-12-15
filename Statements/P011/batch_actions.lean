/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Mathlib.Probability.Kernel.CondDistrib

/-! # P011, `lem:batchfn`: a deterministic batched learner fixes the actions of a batch at its start

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:batchfn`, items (i) and (ii)] Let `κ = (s_k)_k` be a grid, `π` a
deterministic learner batched on `κ`, and `k ≥ 0`. For every round `t` with `s_k < t ≤ s_(k+1)`
there is a function `σ_t` from the histories of length `s_k` to the arms such that, for every
instance `ν`, (i) `A_t = σ_t(H_(s_k))` almost surely, and (ii) conditionally on `H_(s_k)`, the
rewards `Y_t`, `s_k < t ≤ s_(k+1)`, are independent and `Y_t` has the law `ν_(σ_t(H_(s_k)))`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids, learners, instances, rounds), and:
* **Rounds from `0`** (LML): the paper's round `t` is the round `n = t - 1`, so the rounds
  `s_k < t ≤ s_(k+1)` are the `n` with `κ.t k ≤ n < κ.t (k + 1)`; `A_t` is `IT.action n`, `Y_t` is
  `IT.feedback n`, and `σ_t` is `σ n`. The history `H_(s_k)` of the paper's rounds `1, …, s_k` is
  `IT.hist (κ.t k)` (the rounds `0, …, κ.t k - 1`), of type `Hist Unit α ℝ (κ.t k)`.
* The functions `σ_t`, one per round, are one function `σ : ℕ → Hist Unit α ℝ (κ.t k) → α`, chosen
  before `ν` as in the paper; its values at the rounds outside the batch are not read. The
  conclusion also says that each `σ n` is measurable: the paper's proof builds `σ_t` from measurable
  action functions (Step 1), and the proofs of `lem:virtual` and of the postponed learner use it.
* "A deterministic learner" is LML's `Learning.Algorithm.IsDeterministic` (decision 6 of the
  blueprint: every policy is `Kernel.deterministic f` for a measurable `f`); "batched on `κ`" is
  `Incognita.BatchedBandits.IsBatched π κ` [INC-P006, Definition `def:batched`].
* "For every instance `ν`" binds a Markov kernel `ν : Kernel α ℝ` (no restriction to `𝒫`, as in the
  paper); the law of the interaction is `trajMeasure π (Environment.bandit ν)`.
* (ii) is written with the conditional distribution (Mathlib's `condDistrib`) of the vector of the
  rewards of the batch, `i ↦ IT.feedback (κ.t k + i)` for `i < κ.t (k + 1) - κ.t k`, given
  `IT.hist (κ.t k)`: for almost every history `h` (under the law of `IT.hist (κ.t k)`) it is the
  product measure `Measure.pi (i ↦ ν (σ (κ.t k + i) h))`, which says that, given the history, the
  rewards are independent with these laws.
* The hypothesis `hK` (`K ≥ 2` arms) is the setting of the paper (Definition `def:instance`); the
  proof does not need it.
* The last claim of the lemma (the functions of two grids of a learner of `𝓜_0` coincide) is the
  frozen statement `Incognita.Statements.P011.batch_actions_model`. -/
theorem Incognita.Statements.P011.batch_actions {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (κ : Incognita.BatchedBandits.Grid (Fintype.card α))
    (π : Learning.Algorithm Unit α ℝ) (hdet : π.IsDeterministic)
    (hπ : Incognita.BatchedBandits.IsBatched π κ) (k : ℕ) :
    ∃ σ : ℕ → Learning.Hist Unit α ℝ (κ.t k) → α, (∀ n, Measurable (σ n)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
        (∀ n : ℕ, κ.t k ≤ n → n < κ.t (k + 1) →
          ∀ᵐ ω ∂(Learning.trajMeasure π (Learning.Environment.bandit ν)),
            Learning.IT.action n ω = σ n (Learning.IT.hist (κ.t k) ω)) ∧
        ∀ᵐ h ∂((Learning.trajMeasure π (Learning.Environment.bandit ν)).map
            (Learning.IT.hist (κ.t k))),
          ProbabilityTheory.condDistrib
              (fun ω (i : Fin (κ.t (k + 1) - κ.t k)) ↦ Learning.IT.feedback (κ.t k + i) ω)
              (Learning.IT.hist (κ.t k))
              (Learning.trajMeasure π (Learning.Environment.bandit ν)) h =
            MeasureTheory.Measure.pi
              (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν (σ (κ.t k + i) h)) := by
  sorry
