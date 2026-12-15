/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Mathlib.Probability.Kernel.CondDistrib

/-! # P011, `lem:batchfn`: in `𝓜_0`, the actions of a batch do not depend on its end

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:batchfn`, last claim] Let `Π = (π^κ)_κ` be a deterministic learner of
`𝓜_0`. The functions `σ_t` of items (i)–(ii) of the lemma, for `π^κ` on `κ`, can be chosen so that,
if `κ'` is a grid with the same first `k` ends as `κ` and `t ≤ s'_(k+1)` (the round `t` being in
batch `k + 1` of `κ`), the functions `σ_t` of `π^κ` and of `π^(κ')` coincide.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.batch_actions`
(rounds from `0`, histories, deterministic learners, the encoding of (i) and (ii), `hK`), and:
* "The functions `σ_t` of `π^κ`" are those that the first part of the lemma gives; the statement
  therefore asserts one family `σ κ m n` (grid `κ`, length `m` of the history, round `n`) that
  satisfies (i) and (ii) for `π^κ` at every batch `k + 1` of every grid `κ`, with `m = κ.t k`, and
  the coincidence. The length is an argument of `σ` so that the functions of `κ` and `κ'` have the
  same type: `σ κ' (κ.t k) n` is the function of `π^(κ')` at its batch `k + 1`, since
  `κ'.t k = κ.t k`.
* "The same first `k` ends" is `κ.t j = κ'.t j` for `1 ≤ j ≤ k`; the paper's rounds
  `s_k < t ≤ s_(k+1)` and `t ≤ s'_(k+1)` are the rounds from `0` `κ.t k ≤ n < κ.t (k + 1)` and
  `n < κ'.t (k + 1)`.
* "Deterministic learner of `𝓜_0`" (Definitions `def:deterministic` and `def:infomodel`) is
  `(π κ).IsDeterministic` for every grid and `InfoModel 0 π`. -/
theorem Incognita.Statements.P011.batch_actions_model {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ κ, (π κ).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ∃ σ : Incognita.BatchedBandits.Grid (Fintype.card α) → (m : ℕ) → ℕ →
        Learning.Hist Unit α ℝ m → α,
      (∀ κ m n, Measurable (σ κ m n)) ∧
      (∀ (κ : Incognita.BatchedBandits.Grid (Fintype.card α)) (k : ℕ)
          (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
        (∀ n : ℕ, κ.t k ≤ n → n < κ.t (k + 1) →
          ∀ᵐ ω ∂(Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)),
            Learning.IT.action n ω = σ κ (κ.t k) n (Learning.IT.hist (κ.t k) ω)) ∧
        ∀ᵐ h ∂((Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)).map
            (Learning.IT.hist (κ.t k))),
          ProbabilityTheory.condDistrib
              (fun ω (i : Fin (κ.t (k + 1) - κ.t k)) ↦ Learning.IT.feedback (κ.t k + i) ω)
              (Learning.IT.hist (κ.t k))
              (Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)) h =
            MeasureTheory.Measure.pi
              (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν (σ κ (κ.t k) (κ.t k + i) h))) ∧
      ∀ (κ κ' : Incognita.BatchedBandits.Grid (Fintype.card α)) (k n : ℕ),
        (∀ j : ℕ, 1 ≤ j → j ≤ k → κ.t j = κ'.t j) →
        κ.t k ≤ n → n < κ.t (k + 1) → n < κ'.t (k + 1) →
        σ κ (κ.t k) n = σ κ' (κ.t k) n := by
  sorry
