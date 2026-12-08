/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:stacks`(i), (iii): every batched learner runs on the reward stacks

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:stacks`(i), (iii)] For every grid, every batched learner and every
`ν ∈ 𝒫`, the run of the learner on `ν` can be realized on reward stacks
[INC-P000, Definition `def:stacks`] and an independent internal randomization: there are a
probability space, independent variables `X_(c,k)` with `X_(c,k) ∼ ν_c` and values in `[0, 1]`,
independent uniform variables `U = (U_1, U_2, …)` on `[0, 1]`, independent of the stacks, and
actions `A_t`, such that
* (i) the pull of `c` that is its `k`-th pull receives `X_(c,k)`, and the actions and rewards so
  obtained have the law of the run of the learner on `ν` (so the counts have the same law as in
  the original run);
* (iii) for every arm `a` and every `ℓ`, the actions up to the round `t_(ℓ+1)` are a measurable
  function of `U`, of the stacks of the arms `c ≠ a` and of `X_(a,1), …, X_(a,N_a(t_ℓ))`, and for
  every `n` the event `{N_a(t_ℓ) = n}` only depends on `U`, on the stacks of the arms `c ≠ a` and
  on `X_(a,1), …, X_(a,n)`.

Differences of form with the paper:
* Arms, grid, instances and batched learners as in `Incognita.Statements.P000.one_batch_ahead`; the
  run of the learner on `ν` is LML's `trajMeasure alg (Environment.bandit ν)` with the action
  `IT.action n` and the reward `IT.feedback n` at the round `n` (rounds from `0`).
* "We may assume that the bandit is built from the stacks" (i) and "every batched learner can be
  realized on the stacks and on an independent internal randomization" (iii) are one existential
  realization: a probability space `(Ω, P)` (`Ω : Type`), the randomization
  `U : ℕ → Ω → unitInterval` (independent, each of law `volume`, the uniform law on `[0, 1]`), the
  stacks `X : α → ℕ → Ω → ℝ` (indexed from `0`: `X c k` is the paper's `X_(c,k+1)`; independent as
  a family indexed by `α × ℕ`, `HasLaw (X c k) (ν c)`, values in `[0, 1]`), `U` independent of the
  stacks, and the actions `A : ℕ → Ω → α`. The reward of the round `n` is
  `X (A n) (pullCount A (A n) n)`: the stack value of the pulled arm at its number of earlier pulls
  (the paper's "the `k`-th pull of `c` receives `X_(c,k)`"). "Same law as in the original run" is
  the equality of the laws of the processes `n ↦ (A_n, R_n)` (`Measure.map`), which gives the law
  of the counts.
* (iii): the paper's rounds `1, …, t_(ℓ+1)` are the rounds `n < t_(ℓ+1)`, and `N_a(t_ℓ)` is
  `pullCount A a (g.t ℓ)`. The values `X_(a,1), …, X_(a,N)` (a variable number of them) are passed
  as the stacks in which the values of `a` from the index `N` on (0-based) are replaced by `0`;
  "a measurable function of `U`, of the stacks of the arms `c ≠ a` and of `X_(a,1), …, X_(a,N)`"
  is a measurable `F` of `U` and of these masked stacks, and "the event `{N_a(t_ℓ) = n}` only
  depends on …" is: it is the preimage of a measurable set by `U` and the stacks masked from the
  index `n` on. -/
theorem Incognita.Statements.P000.stacks_realization {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (U : ℕ → Ω → unitInterval)
      (X : α → ℕ → Ω → ℝ) (A : ℕ → Ω → α),
      -- (i) the stacks: independent, `X_(c,k) ∼ ν_c`, values in `[0, 1]`
      ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P ∧
      (∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P) ∧
      (∀ c k ω, X c k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      -- (iii) the internal randomization: independent, uniform, independent of the stacks
      ProbabilityTheory.iIndepFun U P ∧
      (∀ n, ProbabilityTheory.HasLaw (U n) MeasureTheory.volume P) ∧
      ProbabilityTheory.IndepFun (fun ω n ↦ U n ω) (fun ω c k ↦ X c k ω) P ∧
      -- (i) the pulls read the stacks, and the run has the law of the run of `alg` on `ν`
      P.map (fun ω n ↦ (A n ω, X (A n ω) (Learning.pullCount A (A n ω) n ω) ω)) =
        (Learning.trajMeasure alg (Learning.Environment.bandit ν)).map
          (fun ω n ↦ (Learning.IT.action n ω, Learning.IT.feedback n ω)) ∧
      -- (iii) what the actions up to `t_(ℓ+1)` and the event `{N_a(t_ℓ) = n}` depend on
      ∀ (a : α) (ℓ : ℕ),
        (∃ F : (ℕ → unitInterval) × (α → ℕ → ℝ) → ℕ → α, Measurable F ∧
          ∀ ω, ∀ n < g.t (ℓ + 1), A n ω = F ((fun m ↦ U m ω),
            fun c k ↦ if c = a ∧ Learning.pullCount A a (g.t ℓ) ω ≤ k then 0 else X c k ω) n) ∧
        ∀ n : ℕ, ∃ S : Set ((ℕ → unitInterval) × (α → ℕ → ℝ)), MeasurableSet S ∧
          ∀ ω, Learning.pullCount A a (g.t ℓ) ω = n ↔
            ((fun m ↦ U m ω), fun c k ↦ if c = a ∧ n ≤ k then 0 else X c k ω) ∈ S := by
  sorry
