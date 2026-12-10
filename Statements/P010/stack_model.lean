/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P010, `lem:stack`: the stack model has the law of the game

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Lemma `lem:stack`] Let `σ` be a deterministic bandit algorithm and `ν ∈ 𝒫^K`. In the
stack model (the rewards of the arm `k` are the successive values of an i.i.d. sequence of law
`ν_k`, the sequences being independent across arms), the history of the first `T` rounds has the
law `Q^T_{σ,ν}`.

Differences of form with the paper:
* arms are a finite type `α` (with measurable singletons) with `2 ≤ Fintype.card α`;
  `ν ∈ 𝒫^K` is `ν ∈ unitBandits α`;
* the bandit algorithm `σ` is a transfer learner `π` at a source data `s` (the paper's `π(s)`, the
  only use of the lemma); "`σ` is deterministic" is: its action at the round `n` (0-based) after the
  history `h` of the rounds `< n` is the Dirac mass at `f n h`, for choice functions `f`; then
  `Q^T_{σ,ν}` is `onlineKernel π ν T s`. Every deterministic bandit algorithm is of this form (for
  instance the source-ignoring learner of an LML algorithm, at any `s`);
* the stack model is a probability space `(Ω, P)` with random variables `X k u` (`u ≥ 0`, the
  paper's `X_{k,u+1}`; measurable maps), independent as a family indexed by `α × ℕ`, with
  `X k u ∼ ν k`; its history of `T` rounds is `stackHist f X T`, whose round `n` pulls
  `A = f n (history of the rounds < n)` and receives `X A u`, `u` the number of earlier pulls of
  `A` (the paper's "the `u`-th pull of arm `k` returns `X_{k,u}`"); "has law" is the equality of
  the image measure with the law of the history. -/
theorem Incognita.Statements.P010.stack_model {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (π : TransferAlgorithm α)
    (s : Source α) (f : (n : ℕ) → (Fin n → α × ℝ) → α)
    (hπ : ∀ n h, π.policy n (s, h) = Measure.dirac (f n h)) (ν : Kernel α ℝ)
    (hν : ν ∈ unitBandits α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : α → ℕ → Ω → ℝ) (hXm : ∀ k u, Measurable (X k u))
    (hind : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (hlaw : ∀ k u, HasLaw (X k u) (ν k) P)
    (T : ℕ) :
    P.map (fun ω ↦ stackHist f (fun k u ↦ X k u ω) T) = onlineKernel π ν T s := by
  sorry
