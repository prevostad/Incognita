/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:gauss`, first claim: the Gaussian bound on the likelihood at a state -/

@[expose] public section

/-- [INC-P017, Lemma `lem:gauss`, `(eq:gauss)`] For every state `s = (y, a)` and every `g ∈ S`,
that is `∑_k g_k = 0`, `Λ_g(s) ≤ exp(|g| |y| - ½ |g|² min_k a_k)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention). The
  Euclidean norm `|g|` is written `√(∑_k g_k²)`, since Lean's norm of `α → ℝ` is the maximum.
* A state is `s ∈ LimitGame.stateSpace α`, and `Λ_g(s)` is `LimitGame.stateLikelihood g s`
  (Definition `def:state`); `min_k a_k` is `⨅ k, s.2 k`.
* The paper states the lemma under Assumption `ass:good`, which Theorem `thm:strict` refutes. This
  inequality involves neither the policy nor the prior of the assumption, which is not a
  hypothesis. -/
theorem Incognita.Statements.P017.gauss_bound
    {α : Type*} [Fintype α] [Nontrivial α] {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) {g : α → ℝ}
    (hg : ∑ k, g k = 0) :
    Incognita.StochasticBandits.LimitGame.stateLikelihood g s ≤
      Real.exp (Real.sqrt (∑ k, g k ^ 2) * Real.sqrt (∑ k, s.1 k ^ 2) -
        (∑ k, g k ^ 2) * (⨅ k, s.2 k) / 2) := by
  sorry
