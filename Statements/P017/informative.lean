/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:informative`: at a tie, the less pulled arm is more informative -/

@[expose] public section

/-- [INC-P017, Lemma `lem:informative`, (i) and (ii)] Let `t ∈ (0, 1]`, let `s = (y, a)` be a state
and let `i ≠ k` be two arms with `m_i(t, s) = m_k(t, s)`. (i) If `a_i = a_k`, then `y_i = y_k`.
(ii) If `a_i > a_k`, then `q_i(t, s) < q_k(t, s)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention).
* The paper's `ρ` is the measure of Lemma `lem:prior`, under Assumption `ass:good`, which Theorem
  `thm:strict` refutes. The hypotheses here are those of the last sentence of the lemma, "the proof
  uses only that `ρ` is exchangeable, finite and satisfies `(eq:nondeg)`, and that all `a_l` are
  positive": `ρ` is a finite measure, `LimitGame.IsExchangeablePrior ρ` (exchangeable and carried
  by `S`), and `ρ({g : g_j ≠ g_l}) > 0` for all `j ≠ l`. The positivity of the `a_l` is in the
  definition of a state.
* A state is `s ∈ LimitGame.stateSpace α`; `m_k(t, s)` and `q_k(t, s)` are
  `LimitGame.postMean ρ t s k` and `LimitGame.postDispersion ρ t s k` (Definition `def:state`). -/
theorem Incognita.Statements.P017.informative
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    (hnd : ∀ j l : α, j ≠ l → 0 < ρ {g | g j ≠ g l})
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) {i k : α} (hik : i ≠ k)
    (htie : Incognita.StochasticBandits.LimitGame.postMean ρ t s i =
      Incognita.StochasticBandits.LimitGame.postMean ρ t s k) :
    (s.2 i = s.2 k → s.1 i = s.1 k) ∧
    (s.2 k < s.2 i → Incognita.StochasticBandits.LimitGame.postDispersion ρ t s i <
      Incognita.StochasticBandits.LimitGame.postDispersion ρ t s k) := by
  sorry
