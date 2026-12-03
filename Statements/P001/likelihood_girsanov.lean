/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-like`(c): the change of instance

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-like`(c)] For a limit policy `Q` and `h ∈ ℝ^K`, under the probability
`ℓ_h · Q` the processes `X_k - h_k τ_k` are continuous martingales with
`⟨X_k - h_k τ_k, X_j - h_j τ_j⟩ = 1{k = j} τ_k`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `ℓ_h · Q` is
  `Q.withDensity (ofReal ∘ LimitGame.likelihood α h)` (Definition `def:risk`); that it is a
  probability is Lemma `lem:g-like`(a), the frozen statement `likelihood_martingale`.
* The brackets are written as in Definition `def:limit` (`LimitGame.IsLimitPolicy`), by the
  martingales that define them: `Y_k := X_k - h_k τ_k` and `Y_k Y_j - 1{k = j} τ_k` are
  martingales. The paths are continuous by definition of `Omega α`.
* The filtration is the coordinate filtration `LimitGame.filtration α` (Definition `def:alloc`);
  the paper's `(𝓕^Q_t)` (the augmented filtration) gives the same martingales for these adapted
  continuous processes, by its Lemma `lem:g-UA`. -/
theorem Incognita.Statements.P001.likelihood_girsanov
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ) :
    (∀ k, MeasureTheory.Martingale (fun t ω ↦ ω.1 t k - h k * ω.2 t k)
        (Incognita.StochasticBandits.LimitGame.filtration α)
        (Q.withDensity fun ω ↦
          ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω))) ∧
      ∀ k j, MeasureTheory.Martingale
        (fun t ω ↦ (ω.1 t k - h k * ω.2 t k) * (ω.1 t j - h j * ω.2 t j) -
          if k = j then ω.2 t k else 0)
        (Incognita.StochasticBandits.LimitGame.filtration α)
        (Q.withDensity fun ω ↦
          ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω)) := by
  sorry
