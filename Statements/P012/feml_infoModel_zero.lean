/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `thm:upper`, `thm:main`(ii): `FEML(w, ε)` is a deterministic learner of `𝓜_0`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:upper`, first claim; Theorem `thm:main`(ii), first claim] Let `Θ ⊆ 𝒫` be
finite and satisfy Assumption `ass:class`, let `w` be a covering allocation and `ε > 0`. Then
`FEML(w, ε)` is a deterministic learner of the doubly anytime model `𝓜_0` (and it does not depend
on `x`).

Differences of form with the paper. Those of the class and of the learners, common to the frozen
statements of P012, are listed in the docstrings of
`Incognita.Statements.P012.boundary_le_structured` and `Incognita.Statements.P012.one_batch_ahead`.
Those common to the statements about `FEML`:
* "`Θ` finite and ordered" (Definition `def:mle`) is an enumeration `eΘ : Fin M ≃ Θ`, which makes
  `Θ` finite; the statements hold for every order. "An ordered set of arms" (Algorithm 1) is an
  enumeration `e : Fin K ≃ α`, `K = Fintype.card α`. `[Nonempty Θ]` is implied by `θ ∈ Θ` (the
  class contains the true instance) and only makes the maximum-likelihood instance well defined.
* `FEML(w, ε)` on the grid `g` is `feml eΘ e w ε g` (Definition `def:feml`), the learner for
  imposed grids is the family `g ↦ feml eΘ e w ε g`. A covering allocation is `w : α → ℝ≥0` with
  `IsCovering Θ w`.
* Rounds are numbered from `0`: the paper's round `t` is the round `n = t - 1`, and its action is
  `FEML.next eΘ e w ε g n h`, `h` the history of the rounds `0, …, n - 1`. The exploration level
  `lev(t)` is `g.explorationLevel t`, at the paper's round `t`; the likelihood `Lik_{t_ℓ}` and the
  instance `θ̂_ℓ` are `FEML.likelihood Θ _ h (g.t ℓ)` and `FEML.mle eΘ h (g.t ℓ)`, `h` the history
  of the rounds `< t ℓ`. The densities `f_{θ,b}` are Mathlib's Radon–Nikodym derivatives, one fixed
  version of the paper's densities.
* `limsup` is that of `ℝ≥0∞`, of ratios that enter through `ENNReal.ofReal` (they are
  nonnegative).

Here "deterministic" is LML's `Algorithm.IsDeterministic`, on every grid, and "does not depend on
`x`" is visible on the family `g ↦ feml eΘ e w ε g`, which has no such parameter. -/
theorem Incognita.Statements.P012.feml_infoModel_zero {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.feml eΘ e w ε g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) := by
  sorry
