/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:tracking`: the forced pulls keep up with the exploration level

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:tracking`] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`, `w` a
covering allocation and `ε > 0`. Let a grid have `x̄ = sup_j x_j < ∞`, let `W = ∑_c w_c`,
`r_0 = max(t_1 + 1, ⌈4 (1 + ε) W x̄⌉)` and `c_0 = (1 + ε) W lev(r_0) + 2K + 1`. Pathwise, under
every instance, `FEML(w, ε)` satisfies `N_c(t) ≥ (1 + ε) w_c lev(t) - c_0` for every round
`t ≥ max(r_0 - 1, t_1 + 1)` and every arm `c`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. A run of
`FEML` is a trajectory `(O, A, Y)` at an outcome `ω` whose every action is the rule of `FEML`
applied to the history: `A n ω = FEML.next … n (history O A Y n ω)`; `ω` only labels the run, and no
probability is involved ("pathwise"). The rewards are any real numbers, so that every instance
generating them is covered. `N_b(t)` is `pullCount A b t ω` (the pulls in the paper's rounds
`1, …, t`). The supremum `x̄` is `⨆ j, g.ratio j` under the hypothesis that the ratios
are bounded (the index `j = 0`, which the paper does not use, has the value `x_1 = 1`). `r_0` and
`c_0` are given by their defining equations; `r_0 ≥ 1`, so `r_0 - 1` is not truncated, and the
ceiling of a nonnegative real is `⌈·⌉₊`. -/
theorem Incognita.Statements.P012.feml_tracking {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.FEML.next eΘ e w ε g n
      (Learning.history O A Y n ω))
    (hbdd : BddAbove (Set.range g.ratio)) {r₀ : ℕ}
    (hr₀ : r₀ = max (g.t 1 + 1) ⌈4 * (1 + ε) * (∑ c, (w c : ℝ)) * ⨆ j, g.ratio j⌉₊) {c₀ : ℝ}
    (hc₀ : c₀ = (1 + ε) * (∑ c, (w c : ℝ)) * g.explorationLevel r₀ + 2 * Fintype.card α + 1)
    {t : ℕ} (ht : max (r₀ - 1) (g.t 1 + 1) ≤ t) (c : α) :
    (1 + ε) * w c * g.explorationLevel t - c₀ ≤ Learning.pullCount A c t ω := by
  sorry
