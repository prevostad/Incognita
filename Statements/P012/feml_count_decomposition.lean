/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:decomp`: forced pulls and wrong decisions

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:decomp`] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`, `w` a
covering allocation and `ε > 0`. Pathwise, for every `ℓ ≥ 2`, every instance generating the
rewards, every `θ ∈ Θ` and every arm `b ≠ a⋆(θ)`, `FEML(w, ε)` has
`N_b(t_ℓ) ≤ t_1 + 1 + (1 + ε) w_b lev(t_ℓ) + ∑_{j=1}^{ℓ-1} B_{j+1} 1(a⋆(θ̂_j) ≠ a⋆(θ))`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. A run of
`FEML` is a trajectory `(O, A, Y)` at an outcome `ω` whose every action is the rule of `FEML`
applied to the history: `A n ω = FEML.next … n (history O A Y n ω)`; `ω` only labels the run, and no
probability is involved ("pathwise"). The rewards are any real numbers, so that every instance
generating them is covered. `N_b(t)` is `pullCount A b t ω` (the pulls in the paper's rounds
`1, …, t`), and `B_{j+1} = t_{j+1} - t_j` is a difference of reals. -/
theorem Incognita.Statements.P012.feml_count_decomposition {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.FEML.next eΘ e w ε g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {b : α}
    (hb : b ≠ Bandits.bestArm θ) :
    (Learning.pullCount A b (g.t ℓ) ω : ℝ) ≤
      g.t 1 + 1 + (1 + ε) * w b * g.explorationLevel (g.t ℓ) +
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), ((g.t (j + 1) : ℝ) - g.t j) *
          (if Bandits.bestArm (Incognita.BatchedBandits.FEML.mle eΘ
              (Learning.history O A Y (g.t j) ω) (g.t j) : ProbabilityTheory.Kernel α ℝ) ≠
            Bandits.bestArm θ then 1 else 0) := by
  sorry
