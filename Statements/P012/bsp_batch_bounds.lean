/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-service`: deterministic bounds on the counts of `BSP` in a batch

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-service`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, run `BSP(ε)` on a grid, and
let `ℓ ≥ 1`. Pathwise:
(i) for every `b ≠ ĉ_ℓ`, `N_b(t_{ℓ+1}) ≤ max(N_b(t_ℓ), n_{ℓ,b}(t_{ℓ+1}))` and
`N_b(t_{ℓ+1}) - N_b(t_ℓ) ≤ K + U_{ℓ+1}`.
If moreover `B_{ℓ+1} ≥ 2K(K + U_{ℓ+1})`:
(ii) `N_{ĉ_ℓ}(t_{ℓ+1}) ≥ B_{ℓ+1}/2 ≥ U_{ℓ+1}`, so `ĉ_ℓ ∈ 𝒲_{ℓ+1}`;
(iii) if `ĉ_ℓ` is ambiguous, `N_b(t_{ℓ+1}) ≥ K + U_{ℓ+1}` for every `b`, so `𝒲_{ℓ+1}` is the set of
all the arms;
(iv) if `ĉ_ℓ` is certified, `N_b(t_{ℓ+1}) ≥ n_{ℓ,b}(⌈t_{ℓ+1}/2⌉)` for every `b ≠ ĉ_ℓ`.

Differences of form with the paper. Those of the class and of the learners, common to the frozen
statements of P012, are listed in the docstrings of
`Incognita.Statements.P012.boundary_le_structured` and `Incognita.Statements.P012.one_batch_ahead`.
Those common to the statements about `BSP`:
* `BSP(ε)` on the grid `g` is `bsp Θ e ε g` (Definition `def:bsp`), for every order `e : Fin K ≃ α`
  of the arms, `K = Fintype.card α`; `Θ_B` is `bernoulliClass α`.
* A run of `BSP` is a trajectory `(O, A, Y)` at an outcome `ω` whose every action is the rule of
  `BSP` applied to the history: `A n ω = BSP.next … n (history O A Y n ω)`; `ω` only labels the
  run, and no probability is involved ("pathwise"). The rewards are any real numbers, so that every
  instance generating them is covered. `N_b(t)` is `pullCount A b t ω`.
* With `H = history O A Y (g.t ℓ) ω`, the history of the rounds `< t ℓ`, the leader `ĉ_ℓ` is
  `BSP.leader e g ℓ H`, "certified" is `BSP.IsCertified Θ e ε g ℓ H` ("ambiguous" its negation),
  `n_{ℓ,b}(t)` is `BSP.target Θ e ε g ℓ H t b`, `U_j` is P000's `g.netSize 2 j`, and `b ∈ 𝒲_j` is
  P000's `HY.IsWellSampled _ (g.t j) (g.netSize 2 j) b`, that is `U_j ≤ 2 N_b(t_j)`.
* The sizes `B_j = t_j - t_{j-1}` are differences of reals; "`𝒲_{ℓ+1}` is not empty" in (ii)
  follows from `ĉ_ℓ ∈ 𝒲_{ℓ+1}`. -/
theorem Incognita.Statements.P012.bsp_batch_bounds {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.BSP.next Θ e ε g n (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : α}
    (hc : c = Incognita.BatchedBandits.BSP.leader e g ℓ (Learning.history O A Y (g.t ℓ) ω)) :
    (∀ b, b ≠ c →
      Learning.pullCount A b (g.t (ℓ + 1)) ω ≤ max (Learning.pullCount A b (g.t ℓ) ω)
        (Incognita.BatchedBandits.BSP.target Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω)
          (g.t (ℓ + 1)) b) ∧
      Learning.pullCount A b (g.t (ℓ + 1)) ω ≤ Learning.pullCount A b (g.t ℓ) ω +
        (Fintype.card α + g.netSize 2 (ℓ + 1))) ∧
    (2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤ (g.t (ℓ + 1) : ℝ) - g.t ℓ →
      (((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω ∧
        (g.netSize 2 (ℓ + 1) : ℝ) ≤ ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 ∧
        Incognita.BatchedBandits.HY.IsWellSampled (Learning.history O A Y (g.t (ℓ + 1)) ω)
          (g.t (ℓ + 1)) (g.netSize 2 (ℓ + 1)) c) ∧
      (¬ Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω) →
        ∀ b, Fintype.card α + g.netSize 2 (ℓ + 1) ≤ Learning.pullCount A b (g.t (ℓ + 1)) ω ∧
          Incognita.BatchedBandits.HY.IsWellSampled (Learning.history O A Y (g.t (ℓ + 1)) ω)
            (g.t (ℓ + 1)) (g.netSize 2 (ℓ + 1)) b) ∧
      (Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω) →
        ∀ b, b ≠ c →
          Incognita.BatchedBandits.BSP.target Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω)
            ⌈(g.t (ℓ + 1) : ℝ) / 2⌉₊ b ≤ Learning.pullCount A b (g.t (ℓ + 1)) ω)) := by
  sorry
