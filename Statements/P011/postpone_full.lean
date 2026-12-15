/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `prop:postpone`: counts of the full postponement `Π^(∞)`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Proposition `prop:postpone`(a)–(c), the full postponement `Π^(∞)`] The last
sentence of the proposition: (a)–(c) hold with `E' = E_(ν, π^(∞),g)` and `g̃ = g` (so
`e_c(t) = E_(ν, π^g)[N_c(t)]`, `T_k = t_(k+1)`, `Δ_k = t_(k+1) - t_k`, `L_k = 1 + log t_k`): for
every `k ≥ 1`, (a) `E'[N_c(t_k)] = e_c(t_k)`; (b) for `t_k < t ≤ t_(k+1)`,
`E'[N_c(t)] ≤ e_c(t) + K e_c(t_(k+1)) / L_k²`; (c) if `L_k⁴ ≥ K + 1` and `Δ_k ≥ L_k^(2K+4)`, then
`t*_k = t_k + ⌊Δ_k / L_k^(2K+4)⌋` satisfies `t_k < t*_k ≤ T_k` and
`E'[N_c(t*_k)] ≤ e_c(t_k) + e_c(t_(k+1)) / L_k²`.

Differences of form with the paper: those of `Incognita.Statements.P011.postpone`, with `π g`, the
grid `g` and the window ends `T_k = t (k + 1)` in place of `π g̃`, `g̃` and `⌈t̃_k ^ y⌉₊` (the full
postponement `Incognita.BatchedBandits.fullPostponement π hdet`). -/
theorem Incognita.Statements.P011.postpone_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α) :
    let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))
    let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
        (Learning.Environment.bandit ν))
    ∀ k : ℕ, 1 ≤ k →
      let s := g.t k
      let T := g.t (k + 1)
      let L := 1 + Real.log (g.t k)
      e' s = e s ∧
      (∀ t : ℕ, s < t → t ≤ g.t (k + 1) →
        e' t ≤ e t + Fintype.card α * e (g.t (k + 1)) / L ^ 2) ∧
      ((Fintype.card α : ℝ) + 1 ≤ L ^ 4 → L ^ (2 * Fintype.card α + 4) ≤ ((T - s : ℕ) : ℝ) →
        let tstar := s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊
        s < tstar ∧ tstar ≤ T ∧ e' tstar ≤ e s + e (g.t (k + 1)) / L ^ 2) := by
  sorry
