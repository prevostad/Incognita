/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `prop:postpone`: counts of the postponement `Π^y`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Proposition `prop:postpone`(a)–(c), the postponement `Π^y`] Let `y ∈ (1, ∞)`, `Π` a
deterministic learner of `𝓜_0`, `g` a grid, `ν` an instance and `c` an arm. Write
`e_c(t) = E_(ν, π^g̃)[N_c(t)]` and `E' = E_(ν, π^(y),g)`. Then, for every `k ≥ 1`:
(a) `E'[N_c(t̃_k)] = e_c(t̃_k)`;
(b) for every round `t` with `t̃_k < t ≤ t̃_(k+1)`, `E'[N_c(t)] ≤ e_c(t) + K e_c(t̃_(k+1)) / L_k²`;
(c) if `L_k⁴ ≥ K + 1` and `Δ_k ≥ L_k^(2K+4)`, the round `t*_k = t̃_k + ⌊Δ_k / L_k^(2K+4)⌋`
satisfies `t̃_k < t*_k ≤ T_k` and `E'[N_c(t*_k)] ≤ e_c(t̃_k) + e_c(t̃_(k+1)) / L_k²`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.virtual` (the
postponement and its objects, histories, instances) and of `Incognita.Statements.P011.main_lower`
(counts and their expectations), and:
* `N_c(t)` is LML's `pullCount IT.action c t` (the pulls of `c` at the rounds `0, …, t - 1`, the
  paper's rounds `1, …, t`), so every quantity is evaluated at the paper's `t`;
  `e_c(t)` is its expectation under `trajMeasure (π g̃) (bandit ν)` and `E'[N_c(t)]` under
  `trajMeasure (postponement π hdet hy g) (bandit ν)`.
* `T_k = ⌈t̃_k ^ y⌉₊`, `L_k = 1 + log t̃_k` (natural logarithm), `Δ_k = T_k - t̃_k`, and `⌊·⌋` is
  `Nat.floor`.
* The full postponement `Π^(∞)` (the last sentence of the proposition) is the frozen statement
  `Incognita.Statements.P011.postpone_full`.
* The hypothesis `hK` (`K ≥ 2` arms) is the setting of the paper (Definition `def:instance`). -/
theorem Incognita.Statements.P011.postpone {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α) :
    let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν))
    let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
        (Learning.Environment.bandit ν))
    ∀ k : ℕ, 1 ≤ k →
      let s := (g.thin hy).t k
      let T := ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
      let L := 1 + Real.log ((g.thin hy).t k)
      e' s = e s ∧
      (∀ t : ℕ, s < t → t ≤ (g.thin hy).t (k + 1) →
        e' t ≤ e t + Fintype.card α * e ((g.thin hy).t (k + 1)) / L ^ 2) ∧
      ((Fintype.card α : ℝ) + 1 ≤ L ^ 4 → L ^ (2 * Fintype.card α + 4) ≤ ((T - s : ℕ) : ℝ) →
        let tstar := s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊
        s < tstar ∧ tstar ≤ T ∧ e' tstar ≤ e s + e ((g.thin hy).t (k + 1)) / L ^ 2) := by
  sorry
