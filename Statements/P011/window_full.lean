/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:window`: counts in a window of the full postponement `Π^(∞)`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:window`, the full postponement `Π^(∞)`] Lemma `lem:window` for the
variant with known batch ends of Definition `def:postponed` (`g̃ = g`, `T_k = t_(k+1)`,
`Δ_k = t_(k+1) - t_k`: the window is the whole batch `k + 1`): for `k ≥ 1`, a history `v` of length
`t_k` and an arm `c`, (i) `n'_c(t) = n_c(t)` for `t ≥ T_k` (that is `t = t_(k+1)`); (ii)
`n'_c(t) ≤ n_c(t) + m̄(v) 1(c ∈ F(v))` for `t ≤ T_k`; (iii) if `c ∉ F(v)`, then `n'_c(t) = 0` for
`t ≤ T_k - m̄(v)`; (iv) `m̄(v) 1(c ∈ F(v)) ≤ K m_c(v) / L_k²` and `m̄(v) < K Δ_k / L_k⁴`.

Differences of form with the paper: those of `Incognita.Statements.P011.window`, with `π g`, the
grid `g` and the window ends `T_k = t (k + 1)` in place of `π g̃`, `g̃` and `⌈t̃_k ^ y⌉₊` (the full
postponement `Incognita.BatchedBandits.fullPostponement π hdet`). -/
theorem Incognita.Statements.P011.window_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {k : ℕ} (hk : 1 ≤ k)
    (v : Learning.Hist Unit α ℝ (g.t k)) (c : α) :
    let σ := Incognita.BatchedBandits.batchActions (π g) (hdet g) v
    let s := g.t k
    let T := g.t (k + 1)
    let L := 1 + Real.log (g.t k)
    let a' := Incognita.BatchedBandits.Postponed.arm σ s T L
    let F := Incognita.BatchedBandits.Postponed.frequent σ s T L
    let mbar := Incognita.BatchedBandits.Postponed.rareCount σ s T L
    (∀ t : ℕ, T ≤ t → t ≤ g.t (k + 1) →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c =
        Incognita.BatchedBandits.Postponed.windowCount σ s t c) ∧
    (∀ t : ℕ, s < t → t ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c ≤
        Incognita.BatchedBandits.Postponed.windowCount σ s t c + if c ∈ F then mbar else 0) ∧
    (c ∉ F → ∀ t : ℕ, s < t → t + mbar ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c = 0) ∧
    (((if c ∈ F then mbar else 0 : ℕ) : ℝ) ≤
      Fintype.card α * (Incognita.BatchedBandits.Postponed.windowCount σ s T c : ℝ) / L ^ 2) ∧
    (mbar : ℝ) < Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ 4 := by
  sorry
