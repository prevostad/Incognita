/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:window`: counts in a window of the postponement `Π^y`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:window`, the postponement `Π^y`] In the setting of Definition
`def:postponed` (`y ∈ (1, ∞)`, `Π` a deterministic learner of `𝓜_0`, a grid `g` and its thinned grid
`g̃`), let `k ≥ 1`, `v` a history of length `t̃_k` and `c` an arm. For `t̃_k < t ≤ t̃_(k+1)` let
`n_c(t) = |{t̃_k < s ≤ t : σ_s(v) = c}|` and `n'_c(t) = |{t̃_k < s ≤ t : a'_s(v) = c}|`. Then
(i) `n'_c(t) = n_c(t)` for `t ≥ T_k`; (ii) `n'_c(t) ≤ n_c(t) + m̄(v) 1(c ∈ F(v))` for `t ≤ T_k`;
(iii) if `c ∉ F(v)`, then `n'_c(t) = 0` for `t ≤ T_k - m̄(v)`; (iv)
`m̄(v) 1(c ∈ F(v)) ≤ K m_c(v) / L_k²` and `m̄(v) < K Δ_k / L_k⁴`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.virtual` (the
postponement and its objects, rounds from `0`, histories), and:
* `σ_s(v)` is `Incognita.BatchedBandits.batchActions (π g̃) (hdet g̃) v (s - 1)` (rounds from `0`),
  the construction of the proof of Lemma `lem:batchfn` that Definition `def:postponed` uses;
  `a'_s(v)` is `Postponed.arm σ (t̃_k) T_k L_k (s - 1)`, with `T_k = ⌈t̃_k ^ y⌉₊`,
  `L_k = 1 + log t̃_k`, `Δ_k = T_k - t̃_k`; `F(v)` is `Postponed.frequent`, `m̄(v)` is
  `Postponed.rareCount`, `m_c(v)` is `Postponed.windowCount σ t̃_k T_k c`.
* The paper's rounds `t̃_k < s ≤ t` are the rounds from `0` `t̃_k ≤ n < t`, so `n_c(t)` is
  `Postponed.windowCount σ t̃_k t c` and `n'_c(t)` is `Postponed.windowCount a' t̃_k t c`.
* `m̄(v) 1(c ∈ F(v))` is `if c ∈ F then m̄ else 0`; (iii) "`t ≤ T_k - m̄(v)`" is `t + m̄ ≤ T_k`.
* The hypotheses `hK` (`K ≥ 2`), `hπ` (`Π ∈ 𝓜_0`) and the determinism `hdet` are the setting of
  Definition `def:postponed`, kept although the claims are about the window only.
* The full postponement `Π^(∞)` (the lemma holds for both variants) is the frozen statement
  `Incognita.Statements.P011.window_full`. -/
theorem Incognita.Statements.P011.window {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {k : ℕ} (hk : 1 ≤ k)
    (v : Learning.Hist Unit α ℝ ((g.thin hy).t k)) (c : α) :
    let σ := Incognita.BatchedBandits.batchActions (π (g.thin hy)) (hdet _) v
    let s := (g.thin hy).t k
    let T := ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
    let L := 1 + Real.log ((g.thin hy).t k)
    let a' := Incognita.BatchedBandits.Postponed.arm σ s T L
    let F := Incognita.BatchedBandits.Postponed.frequent σ s T L
    let mbar := Incognita.BatchedBandits.Postponed.rareCount σ s T L
    (∀ t : ℕ, T ≤ t → t ≤ (g.thin hy).t (k + 1) →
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
