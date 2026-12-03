/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:imedround`: IMED rounds

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:imedround`] For every run of `HY(w₀, β, ω, ϑ, γ)` on every sequence of
rewards in `[0, 1]` (the setting of the appendix "Deterministic properties of HY"): let `ℓ ≥ 1`
and let `c ≠ ĉ_ℓ` be pulled at an IMED round `t` of batch `ℓ + 1`. Then `K̃_ℓ(c) < ∞` and
`N_c(t - 1) K̃_ℓ(c) + x_ℓ² log N_c(t - 1) < x_ℓ² log t`. Consequently, if `K̃_ℓ(c) ≥ D > 0`, then
every round `t'` of batch `ℓ + 1` with `t' ≤ s_ℓ` satisfies
`N_c(t') ≤ max(N_c(t_ℓ), 1 + x_ℓ² log t' / D)`.

Differences of form with the paper:
* Arms: a finite type `α` (`K = Fintype.card α ≥ 2`, `hK`); `[Nonempty α]` (implied by `hK`) is
  needed to define the leader. The grid is `g : Incognita.BatchedBandits.Grid (Fintype.card α)`
  [INC-P006]; `x_ℓ` is `g.ratio ℓ`, `s_ℓ = ⌊t_ℓ^(1+ϑ_ℓ)⌋` is `g.imedEnd θ ℓ`.
* The parameters of Definition `def:hy` are `w₀ ≥ 0`, `β ≥ 2` and sequences `ωs`, `θ`, `γ : ℕ → ℝ`
  with, for the batches `ℓ ≥ 1`, `ω_ℓ ∈ (0, 1]` non-increasing, `ϑ_ℓ ∈ (0, 1]`,
  `γ_ℓ ∈ (0, 1/2]` (the grid is fixed, so "deterministic functions of `t_1, …, t_ℓ`" is any
  sequence).
* A run of HY on a sequence of rewards is a trajectory `(O, A, Y)` at an outcome `ω` (LML's
  `history O A Y n ω` is the history of the rounds `0, …, n - 1`) whose rewards are in `[0, 1]`
  and whose every action is HY's rule applied to the history: `A n ω = HY.next … n (history …)`
  (`Incognita.BatchedBandits.HY.next`, Definition `def:hy`, ties broken by fixed rules). The
  outcome `ω` only labels the run; no probability is involved.
* Rounds are numbered from `0`: the paper's round `t` is the round `n = t - 1`; "a round `t` of
  batch `ℓ + 1`" is `g.batchOf n = ℓ + 1`, an IMED round is `n + 1 ≤ s_ℓ`, `N_c(t - 1)` (pulls in
  the rounds `1, …, t - 1`) is `pullCount A c n ω`, and `log t` is `Real.log (n + 1)`. In the
  consequence, `t'` is the paper's round itself, with `t_ℓ < t' ≤ t_(ℓ+1)` and `t' ≤ s_ℓ`, and
  `N_c(t')` is `pullCount A c t' ω` (pulls in the paper's rounds `1, …, t'`).
* The leader `ĉ_ℓ` and the IMED divergence `K̃_ℓ(c)` are computed at the batch end `t_ℓ` from the
  history of the rounds before it: `HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ)` and
  `HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) c`, in `ℝ≥0∞` (`K̃ < ∞` is `≠ ⊤`). The
  inequality on the index is written in `ℝ` with `K̃_ℓ(c).toReal`, faithful since `K̃_ℓ(c) < ∞`
  is proved with it; `K̃_ℓ(c) ≥ D` is `ENNReal.ofReal D ≤ K̃_ℓ(c)`. -/
theorem Incognita.Statements.P000.imed_round {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ n : ℕ, g.batchOf n = ℓ + 1 → n + 1 ≤ g.imedEnd θ ℓ →
      A n ω ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) →
        Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (A n ω) ≠ ⊤ ∧
          (Learning.pullCount A (A n ω) n ω : ℝ) *
              (Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω)
                (g.t ℓ) (A n ω)).toReal +
            g.ratio ℓ ^ 2 * Real.log (Learning.pullCount A (A n ω) n ω) <
          g.ratio ℓ ^ 2 * Real.log ((n : ℝ) + 1)) ∧
    ∀ (c : α) (D : ℝ), 0 < D →
      ENNReal.ofReal D ≤
        Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) c →
      ∀ t' : ℕ, g.t ℓ < t' → t' ≤ g.t (ℓ + 1) → t' ≤ g.imedEnd θ ℓ →
        (Learning.pullCount A c t' ω : ℝ) ≤
          max (Learning.pullCount A c (g.t ℓ) ω : ℝ) (1 + g.ratio ℓ ^ 2 * Real.log t' / D) := by
  sorry
