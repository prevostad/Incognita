/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:stacks`(ii): the run of HY on the reward stacks

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:stacks`(ii)] When the bandit is built from the reward stacks
[INC-P000, Definition `def:stacks`] (the `k`-th pull of `c` receives `X_(c,k)`), the run of HY
[INC-P000, Definition `def:hy`] is a deterministic function of the stacks, and at every batch end
`t_ℓ` the statistics `ν̂_c(t_ℓ) = ν̂_(c,N_c(t_ℓ))` and `m̂_c(t_ℓ) = m̂_(c,N_c(t_ℓ))` of the first
`N_c(t_ℓ)` values of the stack of `c` are the empirical distribution and the mean of the rewards of
`c` observed up to `t_ℓ`.

Differences of form with the paper:
* Arms, grid and the parameters of HY as in `Incognita.Statements.P000.imed_round` (`w₀ ≥ 0`,
  `β ≥ 2`, and for `ℓ ≥ 1` margins `ω_ℓ ∈ (0, 1]` non-increasing, `ϑ_ℓ ∈ (0, 1]`,
  `γ_ℓ ∈ (0, 1/2]`).
* An outcome of the stacks is `X : α → ℕ → ℝ` with values in `[0, 1]`, `X c k` the reward of the
  `(k + 1)`-th pull of `c` (indices from `0`), and a run of HY on it is a run as in
  `Incognita.Statements.P000.imed_round` (`A n ω = HY.next … n (history O A Y n ω)` for every
  round `n`, rounds from `0`) whose reward at the round `n` is
  `Y n ω = X (A n ω) (pullCount A (A n ω) n ω)`, as in
  `Incognita.Statements.P000.leader_xsup` (modelling decision 17).
* "The run is a deterministic function of the stacks" is: two runs of HY with the same parameters
  on the same outcome `X` (on any types of outcomes `Ω`, `Ω'`) have the same actions at every
  round.
* At the batch end `t_ℓ` (the rounds `n < t_ℓ`; `N_c(t_ℓ)` is `pullCount A c (g.t ℓ) ω`), the
  empirical distribution of the observed rewards of `c` is
  `N⁻¹ • ∑_(n < t_ℓ, A_n = c) δ_(Y_n)` and their mean is `(∑_(n < t_ℓ, A_n = c) Y_n) / N`; they are
  equal to `ν̂_(c,N) = N⁻¹ • ∑_(k < N) δ_(X c k)` and `m̂_(c,N) = (∑_(k < N) X c k) / N` (for
  `N = 0` both sides are the zero measure and `0`). -/
theorem Incognita.Statements.P000.stacks_hy_run {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {Ω' : Type*} (O' : ℕ → Ω' → Unit) (A' : ℕ → Ω' → α) (Y' : ℕ → Ω' → ℝ) (ω' : Ω')
    (hXY' : ∀ n, Y' n ω' = X (A' n ω') (Learning.pullCount A' (A' n ω') n ω'))
    (hrun' : ∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O' A' Y' n ω')) :
    -- the run is a deterministic function of the stacks
    (∀ n, A n ω = A' n ω') ∧
    -- the statistics at the batch ends are those of the stacks
    ∀ (ℓ : ℕ) (c : α),
      ((Learning.pullCount A c (g.t ℓ) ω : ENNReal)⁻¹ •
          ∑ n ∈ (Finset.range (g.t ℓ)).filter (fun n ↦ A n ω = c),
            MeasureTheory.Measure.dirac (Y n ω) =
        (Learning.pullCount A c (g.t ℓ) ω : ENNReal)⁻¹ •
          ∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω),
            MeasureTheory.Measure.dirac (X c k)) ∧
      (∑ n ∈ (Finset.range (g.t ℓ)).filter (fun n ↦ A n ω = c), Y n ω) /
          Learning.pullCount A c (g.t ℓ) ω =
        (∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω), X c k) /
          Learning.pullCount A c (g.t ℓ) ω := by
  sorry
