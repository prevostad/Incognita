/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:highC`: evidence in a high batch

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:highC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), for every run of HY: let `i ≥ 2`, `v ≤ Λ_i`, `r' ∈ [0, 1)` with
`m̃⋆_(i-1) ≤ r'`, and an arm `c` with `N_c(t_i) ≤ N̄` and `Y := v - log N̄ > 0`. Let
`D := 𝒦_inf(ν̃_c(t_(i-1)), r')`. Then `0 < D ≤ κ(r')` and `N_c(t_i) D ≥ Y`. Here
[INC-P000, Definition `def:water`] the water level of batch `i` is
`Λ_i = min_c (N_c(t_i) K̃_(i-1)(c) / x_(i-1)² + log N_c(t_i))`, `m̃⋆_(i-1)` is the pseudo-mean of
the leader `ĉ_(i-1)` at `t_(i-1)`, and `κ(μ) = log (1/(1-μ))`.

Differences of form with the paper:
* Arms, grid, parameters and runs as in `Incognita.Statements.P000.low_batches_mass`: `α` finite
  with `K = Fintype.card α ≥ 2`, `g : Grid (Fintype.card α)`; a run is a trajectory `(O, A, Y)` at
  `ω` with rewards in `[0, 1]` and `A n ω = HY.next … n (history O A Y n ω)` (the lemma is
  deterministic: it holds for every sequence of rewards in `[0, 1]`); `ϑ = g.hyTheta`,
  `γ = g.hyGamma`. The rewards are named `Y`, so the paper's `Y` is written `v - log N̄`.
* The statistics at `t_(i-1)` are computed from the history of the rounds before it: `m̃⋆_(i-1)`
  is `HY.pseudoMean w₀ h (g.t (i - 1)) (HY.leader w₀ h (g.t (i - 1)))`, and `D`, the divergence of
  the pseudo-empirical law `ν̃_c(t_(i-1))` (Definition `def:hy`, (1)) at the level `r'`, is HY's
  `HY.pseudoKinf w₀ h (g.t (i - 1)) c r'` (the dual formula, modelling decision 3), in `ℝ≥0∞`;
  the conclusions are written in `ℝ≥0∞` (`N_c(t_i) D ≥ Y` as `ofReal Y ≤ N_c(t_i) * D`).
* The water level is written as in `Incognita.Statements.P000.water_level_lift`, the infimum over
  the arms in `EReal`, and `v ≤ Λ_i` is compared in `EReal`; `N̄` is a real number.
* The batch `i`, the numbers `v`, `r'`, `N̄` and the arm `c` are universally quantified in the
  conclusion, after the run (the lemma holds on every run for all of them). -/
theorem Incognita.Statements.P000.high_batch_evidence {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω)) :
    ∀ i : ℕ, 2 ≤ i → ∀ v : ℝ,
      ((v : ℝ) : EReal) ≤ ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
          Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
        ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)) →
      ∀ r' : ℝ, 0 ≤ r' → r' < 1 →
      Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (i - 1)) ω)
          (g.t (i - 1)) (Incognita.BatchedBandits.HY.leader w₀
            (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ r' →
      ∀ (c : α) (Nb : ℝ), (Learning.pullCount A c (g.t i) ω : ℝ) ≤ Nb → 0 < v - Real.log Nb →
        0 < Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c r' ∧
          Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c r' ≤ ENNReal.ofReal (Real.log (1 / (1 - r'))) ∧
          ENNReal.ofReal (v - Real.log Nb) ≤ (Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c r' := by
  sorry
