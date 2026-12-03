/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:lowmass`: low batches carry few pulls

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:lowmass`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`): for every run of HY, every `ℓ > ℓ_W` and every `v ≥ 0`, there is a set `E` of
at most `K` batches such that `∑_{ℓ_W ≤ i < ℓ, Λ_i < v, i ∉ E} B_i ≤ K e^v`, where
`B_i = t_i - t_(i-1)` and [INC-P000, Definition `def:water`] the water level of batch `i` is
`Λ_i = min_c (N_c(t_i) K̃_(i-1)(c) / x_(i-1)² + log N_c(t_i))` and `ℓ_W` is the smallest `j ≥ 2`
such that every `j' ≥ j` satisfies `t_(j'-1) ≥ e^e`, `U_(j') + K ≤ t_(j'-1)` and
`t_(j'-1)^(1+ϑ_(j'-1)) - t_(j'-1) - 1 ≥ K t_(j'-1)`.

Differences of form with the paper:
* Arms, grid and runs as in `Incognita.Statements.P000.imed_round`: `α` finite with
  `K = Fintype.card α ≥ 2`, `g : Grid (Fintype.card α)`; a run is a trajectory `(O, A, Y)` at
  `ω` with rewards in `[0, 1]` and `A n ω = HY.next … n (history O A Y n ω)`. The parameters are
  those of the appendix: `w₀ ≥ 0`, `β ≥ 2`, margins `ωs` with `ω_ℓ ∈ (0, 1]` non-increasing for
  `ℓ ≥ 1` and `ωs → 0`, `ϑ = g.hyTheta`, `γ = g.hyGamma`; `x_ℓ → 1` is
  `Filter.Tendsto g.ratio Filter.atTop (nhds 1)`. `U_j` is `g.netSize β j`.
* `ℓ_W` is written with its definition unfolded: the statement is made for every `lW ≥ 2` from
  which the three conditions hold (`hW`). This is equivalent to the statement for `ℓ_W`: `ℓ_W` is
  such an `lW`, and for every other one `lW ≥ ℓ_W`, so the sum over `[lW, ℓ)` is a part of the sum
  over `[ℓ_W, ℓ)` (nonnegative terms) and `ℓ > lW` implies `ℓ > ℓ_W`.
* `K̃_(i-1)(c)` is computed at `t_(i-1)` from the history of the rounds before it, in `ℝ≥0∞`; the
  water level is the infimum over the arms (a minimum over a finite set) in `EReal`, as in
  `Incognita.Statements.P000.water_level_lift`; `Λ_i < v` is compared in `EReal`. `E` is a
  `Finset ℕ`; the batches `ℓ_W ≤ i < ℓ` are `Finset.Ico lW ℓ`. -/
theorem Incognita.Statements.P000.low_batches_mass {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1) :
    ∀ ℓ : ℕ, lW < ℓ → ∀ v : ℝ, 0 ≤ v → ∃ E : Finset ℕ, E.card ≤ Fintype.card α ∧
      ∑ i ∈ (Finset.Ico lW ℓ).filter (fun i ↦
          (⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
              Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
                (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
            ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal))) < ((v : ℝ) : EReal) ∧
          i ∉ E),
        ((g.t i : ℝ) - g.t (i - 1)) ≤ Fintype.card α * Real.exp v := by
  sorry
