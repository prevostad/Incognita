/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:service`: the paced demands are served at every round

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:service`] For every run of `HY(w₀, β, ω, ϑ, γ)` on every sequence of
rewards in `[0, 1]`: let `ℓ ∈ Act` (batch `ℓ + 1` is activated) and let `t ∈ (s_ℓ, t_(ℓ+1)]` be a
paced round; `𝒞_ℓ` is the set of the non-leaders `c ≠ ĉ_ℓ`, `n_{ℓ,c}` the paced targets and
`Q_ℓ(t) = ∑_{c ∈ 𝒞_ℓ} (n_{ℓ,c}(t) - N_c(t))⁺` the backlog [INC-P000, Definition `def:backlog`].
(a) Every `c ∈ 𝒞_ℓ` satisfies `N_c(t) ≤ max(N_c(s_ℓ), n_{ℓ,c}(t))`, and is pulled at most
`U_(ℓ+1) + K - 1` times in the paced phase.
(b) If `s_ℓ log s_ℓ ≥ 2(K - 1) U_(ℓ+1)`, then
`Q_ℓ(t) ≤ max((K - 1)(U_(ℓ+1) + K - 1) - (t - s_ℓ), K - 1)`; in particular, if
`t - s_ℓ ≥ (K - 1)(U_(ℓ+1) + K - 1)`, then `N_c(t) ≥ n_{ℓ,c}(t) - (K - 1)` for every `c ∈ 𝒞_ℓ`.
(c) `ĉ_ℓ` is pulled at least `(t - s_ℓ) - (K - 1)(U_(ℓ+1) + K - 1)` times in `(s_ℓ, t]`.

Differences of form with the paper:
* Arms, grid, parameters and runs as in `Incognita.Statements.P000.imed_round`: `α` finite with
  `K = Fintype.card α ≥ 2`, `g : Grid (Fintype.card α)`, `w₀ ≥ 0`, `β ≥ 2`, `ω_ℓ ∈ (0, 1]`
  non-increasing, `ϑ_ℓ ∈ (0, 1]`, `γ_ℓ ∈ (0, 1/2]` for `ℓ ≥ 1`; a run is a trajectory
  `(O, A, Y)` at `ω` with rewards in `[0, 1]` and `A n ω = HY.next … n (history O A Y n ω)`.
* `ℓ ∈ Act` is `1 ≤ ℓ` and `s_ℓ < t_(ℓ+1)` (Definition `def:hy-vocab`), `s_ℓ` is
  `g.imedEnd θ ℓ`, `U_(ℓ+1)` is `g.netSize β (ℓ + 1)`. The paper's rounds `t` are kept (`t` and
  `s_ℓ` are natural numbers), and `N_c(t)`, the pulls in the paper's rounds `1, …, t`, is
  `pullCount A c t ω` (pulls in the 0-based rounds `0, …, t - 1`); the pulls in the paced phase
  `(s_ℓ, t_(ℓ+1)]` are `N_c(t_(ℓ+1)) - N_c(s_ℓ)`, those in `(s_ℓ, t]` are `N_c(t) - N_c(s_ℓ)`.
* The leader `ĉ_ℓ`, the threshold `h_ℓ` and the targets `n_{ℓ,c}(t)` are computed at the batch
  end `t_ℓ` from the history of the rounds before it, and are given as `L`, `thr` and `tgt` with
  their defining equations (`hL`, `hthr`, `htgt`): `h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² Λ̂_ℓ` with
  `Λ̂_1 = log t_1` and `Λ̂_ℓ = HY.threshold …` for `ℓ ≥ 2`, and
  `n_{ℓ,c}(t) = HY.target w₀ h_ℓ ω_ℓ x_ℓ² (log t) …` (Definition `def:hy`, (4)–(6)), exactly as
  `HY.next` uses them at the paced round `t`.
* All the quantities of (a)–(c) are natural numbers; the positive part `(·)⁺` of the backlog and
  the differences that may be negative in (b), (c) are the truncated subtraction of `ℕ`, which
  gives the same statements (`max(·, K - 1)` with `K - 1 ≥ 0`; a lower bound `≤ 0` on a count is
  empty). The condition of (b) is written in `ℝ`. -/
theorem Incognita.Statements.P000.paced_service {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hact : g.imedEnd θ ℓ < g.t (ℓ + 1))
    (L : α) (hL : L = Incognita.BatchedBandits.HY.leader w₀
      (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ))
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1))))
    (tgt : α → ℕ → ℕ) (htgt : ∀ c t, tgt c t = Incognita.BatchedBandits.HY.target w₀ thr (ωs ℓ)
      (g.ratio ℓ ^ 2) (Real.log t) (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)
      (g.netSize β (ℓ + 1)) c) :
    (∀ c, c ≠ L →
      (∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        Learning.pullCount A c t ω ≤ max (Learning.pullCount A c (g.imedEnd θ ℓ) ω) (tgt c t)) ∧
      Learning.pullCount A c (g.t (ℓ + 1)) ω - Learning.pullCount A c (g.imedEnd θ ℓ) ω ≤
        g.netSize β (ℓ + 1) + Fintype.card α - 1) ∧
    (2 * ((Fintype.card α : ℝ) - 1) * g.netSize β (ℓ + 1) ≤
        (g.imedEnd θ ℓ : ℝ) * Real.log (g.imedEnd θ ℓ) →
      ∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        (∑ c ∈ Finset.univ.erase L, (tgt c t - Learning.pullCount A c t ω) ≤
          max ((Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) -
            (t - g.imedEnd θ ℓ)) (Fintype.card α - 1)) ∧
        ((Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) ≤
            t - g.imedEnd θ ℓ →
          ∀ c, c ≠ L → tgt c t - (Fintype.card α - 1) ≤ Learning.pullCount A c t ω)) ∧
    ∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
      t - g.imedEnd θ ℓ - (Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) ≤
        Learning.pullCount A L t ω - Learning.pullCount A L (g.imedEnd θ ℓ) ω := by
  sorry
