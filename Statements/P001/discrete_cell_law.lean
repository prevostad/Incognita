/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `lem:g-disc`(a): conditional laws of the restarted paths and of the cell path

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-disc`(a)] Let `π` be a discrete policy with grid `(t_i)_{i ≤ m}` and
`h ∈ ℝ^K`; `𝒢_i := σ(U, X|_{[0, t_i]})`, `Y^{(i)}_k(s) := Y_k(τ_k(t_i) + s) - Y_k(τ_k(t_i))`,
`b_i := (t_{i+1} - t_i) p_i`, and `c_i` the cell path of `X` on `[t_i, t_{i+1}]`. Under `ℙ_h`,
conditionally on `𝒢_i`, the processes `Y^{(i)}_1, …, Y^{(i)}_K` are independent with laws
`𝕎_{h_1}, …, 𝕎_{h_K}`; hence the conditional law of `c_i` given `𝒢_i` is `γ_h(b_i, ·)`, the law of
`(b_k h_k s + √b_k W_k(s))_{s ∈ [0,1], k}` for independent standard Brownian motions `W_k`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies).
* Everything is under `ℙ_h`: the policy runs on the drifted paths `Yh = drift α h Y`.
  `X|_{[0,t_i]}` is the observed path stopped at `t_i`, `π.obsFrom Yh (π.props U Yh) i` (the path
  of the first `i` proportions), and `τ_k(t_i)` is `π.alloc U Yh (t_i)`; `Y^{(i)}_k` is
  `restartPath` of `Yh_k` at `τ_k(t_i)` (`toNNReal`: the own time is nonnegative).
* "Conditionally on `𝒢_i`, independent with laws `𝕎_{h_k}`" is: `Y^{(i)}` is independent of
  `(U, X stopped at t_i)` and has the law of `Yh` (whose law is `⨂_k 𝕎_{h_k}`), that is, a
  conditional law that is a constant kernel. The conditional law of `c_i` given `𝒢_i` is stated by
  its defining identity `E[φ(U, X|_{[0,t_i]}) ψ(c_i)] = E[φ(U, X|_{[0,t_i]}) ∫ ψ dγ_h(b_i, ·)]`
  for bounded measurable `φ`, `ψ`, with `γ_h(b, ·)` the law under `P` of `scaledDriftPath h b Y`,
  which is the paper's (the `Y_k` are independent standard Brownian motions).
* The cell `i` is `i : Fin m`, `t_i` is `π.grid.t i.castSucc` and `t_{i+1}` is `π.grid.t i.succ`;
  the cell path is `π.grid.cellPath i`. -/
theorem Incognita.Statements.P001.discrete_cell_law
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (h : α → ℝ) (i : Fin π.grid.m) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
        (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i))
      (fun ω k ↦ Incognita.StochasticBandits.LimitGame.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k)) P ∧
    ProbabilityTheory.IdentDistrib
      (fun ω k ↦ Incognita.StochasticBandits.LimitGame.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k))
      (fun ω ↦ Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) P P ∧
    ∀ (φ : ℝ × C(unitInterval, α → ℝ) → ℝ) (ψ : C(unitInterval, α → ℝ) → ℝ),
      Measurable φ → Measurable ψ → (∃ C, ∀ z, |φ z| ≤ C) → (∃ C, ∀ x, |ψ x| ≤ C) →
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ψ (π.grid.cellPath i
          (π.obs (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)))) ∂P =
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ∫ ω', ψ (Incognita.StochasticBandits.LimitGame.scaledDriftPath h
          (fun k ↦ ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) *
            π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) i k)
          (Y ω')) ∂P ∂P := by
  sorry
