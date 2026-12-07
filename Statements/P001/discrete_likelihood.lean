/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `lem:g-disc`: discrete policies, the change of measure

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-disc`(c)] For every discrete policy `π`, every `h ∈ ℝ^K` and every
bounded measurable `Ψ` on `[0, 1] × C([0, 1], ℝ^K)`, `𝔼_h[Ψ(U, X)] = 𝔼_0[ℓ_h(X, τ) Ψ(U, X)]`. In
particular the law of `(X, τ)` under `ℙ_h` is `ℓ_h · Q^π`, and `r(π, h) = r(Q^π, h)`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
* `𝔼_h[Ψ(U, X)]` is the integral under `P` of `Ψ(U, X)` for the policy run on the drifted paths
  `drift α h Y`; `𝔼_0` runs it on `Y`. `Ψ` is a measurable function on `ℝ × C([0, 1], ℝ^α)`
  bounded by some `C` (its values at `u ∉ [0, 1]` do not matter: `U ∈ [0, 1]` a.s.); the
  integrals are Bochner integrals.
* `ℓ_h · Q^π` is `Q^π.withDensity (ofReal ∘ likelihood α h)`, and `r(Q^π, h)` is
  `LimitGame.risk α (π.law P U Y) h`, both in `[0, ∞]`. -/
theorem Incognita.Statements.P001.discrete_likelihood
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (h : α → ℝ) :
    (∀ Ψ : ℝ × C(unitInterval, α → ℝ) → ℝ, Measurable Ψ → (∃ C, ∀ z, |Ψ z| ≤ C) →
      ∫ ω, Ψ (U ω, π.obs (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) ∂P =
        ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h (π.run (U ω) (Y ω)) *
          Ψ (U ω, π.obs (U ω) (Y ω)) ∂P) ∧
    P.map (fun ω ↦ π.run (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) =
      (π.law P U Y).withDensity
        (fun ω ↦ ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω)) ∧
    π.risk P U Y h = Incognita.StochasticBandits.LimitGame.risk α (π.law P U Y) h := by
  sorry
