/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `cor:g-cont`: continuous batched policies suffice

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:g-cont`] Let `H ⊂ ℝ^K` be compact and `Π` a Borel probability on
`ℝ^K` with `∫ spr(h) Π(dh) < ∞`, `spr(h) = max_k h_k - min_k h_k`. Then
`V^♭(H) = V_K(H) = inf {sup_{h ∈ H} r(π, h) : π ∈ ℬ with continuous rules}` and
`B_K(Π) = inf {∫ r(π, h) Π(dh) : π ∈ ℬ with continuous rules}`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
* `V^♭(H)` is `batchedValueOn α P U Y H` (the infimum over the batched policies, `π.IsBatched`),
  `V_K(H)` is `valueOn α H` and `B_K(Π)` is `bayesValue α Π`; a batched policy with continuous
  rules is `π.IsBatchedContinuous`. All values are in `[0, ∞]`; `∫ r(π, h) Π(dh)` is a lower
  Lebesgue integral, and `∫ spr dΠ < ∞` is `∫⁻ ofReal (spr h) dΠ < ∞`. -/
theorem Incognita.Statements.P001.batched_continuous_values
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (H : Set (α → ℝ)) (hH : IsCompact H)
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior]
    (hprior : ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior < ⊤) :
    Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H =
      Incognita.StochasticBandits.LimitGame.valueOn α H ∧
    Incognita.StochasticBandits.LimitGame.valueOn α H =
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (_ : π.IsBatchedContinuous),
        ⨆ h ∈ H, π.risk P U Y h ∧
    Incognita.StochasticBandits.LimitGame.bayesValue α prior =
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (_ : π.IsBatchedContinuous),
        ∫⁻ h, π.risk P U Y h ∂prior := by
  sorry
