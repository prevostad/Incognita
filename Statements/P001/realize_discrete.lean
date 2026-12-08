/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P001, `lem:g-real`: realization of piecewise constant controls

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-real`] Let `(Ω̃, P̃)` carry a filtration `(𝒢̃_t)_{t ∈ [0,1]}`, a
`K`-dimensional `(𝒢̃_t)`-Brownian motion `B`, a grid `0 = t_0 < ⋯ < t_m = 1`, and
`𝒢̃_{t_i}`-measurable `p_i` in the simplex. Let `τ(0) := 0`, `X(0) := 0` and, for
`t ∈ [t_i, t_{i+1}]`, `τ(t) := τ(t_i) + (t - t_i) p_i` and
`X_k(t) := X_k(t_i) + √p_{ik} (B_k(t) - B_k(t_i))`. Then there is a discrete policy `π` on the
same grid with `Q^π = Law_P̃(X, τ)`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.law P U Y` is `Q^π`.
* The `K`-dimensional `(𝒢̃_t)`-Brownian motion is `B : [0, 1] → Ω̃ → ℝ^α`, adapted, with
  continuous paths, `B(0) = 0`, and for `s ≤ t` the increment `B(t) - B(s)` independent of `𝒢̃_s`
  with law `𝒩(0, (t - s) I_K)` (the product of `gaussianReal 0 (t - s)`): the standard
  characterization.
* The grid is a `TimeGrid` `g`, the proportions are `p : Fin g.m → Ω̃ → ℝ^α`, `p i` measurable for
  `𝒢̃_{t_i}` with values in the simplex (LMLExplore's `simplex`). `X` and `τ` are random
  continuous paths given by their defining equations on each cell `[t_i, t_{i+1}]`. "On the same
  grid" is `π.grid = g`; `Law_P̃(X, τ)` is the image of `P̃` by `ω ↦ (X ω, τ ω)`. -/
theorem Incognita.Statements.P001.realize_discrete
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure P']
    (G : MeasureTheory.Filtration unitInterval mΩ') (B : unitInterval → Ω' → α → ℝ)
    (hBa : MeasureTheory.Adapted G B) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB0 : ∀ ω, B 0 ω = 0)
    (hBi : ∀ s t : unitInterval, s ≤ t →
      ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
        (G s) P')
    (hBl : ∀ s t : unitInterval, s ≤ t →
      ProbabilityTheory.HasLaw (fun ω ↦ B t ω - B s ω)
        (MeasureTheory.Measure.pi fun _ : α ↦
          ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P')
    (g : Incognita.StochasticBandits.LimitGame.TimeGrid) (p : Fin g.m → Ω' → α → ℝ)
    (hpm : ∀ i : Fin g.m, @Measurable Ω' (α → ℝ) (G (g.t i.castSucc)) _ (p i))
    (hp : ∀ i ω, p i ω ∈ LMLExplore.simplex α)
    (X τ : Ω' → C(unitInterval, α → ℝ))
    (hX0 : ∀ ω, X ω 0 = 0) (hτ0 : ∀ ω, τ ω 0 = 0)
    (hτ : ∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
      ∀ k, τ ω t k = τ ω (g.t i.castSucc) k + ((t : ℝ) - g.t i.castSucc) * p i ω k)
    (hX : ∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
      ∀ k, X ω t k = X ω (g.t i.castSucc) k +
        √(p i ω k) * (B t ω k - B (g.t i.castSucc) ω k)) :
    ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.grid = g ∧
      π.law P U Y = P'.map fun ω ↦ (X ω, τ ω) := by
  sorry
