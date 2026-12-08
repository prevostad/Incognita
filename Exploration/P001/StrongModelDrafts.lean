/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P001: drafts of `lem:g-disc`(a) and `lem:g-real` (not frozen, not reviewed)

Drafts of two statements on the strong model of [INC-P001, Definition `def:g-pol`], written by the
seventh statements pull request of P001 and left to the next one (size of the pull request,
AGENTS.md §6.1): `lem:g-disc`(a), with the objects `restartPath`, `cellPath` and
`scaledDriftPath` of its setting, and `lem:g-real`. Nothing here is a frozen statement: the
definitions are to be moved to `Incognita/StochasticBandits/LimitGameStrong.lean` with catalogue
entries, and the statements to `Statements/P001/discrete_cell_law.lean` and
`Statements/P001/realize_discrete.lean`, with their witnesses (for `realize_discrete`: the grid
`{0, 1}`, `p = (1/2, 1/2)`, `τ(t) = t/2`, `X = √(1/2) B`, given a two-dimensional Brownian
motion relative to a filtration).
-/

@[expose] public section

open scoped NNReal unitInterval

namespace Incognita.Exploration.P001

open Incognita.StochasticBandits.LimitGame

variable {α : Type*}

/-- The path `s ↦ y(a + s) - y(a)`, `y` restarted at the time `a` (the paper's `Y^{(i)}_k` for
`a = τ_k(t_i)`). -/
def restartPath (a : ℝ≥0) (y : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s ↦ y (a + s) - y a, by fun_prop⟩

/-- The **cell path** `c_i = (x(t_i + s (t_{i+1} - t_i)) - x(t_i))_{s ∈ [0, 1]}` of a path `x` on
the cell `[t_i, t_{i+1}]` of a grid [INC-P001, Lemma `lem:g-disc`]. -/
noncomputable def cellPath (g : TimeGrid) (i : Fin g.m) (x : C(I, α → ℝ)) :
    C(I, α → ℝ) :=
  ⟨fun s ↦ x (Set.projIcc 0 1 zero_le_one
      ((g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) - g.t i.castSucc))) - x (g.t i.castSucc),
    by fun_prop⟩

/-- The path `(b_k h_k s + √b_k y_k(s))_{s ∈ [0, 1], k ∈ α}`: when the `y_k` are independent
standard Brownian motions, its law is the paper's `γ_h(b, ·)` [INC-P001, Lemma `lem:g-disc`]. -/
noncomputable def scaledDriftPath (h b : α → ℝ) (y : α → C(ℝ≥0, ℝ)) : C(I, α → ℝ) :=
  ⟨fun s k ↦ b k * h k * s + √(b k) * y k ⟨s, s.2.1⟩, by
    refine continuous_pi fun k ↦ ?_
    have : Continuous fun s : I ↦ (⟨s, s.2.1⟩ : ℝ≥0) := by fun_prop
    exact (continuous_const.mul continuous_subtype_val).add
      (continuous_const.mul ((y k).continuous.comp this))⟩


end Incognita.Exploration.P001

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
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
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
* The cell `i` is `i : Fin m`, `t_i` is `π.grid.t i.castSucc` and `t_{i+1}` is
  `π.grid.t i.succ`; the cell path is `Incognita.Exploration.P001.cellPath π.grid i`. -/
theorem Incognita.Exploration.P001.discrete_cell_law_draft
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (h : α → ℝ) (i : Fin π.grid.m) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
        (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i))
      (fun ω k ↦ Incognita.Exploration.P001.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k)) P ∧
    ProbabilityTheory.IdentDistrib
      (fun ω k ↦ Incognita.Exploration.P001.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k))
      (fun ω ↦ Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) P P ∧
    ∀ (φ : ℝ × C(unitInterval, α → ℝ) → ℝ) (ψ : C(unitInterval, α → ℝ) → ℝ),
      Measurable φ → Measurable ψ → (∃ C, ∀ z, |φ z| ≤ C) → (∃ C, ∀ x, |ψ x| ≤ C) →
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ψ (Incognita.Exploration.P001.cellPath π.grid i
          (π.obs (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)))) ∂P =
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ∫ ω', ψ (Incognita.Exploration.P001.scaledDriftPath h
          (fun k ↦ ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) *
            π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) i k)
          (Y ω')) ∂P ∂P := by
  sorry

/-- [INC-P001, Lemma `lem:g-real`] Let `(Ω̃, P̃)` carry a filtration `(𝒢̃_t)_{t ∈ [0,1]}`, a
`K`-dimensional `(𝒢̃_t)`-Brownian motion `B`, a grid `0 = t_0 < ⋯ < t_m = 1`, and
`𝒢̃_{t_i}`-measurable `p_i` in the simplex. Let `τ(0) := 0`, `X(0) := 0` and, for
`t ∈ [t_i, t_{i+1}]`, `τ(t) := τ(t_i) + (t - t_i) p_i` and
`X_k(t) := X_k(t_i) + √p_{ik} (B_k(t) - B_k(t_i))`. Then there is a discrete policy `π` on the
same grid with `Q^π = Law_P̃(X, τ)`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
* The `K`-dimensional `(𝒢̃_t)`-Brownian motion is `B : [0, 1] → Ω̃ → ℝ^α`, adapted, with
  continuous paths, `B(0) = 0`, and for `s ≤ t` the increment `B(t) - B(s)` independent of `𝒢̃_s`
  with law `𝒩(0, (t - s) I_K)` (the product of `gaussianReal 0 (t - s)`): the usual
  characterization.
* The grid is a `TimeGrid` `g`, the proportions are `p : Fin g.m → Ω̃ → ℝ^α`, `p i`
  measurable for `𝒢̃_{t_i}` with values in the simplex (LMLExplore's `simplex`). `X` and
  `τ` are random continuous paths given by their defining equations (on each cell
  `t_i ≤ t ≤ t_{i+1}`). "On the same grid" is `π.grid = g`; `Law_P̃(X, τ)` is the image of `P̃`
  by `ω ↦ (X ω, τ ω)`. -/
theorem Incognita.Exploration.P001.realize_discrete_draft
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
