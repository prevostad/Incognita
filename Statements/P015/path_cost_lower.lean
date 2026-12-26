/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:lower`: (i), two consecutive counts pay for a horizon three batches ahead

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:lower`(i)] Let `x ∈ (1, ∞)`, a grid with `x_ℓ → x`, `β > 0` and a
`β`-uniform batched learner, which may know the grid. Let `μ ∈ J^α` with `μ⋆ < max J` and let `a` be
a sub-optimal arm. For every `r ∈ [μ_a, μ⋆]` and every `ξ ∈ [μ_a, μ⋆)`,
`liminf_ℓ E_μ[V_ℓ(r, ξ)] / log t_{ℓ+3} ≥ 1`.

Conventions common to the frozen statements of P015 (the others refer to this list):
* Arms: a finite type `α` with the discrete σ-algebra, `K = Fintype.card α ≥ 2` (`hK`).
* Family (Definition `def:family`): the paper's `ν_∘` is `ρ : Measure ℝ`; the law `ν_m` of mean `m`
  is `ρ.expFamily id (ρ.natParam id m)`, the set of means `ψ'(Θ)` is `ρ.expFamilyMeans id`, where
  `Θ` is the interior of all the natural parameters (the largest choice), and `kl(m, m')` is
  `ρ.expFamilyDiv id m m'`, LMLExplore's closed form of the divergence. The compact interval is
  `J = Set.Icc j₀ j₁` with `j₀ < j₁`, included in the set of means (`hj`, `hJ`). This implies
  `ρ ≠ 0` and `ψ'' > 0`. The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`.
* Instances (Definition `def:instance`): the vector of means is `μ : α → ℝ`, the kernel of the
  rewards is `meanBandit ρ μ`; `μ⋆` is `⨆ c, μ c`, "`a` is sub-optimal" is `μ a < ⨆ c, μ c`, and the
  instance `μ^{(m)}` is `Function.update μ a m`. `[IsMarkovKernel (meanBandit ρ μ)]` follows from
  the hypotheses on the means and only makes `Environment.bandit` well formed.
* Grid: `g : Grid (Fintype.card α)` [INC-P006], and `𝒢_x` is `Tendsto g.ratio atTop (nhds x)`.
  Rounds are numbered from `0`: the paper's `N_c(t)` is `pullCount IT.action c t`.
* Learner: `alg : Algorithm Unit α ℝ` with `IsBatched alg g`; it may depend on the whole grid.
  Consistency and `β`-uniformity (Definition `def:uniform`) are `IsConsistentAtBatchEnds` and
  `IsGapUniform` on the class `meanClass ρ J`. `E_μ` is the integral under
  `trajMeasure alg (Environment.bandit (meanBandit ρ μ))`.
* The paper's mean `ρ` is `r`. The costs (Definition `def:costs`) are
  `Φ₁(ξ) = tiltCost ρ β μ⋆ (μ a) ξ` and `Φ₂(r, ξ) = tiltCost ρ β μ⋆ r ξ`; `V_ℓ(r, ξ)` is `pathCost`.
* `liminf u ≥ L` is `∀ c < L, ∀ᶠ ℓ in atTop, c < u ℓ`, `limsup u ≥ L` is
  `∀ c < L, ∃ᶠ ℓ in atTop, c < u ℓ`, and `limsup u > L` is `∃ c > L, ∃ᶠ ℓ in atTop, c < u ℓ`: the
  real `Filter.liminf` and `Filter.limsup` take junk values on unbounded sequences. The terms at
  `ℓ = 0` do not matter. -/
theorem Incognita.Statements.P015.path_cost_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β)
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c)) :
    ∀ c < (1 : ℝ), ∀ᶠ ℓ in atTop,
      c < (∫ ω, pathCost ρ β g μ IT.action a r ξ ℓ ω
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t (ℓ + 3)) := by
  sorry
