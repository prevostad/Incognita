/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `cor:incompatible`: the constant `x²` excludes polynomial bounds

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Corollary `cor:incompatible`] Let `x ∈ (1, ∞)` and a grid with `x_ℓ → x`. Let `q > 0`
and let `φ : [2, ∞) → [1, ∞)` satisfy `φ(t) / t^p → 0` as `t → ∞` for every `p > 0`, with `φ`
bounded on bounded sets. Assume that a batched learner, which may know the grid, satisfies
`E_μ[N_c(t_ℓ)] ≤ φ(t_ℓ) Δ_c^{-2q}` for every `μ ∈ J^α`, every sub-optimal arm `c` and every `ℓ ≥ 1`.
Then, for every `μ ∈ J^α` with `μ⋆ < max J` and every sub-optimal arm `a`,
`limsup_ℓ E_μ[N_a(t_ℓ)] / log t_ℓ > x² / kl(μ_a, μ⋆)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* `φ : ℝ → ℝ`, whose values below `2` are not used (`t_ℓ ≥ 2` for `ℓ ≥ 1`); `hφ1`, `hφ` and `hφb`
  are its three properties. The paper's exponent `α` is `p`.
* The bound on the counts is the hypothesis `hN`, for every vector of means `m ∈ J^α`. -/
theorem Incognita.Statements.P015.incompatible {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (hφ1 : ∀ t, 2 ≤ t → 1 ≤ φ t)
    (hφ : ∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hN : ∀ m : α → ℝ, (∀ c, m c ∈ Set.Icc j₀ j₁) → ∀ [IsMarkovKernel (meanBandit ρ m)],
      ∀ c, m c < ⨆ b, m b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ m))) ≤
            φ (g.t ℓ) * ((⨆ b, m b) - m c) ^ (-2 * q))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) :
    ∃ c > x ^ 2 / ρ.expFamilyDiv id (μ a) (⨆ c, μ c), ∃ᶠ ℓ in atTop,
      c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t ℓ) := by
  sorry
