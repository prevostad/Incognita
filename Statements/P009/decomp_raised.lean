/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:decomp-raised`: the decomposition for the raised level

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:decomp-raised`] Let `ϑ ∈ (0, 1]`, `κ ∈ ℝ`, `ℓ_min > 0` with
`ℓ_min ≥ ϑ`, and let `UCB-R` (`β = 1/2`) have the boundary `G(t, n) = B(ℓ(t), n) = √(2 λ(t, n))`,
`λ(t, n) = ℓ(t) + ϑ log₊(ℓ(t) / n)` (`eq:raise`). Then `UCB-R` satisfies (`eq:3-D`) and
`G(s, s) ≤ G(T, s)`; on `{Z < c_s}`, `g_s ≥ g'_s > 0`; hence the bound of `lem:decomposition`
holds with `c_s = √s Δ - B(ℓ(T), s)`, `g_s = Δ - (Z + B(ℓ(s), s)) / √s`,
`g'_s = Δ - (Z + B(ℓ(T), s)) / √s`, the boundaries `B(ℓ(s), n)` in `q_s` and `B(ℓ(T), n)` in
`r_T`.

Differences of form with the paper (those of `Incognita.Statements.P009.decomposition`):
* `λ(t, n)` is `raisedLevel (1/2) κ ℓ_min ϑ t n`, so that `G(t, n) = √(2 λ(t, n))` is the paper's
  `B(ℓ(t), n)`; `UCB-R` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex (raisedLevel (1/2) κ ℓ_min ϑ))`. The ranges `ϑ ∈ (0, 1]`,
  `κ ∈ ℝ`, `ℓ_min > 0` are those of Algorithm `alg:ucbr`.
* The statement is at a horizon `T ≥ 2`, for a Gaussian instance `θ`, a sub-optimal arm `a` and a
  walk `ξ` as in `decomposition`. Its conclusion has three conjuncts: (`eq:3-D`) written out (for
  `n, s, t ≥ 1`) with `G(s, s) ≤ G(T, s)` for `1 ≤ s ≤ T - 1`; the margins `g'_s(z) > 0` and
  `g_s(z) ≥ g'_s(z)` for every value `z < c_s` of `Z`; and the bound of `decomposition`, in
  `ℝ≥0∞`, with these boundaries. -/
theorem Incognita.Statements.P009.decomp_raised {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) {κ ℓmin : ℝ}
    (hℓmin : 0 < ℓmin) (hϑℓ : ϑ ≤ ℓmin) {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {T : ℕ} (hT : 2 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let G : ℕ → ℕ → ℝ := fun t n ↦
      √(2 * Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ t n)
    let Δ := (⨆ k, θ k) - θ a
    let c : ℕ → ℝ := fun s ↦ √(s : ℝ) * Δ - G T s
    let g : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G s s) / √(s : ℝ)
    let g' : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G T s) / √(s : ℝ)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let q : ℕ → ℝ → ℝ≥0∞ := fun s γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ S n ω ≤ -γ * n - G s n * √(n : ℝ)}
    let r : ℝ → ℝ≥0∞ := fun γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ S n ω ≤ -γ * n - G T n * √(n : ℝ)}
    ((∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
        G t s * √((n : ℝ) / s) - G t n ≤ G s s * √((n : ℝ) / s) - G s n) ∧
      (∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
        G t s * √((n : ℝ) / s) - G t n ≤ G T s * √((n : ℝ) / s) - G T n) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → G s s ≤ G T s) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → ∀ z : ℝ, z < c s → 0 < g' s z ∧ g' s z ≤ g s z) ∧
    ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) -
        1) ≤
      ∑ s ∈ Finset.Ico 1 T,
        (ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c s)) +
          ∫⁻ z, (Set.Iio (c s)).indicator (fun z ↦ q s (g s z) + r (g' s z)) z
            ∂ProbabilityTheory.gaussianReal 0 1) := by
  sorry
