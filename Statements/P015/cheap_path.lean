/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `prop:key`: a cheap path creates a bad instance

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Proposition `prop:key`] Under Assumption `ass:key`, let `p, η ∈ (0, 1)`. There is
`ℓ₀` such that, for every `ε ∈ (0, 1)` and every `ℓ ≥ ℓ₀` with
`P_μ(V_ℓ ≤ (1 - ε) log t_{ℓ+3}) ≥ p`, there is `σ ∈ (0, 1)` with `μ⋆ - σ ∈ J`, `μ⋆ + σ ∈ J` and
`max(E_{μ^{(μ⋆ - σ)}}[N_a(t_{ℓ+3})], ∑_{c ≠ a} E_{μ^{(μ⋆ + σ)}}[N_c(t_{ℓ+3})]) ≥
σ^{-2β} t_{ℓ+3}^{ε - η}`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* Assumption `ass:key` is written as in `Incognita.Statements.P015.middle_batch`.
* As `σ` is in the conclusion, so is the fact that the kernels of the two instances are Markov. -/
theorem Incognita.Statements.P015.cheap_path {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {β : ℝ} (hβ : 0 < β)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c))
    {p η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1) :
    ∃ ℓ₀ : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ℓ, ℓ₀ ≤ ℓ →
      p ≤ (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real
        {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3))} →
      ∃ σ ∈ Set.Ioo (0 : ℝ) 1, (⨆ c, μ c) - σ ∈ Set.Icc j₀ j₁ ∧ (⨆ c, μ c) + σ ∈ Set.Icc j₀ j₁ ∧
        ∃ (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))
          (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))),
          σ ^ (-2 * β) * (g.t (ℓ + 3) : ℝ) ^ (ε - η) ≤
            max (∫ ω, (pullCount IT.action a (g.t (ℓ + 3)) ω : ℝ) ∂(trajMeasure alg
                (Environment.bandit (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))))
              (∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t (ℓ + 3)) ω : ℝ)
                ∂(trajMeasure alg (Environment.bandit
                  (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))))) := by
  sorry
