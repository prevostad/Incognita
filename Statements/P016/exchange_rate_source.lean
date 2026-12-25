/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SourceStrategy

/-! # P016, prop:exchange: the exchange rate for source samples

[INC-P016, Proposition (prop:exchange)]. Let `I ⊂ 𝒫^K × 𝒫^𝒥` be a class of instances, `(ν, ν') ∈ I`,
and let a source strategy and a learner satisfy Assumption ass:pair. Let `a` be a suboptimal arm and
`(ν̃, ν̃') ∈ I` with `ν̃_k = ν_k` for `k ≠ a` and `m(ν̃_a) > μ⋆`. Assume that `κ = KL(ν_a, ν̃_a)`
and `κ'_j = KL(ν'_j, ν̃'_j)`, `j ∈ 𝒥`, are finite. Then, for every `δ ∈ (0, 1)`,
`ℙ(κ N_a(T) + ∑_j κ'_j N'_j(T) ≤ (1 - δ) log T) → 0`.

Form: arms are a finite type `α` with at least two elements, source stacks a finite type `ι` (the
paper's `𝒥`); `(ν̃, ν̃')` is `(νt, νt')`. The assumption is `SourceAssumption I ν' ρ π`, for a
strategy `ρ` and a learner `π` that may depend on `T`; the probability is under the law
`sourceGame ν' ρ ν π T` of the pairs `x` (source data, online history), where `N'_j(T)` is
`sourceCount j x.1` and `N_a(T)` is `onlineCount a x.2`. `ENNReal.toReal` is exact on the finite
divergences. The prior randomisation `U'` is a sequence of independent uniform variables, in the
paper a variable in any measurable space: nothing is lost, since the sizes use `U'` only through
countably many events (blueprint, decision 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:exchange`] With probability tending to `1`, the pulls of `a` and
the source samples, weighted by their divergences to an alternative of the class where `a` is
optimal, add up to more than `(1 - δ) log T`. -/
theorem exchange_rate_source {α ι : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hK : 2 ≤ Fintype.card α) {I : Set (Kernel α ℝ × Kernel ι ℝ)}
    (hI : I ⊆ unitBandits α ×ˢ unitBandits ι) {ν : Kernel α ℝ} {ν' : Kernel ι ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) {νt : Kernel α ℝ} {νt' : Kernel ι ℝ} (hνt : (νt, νt') ∈ I)
    (hoff : ∀ k, k ≠ a → νt k = ν k) (hat : bestMean ν < (νt a)[id])
    (hκ : klDiv (ν a) (νt a) < ∞) (hκ' : ∀ j, klDiv (ν' j) (νt' j) < ∞) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
            ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T})
      atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P016
