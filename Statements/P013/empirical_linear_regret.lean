/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EmpiricalTransfer
public import Incognita.TransferBandits.Examples

/-! # P013, prop:naive: linear regret of the empirical index

[INC-P013, Proposition (prop:naive)]. Let `d = TV`, `K = 2`, `L₁ = L₂ = L ∈ (0, 1)`, and let
`ν₁, ν₂` be laws on `[0, 1]` without atoms, with `μ₂ < μ₁`, and `ν'_k = ν_k`. Let the source sizes
satisfy `N'_k(T) ≥ 2 δ_T / (1 - L)`, `k = 1, 2`. Then the instance is in `Θ`, and
`Empirical-Transfer` satisfies, for every `T ≥ 3`, `E[N₂(T)] ≥ T/2 - 4 δ_T / (1 - L) - 2`. In
particular it is not in `Cons(N')` for `N'_k(T) = ⌈2 δ_T / (1 - L)⌉`, a sequence with
`N'_k(T) / log T → 2 / (1 - L)`.

Form. The arms are the two elements `i` (the paper's arm `1`) and `a` (arm `2`) of a type of
cardinality `2`, `l` is `L`, and `ν' = ν`. The source sizes of def:model may be random and the
proposition does not restrict them: the bound is stated, at each horizon `T`, for every measurable
size map `N` that satisfies the condition almost surely (deterministic sizes are the constant maps).
The expectation is a lower integral, compared with `ENNReal.ofReal` of the bound, which is `0` when
the bound is negative. The learner is `empiricalTransfer`, whose first argument is the fact that the
total variation is one of the four distances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:naive`] With the total variation and laws without atoms, the
learner with the empirical index pulls the worse of two arms at least `T/2 - O(log T)` times in
expectation; it is not consistent. -/
theorem empirical_linear_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hatom : ∀ k x, ν k {x} = 0) (hμ : (ν a)[id] < (ν i)[id]) :
    (ν, ν) ∈ unitDriftClass unitTvClass (fun _ : α ↦ l) ∧
    (∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      (∀ᵐ ω ∂(sourceMeasure ν), ∀ k, 2 * explorationRate T / (1 - l) ≤ N ω k) →
      ENNReal.ofReal ((T : ℝ) / 2 - 4 * explorationRate T / (1 - l) - 2) ≤
        ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν N ν
          (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ ↦ l) T)) ∧
    ∀ N' : ℕ → α → ℕ, (∀ T k, N' T k = ⌈2 * explorationRate T / (1 - l)⌉₊) →
      (∀ k, Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (2 / (1 - l)))) ∧
      ¬ IsConsistentOnSizes (unitDriftClass unitTvClass (fun _ : α ↦ l)) N'
        (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ ↦ l) := by
  sorry

end Incognita.Statements.P013
