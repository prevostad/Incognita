/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, cor:budget: deterministic sizes are best

[INC-P016, Corollary (cor:budget)]. Let `d`, `K`, `L` and `I` be as in thm:main, `(ν, ν') ∈ I`,
`C > 0`, and let `N'(T)` be size rules with `∑_k E[N'_k(T)] ≤ C log T` for every `T ≥ 2`. Then every
learner of `𝒞(I, N')` satisfies `liminf_T R_T/log T ≥ min {∑_{k : μ_k < μ⋆} (μ⋆ - μ_k) D_k(c_k) :
c ∈ [0, ∞)^K, ∑_k c_k ≤ C}`. If `c⋆` attains the minimum, the deterministic sizes `⌊c⋆_k log T⌋`
with Capped-Transfer attain this value as a limit.

Form: the conventions are those of `Incognita.Statements.P016.exact_asymptotics`. `B` is the set of
the budgets `c` and `V c` the sum. That the minimum exists, which the paper's "min" contains, is the
first claim; the two others are for every `c⋆ ∈ B` at which `V` is minimal, so `V c⋆` is the
minimum. As in `Incognita.Statements.P013.exact_regret`, the regret `R_T = ∑_k (μ⋆ - μ_k) E[N_k(T)]`
and `V` are sums in `ℝ≥0∞`, and `μ⋆ - μ_k` is LML's `Bandits.gap ν k`; the `liminf` is in `ℝ≥0∞`.
The expected sizes are lower integrals, so the budget condition says that they are finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Corollary `cor:budget`] Among all size rules of expected budget `C log T`, no
consistent learner has a regret below `(min_c V(c) - o(1)) log T`, where `c` ranges over the
deterministic budgets of total at most `C`; the sizes `⌊c⋆_k log T⌋` at a minimiser `c⋆`, with
Capped-Transfer, attain this value. -/
theorem deterministic_sizes_best {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {C : ℝ} (hC : 0 < C) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) (hbudget : ∀ T : ℕ, 2 ≤ T →
      ∑ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T)) :
    let R : (ℕ → SourceSpace α → α → ℕ) → (ℕ → PriorDataAlgorithm (Source α) α) → ℕ → ℝ≥0∞ :=
      fun ρ π T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) *
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) / ENNReal.ofReal (Real.log T)
    let V : (α → ℝ) → ℝ≥0∞ := fun c ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν k) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k (c k))
    let B : Set (α → ℝ) := {c | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ C}
    (∃ c ∈ B, IsMinOn V B c) ∧
    ∀ c ∈ B, IsMinOn V B c →
      (∀ π : ℕ → PriorDataAlgorithm (Source α) α, IsConsistentUnder I ρ π →
        V c ≤ liminf (R ρ π) atTop) ∧
      Tendsto (R (fun T ↦ constSize fun k ↦ ⌊c k * Real.log T⌋₊)
        fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) atTop (𝓝 (V c)) := by
  sorry

end Incognita.Statements.P016
