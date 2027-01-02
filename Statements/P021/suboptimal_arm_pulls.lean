/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustConstant
public import Incognita.TransferBandits.RobustRuns
public import Incognita.TransferBandits.UnitStacks

/-! # P021, lem:sub: what a pull of a suboptimal arm costs

[INC-P021, Lemma (lem:sub)]. Let `(ν, ν') ∈ Θ`, let `j` be a best arm and `a` a suboptimal arm. Let
`ε > 0` with `μ_a < μ⋆ - 2ε`, and `0 < η < 𝒦_inf(ν_a, μ⋆ - 2ε)`. Let `τ` be the variable of
lem:typical for the target stack of `a`, with `x = μ⋆ - 2ε` and `η`, and `τ'_i` that for its `i`-th
source stack. Then, for every `T > K`, Robust-Transfer satisfies
`N_a(T) ≤ (Φ_{ε,η}(N'_a(T)/log T) log T + log (1/(1-μ⋆)) ∑_i τ'_i) / (𝒦_inf(ν_a, μ⋆ - 2ε) - η)
  + τ + 2 + ∑_{t=K}^{T-1} 𝟙(U_j(t) < μ⋆ - ε)`.

Form: the run is that of `Incognita.Statements.P021.best_arm_index`, on the stack model. The
inequality holds on each run, so it is stated for every point `ω'` of the source space and all
target stacks `X` with values in `[0, 1]`, almost every one under the laws of the instance, and for
every value `v` of the randomisation. `N` is the map of the sizes `N'(T)`. The inequality is in
`ℝ≥0∞`, since `τ` and the `τ'_i` are in `ℕ∞`; every term is nonnegative, and the denominator is
positive. That `a` is suboptimal follows from `μ_a < μ⋆ - 2ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:sub`] **The suboptimal arm**: on each run, the number of pulls of a
suboptimal arm is at most what the source data leave of `log T`, divided by the divergence of the
arm, plus the sample sizes at which the empirical divergences are too small, plus the number of
rounds at which the best arm is underestimated. -/
theorem suboptimal_arm_pulls {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α}
    (hj : (ν j)[id] = bestMean ν) {a : α} {ε η : ℝ} (hε : 0 < ε)
    (ha : (ν a)[id] < bestMean ν - 2 * ε) (hη : 0 < η)
    (hηa : η < (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal) {𝒱 : Type*} [MeasurableSpace 𝒱]
    {f : (n : ℕ) → Source (α × Fin M) × 𝒱 × (Fin n → α × ℝ) → α} (hfm : ∀ n, Measurable (f n))
    (hf : IsRobustTransferRule β f) {N : SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hN : Measurable N) {ω' : SourceSpace (α × Fin M)} (hω' : ω' ∈ unitSourceSpace (α × Fin M))
    (v : 𝒱) {X : α → ℕ → ℝ} (hX : ∀ k l, X k l ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hT : Fintype.card α < T) :
    let H : (t : ℕ) → Fin t → α × ℝ := fun t ↦ priorStackHist f t (sourceData N ω', v, X)
    (onlineCount a (H T) : ℝ≥0∞) ≤
      (ENNReal.ofReal (perturbedRobustConstant β ν ν' a ε η (fun i ↦ N ω' (a, i) / Real.log T) *
          Real.log T) +
        ENNReal.ofReal (Real.log (1 / (1 - bestMean ν))) *
          ∑ i, (lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω'.2 (a, i)) : ℝ≥0∞)) /
        ENNReal.ofReal ((dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η) +
      lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (X a) + 2 +
      ((Finset.Ico (Fintype.card α) T).filter fun t ↦
        robustIndex β t (sourceData N ω', H t) j < bestMean ν - ε).card := by
  sorry

end Incognita.Statements.P021
