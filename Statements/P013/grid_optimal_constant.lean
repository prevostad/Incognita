/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer
public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, cor:optimal: the constants of the fixed grids tend to the lower bound

[INC-P013, Corollary (cor:optimal), consistency and counts]. Let `(ν, ν') ∈ Θ`, and assume that
`N'_k(T) / log T → c_k ∈ [0, ∞)` for every arm `k` with `μ_k < μ⋆`. Then, for every `M ≥ 1`,
`Rounded-Transfer_M` belongs to `Cons(N'')` for every sequence `N''` of sizes, and, for every arm
`a` with `μ_a < μ⋆`,
`D_a(c_a) ≤ liminf_T E[N_a(T)] / log T ≤ limsup_T E[N_a(T)] / log T ≤ D^(M)_a(c_a)`,
and `D^(M)_a(c_a) → D_a(c_a)` as `M → ∞`.

Form. The setting and the conventions are those of `Incognita.Statements.P013.grid_upper_bound` and
`lower_bound`. `E M T` is `E[N_a(T)] / log T` for `Rounded-Transfer_M`, in `ℝ≥0∞`. The first claim
does not involve the instance nor the rates, which are kept as in the paper. `c_k ≥ 0` follows from
the limit. The claims on the regret are `Incognita.Statements.P013.grid_optimal_regret`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Corollary `cor:optimal`, consistency and counts] The learner on a fixed grid is
consistent, and its number of pulls of a suboptimal arm is asymptotically between `D_a(c_a) log T`
and `D^(M)_a(c_a) log T`, whose constant tends to `D_a(c_a)` as `M → ∞`. -/
theorem grid_optimal_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    (∀ M : ℕ, 1 ≤ M → ∀ N'' : ℕ → α → ℕ, IsConsistentOnSizes (unitDriftClass 𝓕 L) N''
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate)) ∧
    ∀ a, (ν a)[id] < bestMean ν →
      let E : ℕ → ℕ → ℝ≥0∞ := fun M T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν'
        (constSize (N' T)) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) /
          ENNReal.ofReal (Real.log T)
      (∀ M : ℕ, 1 ≤ M →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a)) ≤ liminf (E M) atTop ∧
        liminf (E M) atTop ≤ limsup (E M) atTop ∧
        limsup (E M) atTop ≤ ENNReal.ofReal
          (unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) (c a))) ∧
      Tendsto (fun M : ℕ ↦ unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) (c a)) atTop
        (𝓝 (unitArmConstant 𝓕 L ν ν' a (c a))) := by
  sorry

end Incognita.Statements.P013
