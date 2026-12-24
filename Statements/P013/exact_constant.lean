/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, cor:exact: the refined learners attain the lower bound on every instance

[INC-P013, Corollary (cor:exact), consistency and counts]. Let `π₀` be `Rounded-Transfer` with a
grid schedule, or `Rounded-Transfer⁺` with `ψ` and a fast grid schedule. For every sequence `N'` of
deterministic sizes, `π₀ ∈ Cons(N')`. For every `(ν, ν') ∈ Θ` and every arm `a` with `μ_a < μ⋆` and
`N'_a(T) / log T → c_a ∈ [0, ∞)`, the learner `π₀` satisfies `E[N_a(T)] / log T → D_a(c_a)`, and
`D_a(c_a) ≤ liminf_T E_π[N_a(T)] / log T` for every `π ∈ Cons(N')`.

Form. The setting is that of def:class: `K ≥ 2` arms, one of the four distances, `L_k > 0`; the
conventions are those of `Incognita.Statements.P013.refined_upper_bound` and `lower_bound`. `π₀` is
`roundedTransfer 𝓕 L M δ` with `IsRoundedSchedule M δ`, the two cases of the corollary. `E π T` is
`E_π[N_a(T)] / log T`, in `ℝ≥0∞`; the real constant `D_a ≥ 0` is compared through `ENNReal.ofReal`.
The claims on the regret are `Incognita.Statements.P013.exact_regret`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Corollary `cor:exact`, consistency and counts] The refined learners belong to
`Cons(N')` for all deterministic sizes, and their pulls of a suboptimal arm are
`(D_a(c_a) + o(1)) log T`, the least possible in `Cons(N')`. -/
theorem exact_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hM : IsRoundedSchedule M δ) (N' : ℕ → α → ℕ) :
    IsConsistentOnSizes (unitDriftClass 𝓕 L) N' (roundedTransfer 𝓕 L M δ) ∧
    ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitDriftClass 𝓕 L → ∀ a, (ν a)[id] < bestMean ν →
      ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      let E : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
      Tendsto (E (roundedTransfer 𝓕 L M δ)) atTop
        (𝓝 (ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c))) ∧
      ∀ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤ liminf (E π) atTop := by
  sorry

end Incognita.Statements.P013
