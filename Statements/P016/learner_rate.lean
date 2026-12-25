/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, prop:scale: for each learner, a rate up to which the lower bound persists

[INC-P016, Proposition (prop:scale)]. Let `d`, `K`, `L` and `I` be as in thm:main, `(ν, ν') ∈ I`,
and `a` a suboptimal arm. For every learner in `𝒞_det(I)` there is a nondecreasing `g : ℕ → [1, ∞)`
with `g(T) → ∞`, depending on the learner, on `(ν, ν')` and on `a`, such that, for all deterministic
sizes with `N'_a(T) ≤ g(T) log T` for every `T ≥ 2`,
`liminf_T (E[N_a(T)]/log T - D_a(N'_a(T)/log T)) ≥ 0`, hence
`liminf_T E[N_a(T)]/log T ≥ 1/𝒦^∞_a`.

Form: the conventions are those of `Incognita.Statements.P016.sample_path_lower_bound`. The sizes
are `n T : α → ℕ`, with the constant strategy `constSize (n T)`. The first lower limit is written
"for every `ε > 0`, for all large `T`, `D_a(…) ≤ E[N_a(T)]/log T + ε`"; the second is a `liminf` in
`ℝ≥0∞`, where `1/𝒦^∞_a = 0` if `𝒦^∞_a = ∞`, as in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:scale`] For each learner consistent for all deterministic sizes
there is a rate `g(T) → ∞` such that the lower bound `D_a(N'_a(T)/log T) log T`, hence
`log T/𝒦^∞_a`, holds to first order for all deterministic sizes with `N'_a(T) ≤ g(T) log T`. -/
theorem learner_rate {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν)
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hπ : IsConsistentOnAllSizes I π) :
    ∃ g : ℕ → ℝ, Monotone g ∧ (∀ T, 1 ≤ g T) ∧ Tendsto g atTop atTop ∧
      ∀ n : ℕ → α → ℕ, (∀ T : ℕ, 2 ≤ T → (n T a : ℝ) ≤ g T * Real.log T) →
        let E : ℕ → ℝ≥0∞ := fun T ↦
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) /
            ENNReal.ofReal (Real.log T)
        (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
          ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n T a / Real.log T)) ≤
            E T + ENNReal.ofReal ε) ∧
        (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ≤ liminf E atTop := by
  sorry

end Incognita.Statements.P016
