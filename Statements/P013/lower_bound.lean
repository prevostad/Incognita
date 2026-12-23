/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:lower: the lower bound `D_a(c̄_a)` on `Cons(N')`

[INC-P013, Proposition (prop:lower)]. Let `N'` be a sequence of deterministic source sizes,
`π ∈ Cons(N')`, `(ν, ν') ∈ Θ`, and `a` an arm with `μ_a < μ⋆` and
`c̄_a = limsup_T N'_a(T) / log T < ∞`. Then `liminf_T E[N_a(T)] / log T ≥ D_a(c̄_a)`.

Form: the one of `Incognita.Statements.P002.lower_bound`, with laws on `[0, 1]`. Arms are a finite
type `α` with at least two elements; the bounds `L_k > 0` (def:model) and "`d` is one of the four
distances" (def:distances) are hypotheses. `Cons(N')` is
`IsConsistentOnSizes (unitDriftClass 𝓕 L) N'`. `E[N_a(T)]` is the lower integral of the pull count,
and the ratios, the `limsup` and the `liminf` are in `ℝ≥0∞`, without junk values (finitely many
horizons, those with `log T = 0` included, do not change them). `c̄_a` enters `D_a` through
`ENNReal.toReal`, exact since `c̄_a < ∞`; `D_a ≥ 0`, so `ENNReal.ofReal` loses nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:lower`] Every learner of `Cons(N')` pulls a suboptimal arm at least
`(D_a(c̄_a) - o(1)) log T` times in expectation. -/
theorem lower_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) (N' : ℕ → α → ℕ) {π : TransferAlgorithm α}
    (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcbar : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞) :
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  sorry

end Incognita.Statements.P013
