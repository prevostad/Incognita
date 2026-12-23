/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer
public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, thm:main (i)-(ii): the rounded learner on a fixed grid

[INC-P013, Theorem (thm:main), items (i) and (ii)]. In the setting of thm:refined, let `M ≥ 1` and
let `N'(T)` be deterministic source sizes. The learner `Rounded-Transfer_M` satisfies, for every arm
`a` with `μ_a < μ⋆`: (i) `limsup_T E[N_a(T)] / log T ≤ 1 / 𝒦^(M)_a` (`0` if `𝒦^(M)_a = ∞`), and
`𝒦^(M)_a > 0`; (ii) if `N'_a(T) / log T → c_a ∈ [0, ∞)`, then
`limsup_T E[N_a(T)] / log T ≤ D^(M)_a(c_a)`.

Form. The setting and the conventions are those of `Incognita.Statements.P013.refined_upper_bound`;
the learner is `roundedTransfer` for the constant sequence of grids `M` and the rate `δ_t`. Item
(iii) is `Incognita.Statements.P013.grid_constant_limit`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:main`(i), (ii)] On a fixed grid `S_M`, the rounded learner pulls a
suboptimal arm at most `log T / 𝒦^(M)_a` and at most `D^(M)_a(c_a) log T` times, to first order. -/
theorem grid_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ} (hM : 1 ≤ M) (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν) :
    let E : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν'
      (constSize (N' T)) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) /
        ENNReal.ofReal (Real.log T)
    (limsup E atTop ≤ (unitGridKs M (ν a) (bestMean ν))⁻¹ ∧
      0 < unitGridKs M (ν a) (bestMean ν)) ∧
    ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      limsup E atTop ≤
        ENNReal.ofReal (unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) c) := by
  sorry

end Incognita.Statements.P013
