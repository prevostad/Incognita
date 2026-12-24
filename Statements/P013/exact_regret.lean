/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, cor:exact: the refined learners have the least regret

[INC-P013, Corollary (cor:exact), regret]. Let `π₀` be one of the two learners of the corollary,
`N'` a sequence of deterministic sizes and `(ν, ν') ∈ Θ`. If `N'_k(T) / log T → c_k ∈ [0, ∞)` for
every arm `k` with `μ_k < μ⋆`, the regret of `π₀` satisfies
`R_T / log T → 𝓡 = ∑_{k : μ_k < μ⋆} (μ⋆ - μ_k) D_k(c_k)`, which is the least value of
`liminf_T R_T / log T` over `Cons(N')`.

Form. The setting is that of `Incognita.Statements.P013.exact_constant`. As in
`Incognita.Statements.P002.optimal_tendsto_regret`, the regret `R_T = ∑_k (μ⋆ - μ_k) E[N_k(T)]` and
`𝓡` are sums in `ℝ≥0∞`, and the gap `μ⋆ - μ_k` is LML's `Bandits.gap ν k`. `R π T` is the regret of
`π` divided by `log T`. "Least value" is `IsLeast`: `𝓡` is the value of some learner of `Cons(N')`
and a lower bound of these values. `c_k ≥ 0` follows from the limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Corollary `cor:exact`, regret] The regret of the refined learners is
`(𝓡 + o(1)) log T`, and `𝓡` is the least `liminf_T R_T / log T` over `Cons(N')`. -/
theorem exact_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hM : IsRoundedSchedule M δ) (N' : ℕ → α → ℕ) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    let R : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦
      (∑ k, ENNReal.ofReal (Bandits.gap ν k) * ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
    let Rstar : ℝ≥0∞ := ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν k) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k (c k))
    Tendsto (R (roundedTransfer 𝓕 L M δ)) atTop (𝓝 Rstar) ∧
    IsLeast {r | ∃ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π ∧ r = liminf (R π) atTop}
      Rstar := by
  sorry

end Incognita.Statements.P013
