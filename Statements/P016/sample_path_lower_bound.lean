/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, thm:main: the sample-path lower bound

[INC-P016, Theorem (thm:main)]. Let `d` be one of the four distances, `K ≥ 2`, `L ∈ (0, ∞)^K`, let
`I` be `Θ` or `Θ^<`, let `(ν, ν') ∈ I`, and let a source strategy and a learner satisfy Assumption
ass:pair. Let `a` be a suboptimal arm.
(i) For every `ε > 0` and `B > 0`,
`ℙ(N_a(T) < (D_a(N'_a(T)/log T) - ε) log T and N'_a(T) ≤ B log T) → 0`.
(ii) If `a` is not critical, then for every `ε > 0`,
`ℙ(N_a(T) < (D_a(N'_a(T)/log T) - ε) log T) → 0`.
(iii) If `a` is not critical, or if `(N'_a(T)/log T)_{T ≥ 2}` is tight, then
`liminf_T (E[N_a(T)]/log T - E[D_a(N'_a(T)/log T)]) ≥ 0`.

Form: that of `Incognita.Statements.P016.exchange_rate_source`, with one source stack per arm. `Θ`
is `unitClosedDriftClass 𝓕 L`, `Θ^<` is `unitDriftClass 𝓕 L`, `D_a` is `unitArmConstant 𝓕 L ν ν' a`
(a nonnegative real), "critical" is `IsCriticalArm` and "tight" is `HasTightRatio`. The claim (iii)
is written "for every `ε > 0`, for all large `T`, `E[D_a(…)] ≤ E[N_a(T)]/log T + ε`", with lower
integrals, both finite for `T ≥ 2`; `D_a ≥ 0`, so `ENNReal.ofReal` loses nothing. The prior
randomisation `U'` is a sequence of uniform variables, without loss (blueprint, decision 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Theorem `thm:main`(i); Theorem `thm:main`(ii); Theorem `thm:main`(iii)] A learner
pulls a suboptimal arm at least `(D_a(c) - o(1)) log T` times on the runs where the source delivered
`c log T` samples of it: (i) for bounded `c`; (ii) for every `c` if the arm is not critical; (iii)
in expectation, if the arm is not critical or the ratios are tight. -/
theorem sample_path_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
            (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T ∧
          (sourceCount a x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0)) ∧
    (¬ IsCriticalArm 𝓕 L ν ν' a → ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
          (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T})
        atTop (𝓝 0)) ∧
    (¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε) := by
  sorry

end Incognita.Statements.P016
