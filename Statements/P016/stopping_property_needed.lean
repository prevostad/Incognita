/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.SourceStrategy
public import Incognita.TransferBandits.UnitStacks

/-! # P016, prop:peek: the stopping property is needed

[INC-P016, Proposition (prop:peek)]. Let `d`, `K`, `L` be as in thm:main. There are a source
strategy `N'`, not made of size rules, and a learner in `𝒞(Θ, N')` such that `N'_k(T)/log T → 0`
uniformly and, for every `(ν, ν') ∈ Θ` and every suboptimal arm `a` with `m(ν'_a) + L_a < μ⋆`,
`sup_{T ≥ 1} E[N_a(T)] < ∞` while `D_a(N'_a(T)/log T) → D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`.

Form: the conventions are those of `Incognita.Statements.P016.sample_path_lower_bound`. The stacks
of the paper have values in `[0, 1]`: the claims on the sizes themselves are on `unitSourceSpace α`,
the points of the source space with such stacks. "Not made of size rules" is the negation of
"`N'(T)` is a size rule for every `T ≥ 1`" (ass:pair (A)) for the maps restricted to these points
(`IsUnitSizeRule`); it implies `¬ IsSourceStrategy ρ` (`IsSizeRule.isUnitSizeRule`). The horizons of
the paper are `T ≥ 1` (def:model), so `T = 0` is excluded: this claim is not a limit, and a strategy
that breaks the stopping property only at `T = 0` must not satisfy it. The uniform convergence is in
the point of the source space; the arms are finitely many, so it is also uniform in `k`. The
convergence of `D_a(N'_a(T)/log T)` is at every such point. `sup_{T ≥ 1}` is in `ℝ≥0∞`
and includes `T = 0`, where the number of pulls is `0`. `𝒦_inf` is LMLExplore's `kInfUpper` over the
laws on `[0, 1]`, for `P = ν_a` as a `ProbabilityMeasure`, and `1/∞ = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:peek`] For sizes `o(log T)` that depend on source values the
learner does not see, a learner consistent on `Θ` under this strategy pulls every suboptimal arm
with `m(ν'_a) + L_a < μ⋆` a bounded number of times, although `D_a(N'_a(T)/log T)` tends to
`D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`. -/
theorem stopping_property_needed {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) :
    ∃ (ρ : ℕ → SourceSpace α → α → ℕ) (π : ℕ → PriorDataAlgorithm (Source α) α),
      (∀ T, Measurable (ρ T)) ∧
      (¬ ∀ T, 1 ≤ T → IsUnitSizeRule fun ω : unitSourceSpace α ↦ ρ T ω) ∧
      IsConsistentUnder (unitClosedDriftClass 𝓕 L) ρ π ∧
      (∀ k, TendstoUniformlyOn (fun (T : ℕ) ω ↦ (ρ T ω k : ℝ) / Real.log T) (fun _ ↦ 0) atTop
        (unitSourceSpace α)) ∧
      ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitClosedDriftClass 𝓕 L →
        ∀ a, (ν a)[id] < bestMean ν → (ν' a)[id] + L a < bestMean ν →
          (⨆ T : ℕ, ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) < ∞ ∧
          (∀ ω ∈ unitSourceSpace α, Tendsto (fun T : ℕ ↦
            unitArmConstant 𝓕 L ν ν' a (ρ T ω a / Real.log T)) atTop
              (𝓝 (unitArmConstant 𝓕 L ν ν' a 0))) ∧
          ∀ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a →
            ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a 0) =
              (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
                (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ := by
  sorry

end Incognita.Statements.P016
