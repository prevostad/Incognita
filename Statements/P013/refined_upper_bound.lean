/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, thm:refined and thm:fast: one learner for every instance and random source sizes

[INC-P013, Theorems (thm:refined) and (thm:fast), items (i) and (ii)]. Let `d` be one of the four
distances, `K ≥ 2`, `L_k > 0`, and `(ν, ν')` a pair of instances with laws on `[0, 1]` such that
some arm `i⋆` with `μ_{i⋆} = μ⋆` has `d(ν_{i⋆}, ν'_{i⋆}) < L_{i⋆}`. The learner is
`Rounded-Transfer` with a grid schedule (thm:refined), or `Rounded-Transfer⁺` with `ψ` and a fast
grid schedule (thm:fast). For every sequence of source sizes, possibly random, and every arm `a`
with `μ_a < μ⋆`: (i) `limsup_T E[N_a(T)] / log T ≤ 1 / 𝒦_inf(ν_a, μ⋆)` (`0` if `𝒦_inf = ∞`); (ii)
`limsup_T (E[N_a(T)] / log T - E[D_a(N'_a(T) / log T)]) ≤ 0`; in particular, if
`N'_a(T) / log T → c_a ∈ [0, ∞)` in probability, `limsup_T E[N_a(T)] / log T ≤ D_a(c_a)`.

Form. The two theorems have the same conclusions (i) and (ii), and are one statement on the two
cases of `IsRoundedSchedule M δ`; the last claim of thm:fast is `fast_optimal_arm`. The learner is
`roundedTransfer 𝓕 L M δ`, the transfer learner with the law of the game of the rounded learner
(blueprint, decision 8). The sizes `N'(T)` are measurable functions of the source stacks and of the
randomisation `U'` of the source phase (decision 6); they do not read the rounding variables.
`P = ν_a` as a `ProbabilityMeasure`. Expectations of counts and of `D_a ≥ 0` are lower integrals,
and the ratios are in `ℝ≥0∞`, where `1/∞ = 0`. The `limsup` of the difference in (ii) is written:
for every `ε > 0`, eventually `E[N_a(T)] / log T ≤ E[D_a(N'_a(T) / log T)] + ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:refined`(i), (ii); Theorem `thm:fast`(i), (ii)] On every instance and
for all random source sizes, the refined learners pull a suboptimal arm at most
`log T / 𝒦_inf(ν_a, μ⋆)` and at most `E[D_a(N'_a(T) / log T)] log T` times, to first order. -/
theorem refined_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ)
    {N' : ℕ → SourceSpace α → α → ℕ} (hN' : ∀ T, Measurable (N' T))
    {a : α} (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) :
    let E : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T)
    limsup E atTop ≤ (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, E T ≤
      ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
        ∂(sourceMeasure ν') + ENNReal.ofReal ε) ∧
    ∀ c : ℝ, 0 ≤ c → TendstoInMeasure (sourceMeasure ν')
      (fun (T : ℕ) ω ↦ (N' T ω a : ℝ) / Real.log T) atTop (fun _ ↦ c) →
      limsup E atTop ≤ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) := by
  sorry

end Incognita.Statements.P013
