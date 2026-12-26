/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SeveralSources
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, thm:several: the lower bound for a mean drift and several sources

[INC-P016, Theorem (thm:several)]. Let `K ≥ 2`, `m ≥ 1`, `L^{(i)}_k > 0`, let `I` be one of the four
classes of def:drift, `(ν, ν') ∈ I`, and let a source strategy and a learner satisfy Assumption
ass:pair. Let `a` be a suboptimal arm, `𝒦_a = 𝒦_inf(ν_a, μ⋆)` and
`𝒦^{(i)}_a = 𝒦_inf(ν^{(i)}_a, μ⋆ - L^{(i)}_a)`. Assume that `(N'_{(a,i)}(T)/log T)_{T ≥ 2}` is tight
for each `i` with `m(ν^{(i)}_a) = μ⋆ - L^{(i)}_a`. Then, for every `ε > 0`,
`ℙ(N_a(T) < (log T - ∑_i 𝒦^{(i)}_a N'_{(a,i)}(T))_+ / 𝒦_a - ε log T) → 0`, and
`liminf_T (E[N_a(T)]/log T - (1/𝒦_a) E[(1 - ∑_i 𝒦^{(i)}_a N'_{(a,i)}(T)/log T)_+]) ≥ 0`.

Form: that of `Incognita.Statements.P016.exchange_rate_source`, with the source stacks indexed by
`α × Fin m`. `𝒦_inf` is LMLExplore's `kInfUpper` over the laws on `[0, 1]`, in `ℝ≥0∞`, with
`P = ν_a` and `P' i = ν^{(i)}_a` as `ProbabilityMeasure`. `1/𝒦_a` is the inverse in `ℝ≥0∞`, so it is
`0` when `𝒦_a = ∞` (that is, when `μ⋆ = 1`), as in the paper; `𝒦_a > 0` since `a` is suboptimal, so
its real value is not a junk value. The `𝒦^{(i)}_a` are finite, since their levels are below `1`
([INC-P008, Lemma C.4]), and enter through `toReal`. The second claim is written "for every `ε > 0`,
for all large `T`, `(1/𝒦_a) E[(…)_+] ≤ E[N_a(T)]/log T + ε`", with lower integrals, finite for
`T ≥ 2`; `ENNReal.ofReal` is the positive part. The prior randomisation `U'` is a sequence of
uniform variables, without loss (blueprint, decision 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Theorem `thm:several`] With `m` sources and a mean drift, a learner pulls a
suboptimal arm at least `(log T - ∑_i 𝒦^{(i)}_a N'_{(a,i)}(T))_+ / 𝒦_a - o(log T)` times, with
probability tending to one and in expectation, if the sizes of the sources at their boundary are
tight at the scale `log T`. -/
theorem several_sources_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    {L : α × Fin m → ℝ} (hL : ∀ j, 0 < L j) {I : Set (Kernel α ℝ × Kernel (α × Fin m) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin m) ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace (α × Fin m) → α × Fin m → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin m)) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a)
    {P' : Fin m → ProbabilityMeasure ℝ} (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i)) {κ : ℝ≥0∞}
    (hκ : κ = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν)) {κ' : Fin m → ℝ≥0∞}
    (hκ' : ∀ i, κ' i = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (P' i) (bestMean ν - L (a, i)))
    (htight : ∀ i, (ν' (a, i))[id] = bestMean ν - L (a, i) → HasTightRatio ν' ρ (a, i)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (onlineCount a x.2 : ℝ) <
        (κ⁻¹).toReal * max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 -
          ε * Real.log T}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      κ⁻¹ * ∫⁻ x, ENNReal.ofReal (1 - ∑ i, (κ' i).toReal * (sourceCount (a, i) x.1 / Real.log T))
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε) := by
  sorry

end Incognita.Statements.P016
