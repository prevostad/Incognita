/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SourceStrategy

/-! # P016, cor:same-laws: offline data from the target laws

[INC-P016, Corollary (cor:same-laws)]. Let `𝒬 ⊂ 𝒫` and `I = {(ν, ν) : ν ∈ 𝒬^K}`. Let `(ν, ν) ∈ I`,
let a source strategy and a learner satisfy Assumption ass:pair, and let `a` be a suboptimal arm
with `κ_a = inf {KL(ν_a, Q) : Q ∈ 𝒬, m(Q) > μ⋆} < ∞`. Then `κ_a > 0`; for every `ε > 0`,
`ℙ(N_a(T) < (1/κ_a - N'_a(T)/log T - ε) log T) → 0`; and
`liminf_T (E[N_a(T)]/log T - E[(1/κ_a - N'_a(T)/log T)_+]) ≥ 0`.

Form: that of `Incognita.Statements.P016.exchange_rate_source`, with one source stack per arm. `𝒬`
is a set of probability measures on `[0, 1]`; the infimum `κ` is over the strict inequality, in
`[0, ∞]`, and its real value is used under `0 < κ < ∞`. The last claim is written "for every
`ε > 0`, for all large `T`, `E[(…)_+] ≤ E[N_a(T)]/log T + ε`", with lower integrals:
`ENNReal.ofReal` is the positive part, and both expectations are finite for `T ≥ 2`. The prior
randomisation `U'` is a sequence of uniform variables, without loss (blueprint, decision 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Corollary `cor:same-laws`] When the source laws are the target laws, each source
sample of a suboptimal arm saves one pull, on the sample path and inside the positive part. -/
theorem offline_same_laws {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓠 : Set (ProbabilityMeasure ℝ)} (h𝓠 : 𝓠 ⊆ unitIntervalLaws)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = {p | p.1 = p.2 ∧ ∀ k, ∃ Q ∈ 𝓠, (Q : Measure ℝ) = p.1 k}) {ν : Kernel α ℝ}
    (hν : (ν, ν) ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ} {π : ℕ → PriorDataAlgorithm (Source α) α}
    (hρπ : SourceAssumption I ν ρ π) {a : α} (ha : (ν a)[id] < bestMean ν) {κ : ℝ≥0∞}
    (hκdef : κ = ⨅ Q ∈ {Q ∈ 𝓠 | bestMean ν < (Q : Measure ℝ)[id]}, klDiv (ν a) Q)
    (hκ : κ < ∞) :
    0 < κ ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
          (1 / κ.toReal - sourceCount a x.1 / Real.log T - ε) * Real.log T}) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ∫⁻ x, ENNReal.ofReal (1 / κ.toReal - sourceCount a x.1 / Real.log T)
          ∂(sourceGame ν ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  sorry

end Incognita.Statements.P016
