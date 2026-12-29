/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:change`: change of measure that keeps the prior data -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:change`] Let `θ ∈ Θ_1`, `ϑ ∈ Θ`, `T ≥ 1` and
`S_{k,s} = ∑_{i ≤ s} log (dν_{θ,k}/dν_{ϑ,k})(X_{k,i})`. For every event `E` determined by
`(Z_T, V_0, A_1, Y_1, …, A_T, Y_T)` and every real `z`,
`ℙ_θ(E ∩ {λ_T(ϑ) + ∑_k S_{k,N_k(T)} ≤ z}) ≤ e^z ℙ_ϑ(E)`.

Form: that of `Incognita.Statements.P016.change_of_measure`, where only one arm changes its law. The
probability space is that of the triples `x = (Z_T, V_0, (X_{k,i}))`, with `Z_T` of law `P ϑ` under
`ϑ` and `V_0` of law `Q`; the learner is given by its choice functions `f n`, and the online history
is `priorStackHist f T x`. An event determined by the data is the preimage of a measurable set `E`.
`λ_T(ϑ)` is `priorLogRatio (P θ) (P ϑ)`, in `EReal`, `⊤` on the singular part; the sum in `EReal`
has a real second term. The logarithm of the density is Mathlib's `llr`; the density is positive
almost surely under `θ`. The horizon is fixed. Stacks and rounds are indexed from `0`. -/
theorem change_of_measure {𝒵 𝒱 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) (ϑ : Θ) {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    {Q : Measure 𝒱} [IsProbabilityMeasure Q] {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) {T : ℕ} (hT : 1 ≤ T) {E : Set (𝒵 × 𝒱 × (Fin T → α × ℝ))}
    (hE : MeasurableSet E) (z : ℝ) :
    priorStackMeasure (P θ) Q (M.target θ) {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
        priorLogRatio (P θ) (P ϑ) x.1 +
          ((∑ k, ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
            llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) : ℝ) : EReal) ≤ (z : EReal)} ≤
      ENNReal.ofReal (Real.exp z) *
        priorStackMeasure (P ϑ) Q (M.target ϑ) {x | (x.1, x.2.1, priorStackHist f T x) ∈ E} := by
  sorry

end Incognita.Statements.P018
