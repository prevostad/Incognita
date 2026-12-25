/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PriorData
public import Incognita.TransferBandits.Consistency

/-! # P016, lem:change: change of measure with arbitrary prior data

[INC-P016, Lemma (lem:change)]. In the setting of prop:general (prior data `Z` of law `P` under `ℙ`
and `P̃` under `ℙ̃`; the same target laws except that of `a`; `κ = KL(ν_a, ν̃_a) ∈ (0, ∞)`), let
`S_s = ∑_{i ≤ s} log (dν_a/dν̃_a)(X_{a,i})` and `H = (Z, V, A_1, Y_1, …, A_T, Y_T)`. For every event
`E` determined by `H` and every real `v`, `ℙ(E ∩ {λ + S_{N_a(T)} ≤ v}) ≤ e^v ℙ̃(E)`.

Form: the stack model `priorStackMeasure P Q ν` on the triples `x = (Z, V, (X_{k,i}))`, with the
choice functions `f n` of the learner, measurable in `(Z, V, history)`, and the online history
`priorStackHist f T x`. `ν̃` is `νt`, `P̃` is `P'`. An event determined by `H` is the preimage of a
measurable set `E` of triples `(z, v, h)`. `λ` is `priorLogRatio P P'`, in `EReal`, `⊤` where `P` is
singular to `P'`; `λ + S` is a sum in `EReal` with a real second term, so it is never `⊤ + ⊥`.
`log (dν_a/dν̃_a)` is Mathlib's `llr`. The values of a stack are indexed from `0`. The condition
`T ≥ 2` of prop:general concerns its event `G_T(δ)` only; the lemma is stated for every `T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:change`] Change of measure that keeps the prior data:
`ℙ(E ∩ {λ + S_{N_a(T)} ≤ v}) ≤ e^v ℙ̃(E)` for every event `E` determined by the prior data, the
randomisation and the online history. -/
theorem change_of_measure {α 𝒵 𝒱 : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {P P' : Measure 𝒵} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Q : Measure 𝒱} [IsProbabilityMeasure Q] {ν νt : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞)
    {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) (T : ℕ)
    {E : Set (𝒵 × 𝒱 × (Fin T → α × ℝ))} (hE : MeasurableSet E) (v : ℝ) :
    priorStackMeasure P Q ν {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
        priorLogRatio P P' x.1 + ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤ (v : EReal)} ≤
      ENNReal.ofReal (Real.exp v) *
        priorStackMeasure P' Q νt {x | (x.1, x.2.1, priorStackHist f T x) ∈ E} := by
  sorry

end Incognita.Statements.P016
