/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransferEvents
public import Incognita.TransferBandits.UnitStacks
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P016, lem:sub (a): the rounds where the index of the suboptimal arm is high

[INC-P016, Lemma (lem:sub), item (a)]. In the setting of thm:tight, for integers `s, M ≥ 1` let
`Φ^M_s` be the infimum of `s KL(ν̂^M_{a,s}, q) + N'_a(T) KL(ν̂'_a[M], q')` over the laws `q, q'` on
the grid of size `M` with `m(q) ≥ μ⋆ - σ_s` and `d(q, q') ≤ L_a + σ_s`, and
`Σ_T = ∑_{s=1}^T 𝟙(∃ M ≥ M_s, Φ^M_s ≤ δ⁺_T)`. Then
`∑_{t=K}^{T-1} 𝟙(A_{t+1} = a, U_a(t) ≥ μ⋆ - σ_t) ≤ Σ_T`.

Form. `Φ^M_s` is `enlargedPairCost` and `Σ_T` is `enlargedSubCount`, on the stack of `a` and its
rounding variables. The inequality is pathwise, stated as
`Incognita.Statements.P016.pull_consequences` (lem:cap-opt): for every seed `w`, every point `ω'` of
the source space with stacks in `[0, 1]`, every measurable size map `N` (the paper's `N'(T)`) and
the section `alg` of the learner at the source data of `ω'`, almost surely in LML's array model. The
left-hand side is the number of the rounds `t` with `K ≤ t < T` that satisfy the two conditions, a
finite set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits.ArrayModel Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:sub`(a)] The rounds `K ≤ t < T` at which the suboptimal arm `a` is pulled
with an index at least `μ⋆ - σ_t` are at most `Σ_T`, the number of the `s ≤ T` for which some pair
of laws has a cost at most `δ⁺_T`. -/
theorem high_index_count {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) (T : ℕ) {N : SourceSpace α → α → ℕ} (hN : Measurable N)
    {ω' : SourceSpace α} (hω' : ω' ∈ unitSourceSpace α) (w : RoundingSeed α)
    {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
      (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) :
    ∀ᵐ ω ∂(arrayMeasure ν),
      {t : ℕ | Fintype.card α ≤ t ∧ t < T ∧ action alg t ω = a ∧
        ((bestMean ν - S.width t : ℝ) : EReal) ≤
          cappedIndex 𝓕 L S w t (sourceData N ω', histPairs (hist alg ω t)) a}.ncard ≤
      enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ ω.2 j a) (N ω' a) (w.1 a)
        (ω'.2 a) := by
  sorry

end Incognita.Statements.P016
