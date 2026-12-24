/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, lem:reduction: the rounded learner is the finite-support learner

[INC-P013, Lemma (lem:reduction)]. Fix `M ≥ 1` and an instance `(ν, ν')`. (a) The rounded source
values `R'_{k,i}`, the rounded rewards `R_{k,s}` and the variables `V_t` of the ties are independent
families, independent of `U'`, with `R'_{k,i}` i.i.d. `ν'_k ρ_M`, `R_{k,s}` i.i.d. `ν_k ρ_M` and
`V_t` i.i.d. uniform. (b) For each of the four distances and all laws `q, q'` on `S_M`,
`d(q, q') = d_𝒢(q, q')`, `𝒢 = {f|_{S_M} : f ∈ 𝓕}`. (c) For deterministic sizes, the sequence of the
arms of `Rounded-Transfer_M` on `(ν, ν')` has the law of that of KL-UCB-`d`-Transfer on `S_M` with
`𝒢`, in the transfer bandit with laws `(ν_k ρ_M, ν'_k ρ_M)_k` and the same sizes.

Form. `νr`, `νr'` are the instances with laws `ν_k ρ_M`, `ν'_k ρ_M`. (a) is the equality of a law
and a product law: under the product of the laws of the seed `(W', W)`, of the source space
`(U', X')` and of the target stacks `X`, the variable `((U', R'), R)` has the law of a source space
of `νr'` times that of the target stacks of `νr`. The ties are drawn by the kernels of the learner,
so the `V_t`, independent of all the rest and uniform, are part of the model and not of the
statement. (b) reads a law carried by `S_M` as its vector `lawVec`. (c) is the equality of the laws
of the first `T` arms, for every `T`, which determine the law of the sequence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:reduction`(a), (b), (c)] The rounded data are independent with the rounded
laws, `d` is `d_𝒢` on `S_M`, and `Rounded-Transfer_M` pulls the arms with the law of
KL-UCB-`d`-Transfer on the rounded instance. -/
theorem reduction {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {M : ℕ} (hM : 1 ≤ M)
    {νr νr' : Kernel α ℝ} (hνr : ∀ k, νr k = roundLaw M (ν k))
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k)) :
    ((seedMeasure α).prod ((sourceMeasure ν').prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))).map
      (fun p ↦ ((p.2.1.1, fun k i ↦ roundPoint M (p.2.1.2 k i) (p.1.1 k i)),
        fun k s ↦ roundPoint M (p.2.2 k s) (p.1.2 k s))) =
      (sourceMeasure νr').prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ νr k) ∧
    (∀ Q Q' : ProbabilityMeasure ℝ, (Q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 →
      (Q' : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 →
      unitIpm 𝓕 Q Q' = ipm ((fun f (y : unitGrid M) ↦ f y) '' 𝓕)
        (lawVec (unitGrid M) Q) (lawVec (unitGrid M) Q')) ∧
    ∀ (n : α → ℕ) (T : ℕ),
      (gameMeasure ν' (constSize n) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T).map
        (fun x t ↦ (x.2 t).1) =
      (gameMeasure νr' (constSize n) νr
        (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) T).map
        (fun x t ↦ (x.2 t).1) := by
  sorry

end Incognita.Statements.P013
