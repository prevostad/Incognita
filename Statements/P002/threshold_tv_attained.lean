/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, prop:threshold (c): the reach of total variation is a maximum over the moved masses

[INC-P002, Proposition (prop:threshold), item (c)]. Let `L ∈ (0,∞)^K`, `(ν, ν') ∈ 𝒫_S^K × 𝒫_S^K`,
and let `a` be an arm with `μ_a < μ⋆ < x_max`. For total variation, `ω_TV(q') = max {∑_y α(y)(x_max
- y) : 0 ≤ α ≤ q', ∑_y α(y) ≤ L_a}`. `Incognita.Statements.P002.threshold_tv` states this identity
with a supremum over `α`; the claim stated here is the paper's, with a maximum: some `α` attains it
(entry SC1 of `statement-corrections.md`).

Differences of form with the paper: the conventions and the hypotheses are those of
`Incognita.Statements.P002.threshold_tv`: the support `S ⊆ [0,1]` with `2 ≤ S.card`,
`x_max = S.max' hSne`, the arms `α` with `2 ≤ Fintype.card α`, laws on `S` as kernels of
`supportBandits S α`, `μ⋆ = bestMean ν`; `ω_TV` is `reachGain (tvClass S) L_a`, and the identity is
for every `q' ∈ 𝒫_S`. The paper's weights `α` are the vectors `w : S → ℝ` (`α` is the type of the
arms). "`ω_TV(q')` is the maximum" is `IsGreatest` of the set of the sums `∑_y w(y)(x_max - y)`:
`ω_TV(q')` belongs to the set and bounds it above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Proposition `prop:threshold`(c)] For total variation and every `q' ∈ 𝒫_S`,
`ω_TV(q')` is the maximum (attained) of `∑_y w(y)(x_max - y)` over the weights `0 ≤ w ≤ q'` with
`∑_y w(y) ≤ L_a`. -/
theorem threshold_tv_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) :
    ∀ q' ∈ probVecs S,
      IsGreatest {m | ∃ w : S → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ q' y) ∧ ∑ y, w y ≤ L a ∧
          m = ∑ y, w y * (S.max' hSne - y)}
        (reachGain (tvClass S) (L a) q') := by
  sorry

end Incognita.Statements.P002
