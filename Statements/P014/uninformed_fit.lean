/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `lem:thinned`: the uninformed learners

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:thinned`] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, and let the factors
`y_k` of Definition `def:thinned` satisfy `y_k ≤ ȳ` for every `k`, for some `ȳ < ∞`; `(s_k)` is the
thinned grid. (i) `limsup_k log s_{k+1} / log s_k ≤ limsup_ℓ x_ℓ`; if `x_ℓ → x`, then
`log s_{k+1} / log s_k → x`. (ii) If `liminf_k y_{k-1}² log s_k / log s_{k+2} ≥ 1`, then for every
`ν ∈ 𝒫` with a sub-optimal arm the learner satisfies Assumption `ass:level` on the grid `(s_k)`, for
some `X` and some `i₀`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* A factor `y_k` is a function of `s_1, …, s_k`, given as `y k : (Fin k → ℕ) → ℝ`, whose argument
  `i` is `s_{i+1}`. The conditions `1 ≤ y_k` of the definition and `y_k ≤ ȳ` are about the number
  `y_k`, its value at the ends `s_1, …, s_k` of the thinned grid `s_k = g.factorSeq y k`.
* The learner (`taThinned`) runs `TwoAhead` on `g.factorThin y _`, the grid of the ends `s_k`, with
  the levels `g.factorLevel y _` and the nets `g.factorNet y _`; the omitted argument is a proof of
  `0 < K`. The conditions of Definition `def:algo` on them, which are not in Assumption `ass:level`,
  hold (`Incognita.P014.isInput_factorLevel`).
* The two `limsup` of (i) are taken in `EReal`, where they have no junk value. -/
theorem Incognita.Statements.P014.uninformed_fit {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (y : (k : ℕ) → (Fin k → ℕ) → ℝ)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∃ yb : ℝ, ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ yb) :
    (limsup (fun k ↦ ((Real.log (g.factorSeq y (k + 1)) / Real.log (g.factorSeq y k) : ℝ) : EReal))
        atTop ≤ limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ∧
      ∀ x : ℝ, Tendsto g.ratio atTop (nhds x) →
        Tendsto (fun k ↦ Real.log (g.factorSeq y (k + 1)) / Real.log (g.factorSeq y k)) atTop
          (nhds x)) ∧
    ((∀ c < (1 : ℝ), ∀ᶠ k in atTop,
        c < y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) /
          Real.log (g.factorSeq y (k + 2))) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
          TwoAhead.LevelFits (g.factorThin y (two_pos.trans_le hK))
            (g.factorLevel y (two_pos.trans_le hK)) (g.factorNet y (two_pos.trans_le hK))
            (minGap ν) X i₀) := by
  sorry
