/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm-order, the Abel identity

[INC-P002, Lemma (lem:ipm-order), first sentence]. Order `S = {y_1 < ⋯ < y_M}`. For every
`f : S → ℝ` and `q, q' ∈ 𝒫_S`,
`∑_y f(y)(q(y) - q'(y)) = ∑_{i=1}^{M-1} (f(y_i) - f(y_{i+1}))(F_q(y_i) - F_{q'}(y_i))`.

Differences of form with the paper: as in lem:ipm (a)
(`Incognita.Statements.P002.ipm_pseudometric`). The ordering of `S` is any increasing bijection
`e : Fin (M + 1) → S` (so `|S| = M + 1`, indices `0, …, M`, the paper's `1, …, M` shifted down
by one; the paper's `M` is our `M + 1`); `y_i` is `e i.castSucc` and `y_{i+1}` is `e i.succ`
for `i : Fin M`. The distribution function `F_q(s) = ∑_{y ≤ s} q(y)` (def:laws) is written out as
a filtered sum.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm-order`, Abel identity] For an increasing enumeration `y_0 < ⋯ < y_M`
of `S`, `∑_y f(y)(q(y) - q'(y)) = ∑_{i<M} (f(y_i) - f(y_{i+1}))(F_q(y_i) - F_{q'}(y_i))`. -/
theorem ipm_order_abel
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {M : ℕ} (e : Fin (M + 1) → S) (he : StrictMono fun i ↦ (e i : ℝ))
    (he' : Function.Surjective e)
    (f : S → ℝ) {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) :
    ∑ y, f y * (q y - q' y) =
      ∑ i : Fin M, (f (e i.castSucc) - f (e i.succ)) *
        (∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ e i.castSucc), q z -
          ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ e i.castSucc), q' z) := by
  sorry

end Incognita.Statements.P002
