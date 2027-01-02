/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice

/-! # P018, after `lem:goods`: two horizons cost at most `4/3`, in any dimension -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:goods`, Step 4 of its proof, and the sentence "A pair never costs more
than `4/3`, in any dimension" of the open question on the price for four arms] Let `d ≥ 1` and
`p_1, p_2 ∈ [0, ∞)^d` with `|p_1|_1 ≤ |p_2|_1`. Then `Γ(p_1, p_2) ≤ 4/3`: there are `z_1 ≤ z_2`,
coordinatewise, with `z_i ∈ P_i` and `|z_i|_1 ≤ (4/3) |p_i|_1`.

Form: the horizons are numbered from 0, so `p_1` and `p_2` are `p 0` and `p 1`. The price is an
infimum in `[0, ∞]`, so the path is a claim of its own. Step 4 is about two points `p_i`, `p_j` of a
longer family: this is the pair `(p_i, p_j)`, whose sets are contained in those of the family. -/
theorem pair_price {d : ℕ} (hd : 1 ≤ d) {p : Fin 2 → Fin d → ℝ} (h0 : 0 ≤ p)
    (hp : ∑ k, p 0 k ≤ ∑ k, p 1 k) :
    purchasePrice p ≤ 4 / 3 ∧ ∃ z, IsPurchasePath p (4 / 3) z := by
  sorry

end Incognita.Statements.P018
