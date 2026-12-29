/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P018, `lem:goods` and `thm:price`(iii): the values of `Γ_d` -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:goods`; Theorem `thm:price`(iii)] `Γ_1 = 1`, `Γ_2 = 4/3`, and `Γ_d` is
nondecreasing in `d`, with `max {2d / (d + 1), e (1 - 3 / (2 √d))} ≤ Γ_d ≤ e` for every `d ≥ 1`.

Form: the numbers `Γ_d` are in `[0, ∞]`. -/
theorem goods_values : priceOfGoods 1 = 1 ∧ priceOfGoods 2 = 4 / 3 ∧
    ∀ d : ℕ, 1 ≤ d → priceOfGoods d ≤ priceOfGoods (d + 1) ∧
      ENNReal.ofReal (max (2 * d / (d + 1)) (Real.exp 1 * (1 - 3 / (2 * √d)))) ≤ priceOfGoods d ∧
      priceOfGoods d ≤ ENNReal.ofReal (Real.exp 1) := by
  sorry

end Incognita.Statements.P018
