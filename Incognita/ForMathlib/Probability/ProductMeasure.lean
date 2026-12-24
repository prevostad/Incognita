/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Independence.Prod
public import Mathlib.Probability.Independence.InfinitePi

/-! # Two coordinates of an infinite product measure, and pairs of coordinates of two of them

## Main statements

* `Incognita.infinitePi_map_zero_one`: the first two values of an i.i.d. sequence of law `m` have
  law `m ⊗ m`; the case `i = 0`, `j = 1` of Mathlib's `Measure.infinitePi_map_eval_prod` (any
  family of probability measures, any two distinct coordinates).
* `Incognita.infinitePi_prod_map_prodMk`: pairing the coordinates of `⨂ μ_i` and `⨂ ν_i` gives
  `⨂ (μ_i ⊗ ν_i)`; the case of the coordinate maps of `ProbabilityTheory.iIndepFun_prodMk_prod`
  (any two independent families), as an equality of laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita

/-- The first two values of an i.i.d. sequence of law `m` have law `m ⊗ m` (Mathlib's
`Measure.infinitePi_map_eval_prod`). -/
lemma infinitePi_map_zero_one (m : Measure ℝ) [IsProbabilityMeasure m] :
    (Measure.infinitePi fun _ : ℕ ↦ m).map (fun w ↦ (w 0, w 1)) = m.prod m :=
  Measure.infinitePi_map_eval_prod zero_ne_one

/-- Pairing the coordinates of `⨂ μ_i` and `⨂ ν_i`, independent of each other, gives
`⨂ (μ_i ⊗ ν_i)`: `ProbabilityTheory.iIndepFun_prodMk_prod` for the coordinate maps, as an equality
of laws. -/
lemma infinitePi_prod_map_prodMk {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ι → Measure X) (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1
    (iIndepFun_prodMk_prod (X := fun i (x : ι → X) ↦ x i) (Y := fun i (y : ι → Y) ↦ y i)
      (by fun_prop) (by fun_prop) (iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop))
      (iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)))]
  congr 1
  funext i
  exact ((measurePreserving_eval_infinitePi μ i).prod
    (measurePreserving_eval_infinitePi ν i)).map_eq

end Incognita
