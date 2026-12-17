/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # The image of a composition-product by a map acting fibre by fibre

`MeasureTheory.Measure.map_compProd_of_map_fiber`: if a map `(x, y) ↦ (f x, g (x, y))` sends each
fibre law `κ x` to `η (f x)`, it sends `μ ⊗ₘ κ` to `μ.map f ⊗ₘ η`. Mathlib's `compProd_map` is the
case `f = id`, `g (x, y) = g' y`. -/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y']

/-- If a map `(x, y) ↦ (f x, g (x, y))` sends each fibre law `κ x` to `η (f x)`, it sends the
composition-product `μ ⊗ₘ κ` to `μ.map f ⊗ₘ η`. -/
lemma map_compProd_of_map_fiber (μ : Measure X) [SFinite μ] (κ : Kernel X Y)
    [IsSFiniteKernel κ] (η : Kernel X' Y') [IsSFiniteKernel η] {f : X → X'} (hf : Measurable f)
    {g : X × Y → Y'} (hg : Measurable g) (hfib : ∀ x, (κ x).map (fun y ↦ g (x, y)) = η (f x)) :
    (μ ⊗ₘ κ).map (fun p ↦ (f p.1, g p)) = μ.map f ⊗ₘ η := by
  have hφ : Measurable fun p : X × Y ↦ (f p.1, g p) := (hf.comp measurable_fst).prodMk hg
  ext s hs
  rw [map_apply hφ hs, compProd_apply (hφ hs), compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun x ↦ ?_
  rw [← hfib x, map_apply (f := fun y ↦ g (x, y)) (hg.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

end MeasureTheory.Measure
