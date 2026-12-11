/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Gaussian laws and processes along a measure-preserving map

A random variable with a Gaussian law, or a Gaussian process, composed with a measure-preserving
map is still Gaussian: its law does not change. For example, a Gaussian process on `(Ω, P)` stays
Gaussian on a product `(Ω' × Ω, ν ⊗ P)` read through the second coordinate.

* `ProbabilityTheory.HasGaussianLaw.comp_measurePreserving`
* `ProbabilityTheory.IsGaussianProcess.comp_measurePreserving`
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Ω' E T : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {μ : Measure Ω'} [MeasurableSpace E] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  {g : Ω' → Ω}

/-- A random variable with a Gaussian law, composed with a measure-preserving map, has a Gaussian
law. -/
lemma HasGaussianLaw.comp_measurePreserving {X : Ω → E} (hX : HasGaussianLaw X P)
    (hg : MeasurePreserving g μ P) : HasGaussianLaw (X ∘ g) μ where
  aemeasurable := (hg.map_eq ▸ hX.aemeasurable).comp_measurable hg.measurable
  isGaussian_map := by
    rw [← AEMeasurable.map_map_of_aemeasurable (hg.map_eq ▸ hX.aemeasurable)
      hg.measurable.aemeasurable, hg.map_eq]
    exact hX.isGaussian_map

/-- A Gaussian process, composed with a measure-preserving map, is a Gaussian process. -/
lemma IsGaussianProcess.comp_measurePreserving {X : T → Ω → E} (hX : IsGaussianProcess X P)
    (hg : MeasurePreserving g μ P) : IsGaussianProcess (fun t ω ↦ X t (g ω)) μ where
  hasGaussianLaw I := (hX.hasGaussianLaw I).comp_measurePreserving hg

end ProbabilityTheory
