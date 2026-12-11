/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-! # Independence of σ-algebras under an image measure

* `ProbabilityTheory.indep_map_iff`: two sub-σ-algebras of the target are independent under the
  image measure `μ.map φ` if and only if their preimages by `φ` are independent under `μ`. This is
  the σ-algebra form, with no finiteness assumption, of LML's `ProbabilityTheory.indepFun_map_iff`,
  which is about two functions and a finite measure.
-/

@[expose] public section

open MeasureTheory MeasurableSpace

namespace ProbabilityTheory

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {μ : Measure Ω}

/-- Two sub-σ-algebras of the target are independent under the image measure `μ.map φ` if and
only if their preimages by `φ` are independent under `μ`. -/
lemma indep_map_iff {φ : Ω → β} (hφ : Measurable φ) {m₁ m₂ : MeasurableSpace β} (h₁ : m₁ ≤ mβ)
    (h₂ : m₂ ≤ mβ) :
    Indep m₁ m₂ (@Measure.map Ω β mΩ mβ φ μ) ↔ Indep (m₁.comap φ) (m₂.comap φ) μ := by
  have key : ∀ A B : Set β, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ((@Measure.map Ω β mΩ mβ φ μ (A ∩ B) =
        @Measure.map Ω β mΩ mβ φ μ A * @Measure.map Ω β mΩ mβ φ μ B) ↔
        μ (φ ⁻¹' A ∩ φ ⁻¹' B) = μ (φ ⁻¹' A) * μ (φ ⁻¹' B)) := fun A B hA hB ↦ by
    rw [Measure.map_apply hφ ((h₁ A hA).inter (h₂ B hB)), Measure.map_apply hφ (h₁ A hA),
      Measure.map_apply hφ (h₂ B hB), Set.preimage_inter]
  rw [Indep_iff, Indep_iff]
  constructor
  · rintro h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact (key A B hA hB).1 (h A B hA hB)
  · intro h A B hA hB
    exact (key A B hA hB).2 (h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩)

end ProbabilityTheory
