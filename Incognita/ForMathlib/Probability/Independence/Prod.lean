/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Independence.Integration

/-! # Pairing two independent families on a product space

* `ProbabilityTheory.iIndepFun_prodMk_prod`: if `(X i)_i` is independent under `μ` and `(Y i)_i`
  under `ν`, then the pairs `(X i, Y i)_i` are independent under `μ ⊗ ν`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  {ν : Measure Ω'} {E F : ι → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)]
  {X : ∀ i, Ω → E i} {Y : ∀ i, Ω' → F i}

/-- If `(X i)_i` is independent under `μ` and `(Y i)_i` is independent under `ν`, then the pairs
`(X i, Y i)_i` are independent under `μ ⊗ ν`. -/
lemma iIndepFun_prodMk_prod (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXi : iIndepFun X μ) (hYi : iIndepFun Y ν) :
    iIndepFun (fun i (p : Ω × Ω') ↦ (X i p.1, Y i p.2)) (μ.prod ν) := by
  classical
  have := hXi.isProbabilityMeasure
  have := hYi.isProbabilityMeasure
  have hm (i : ι) : Measurable fun p : Ω × Ω' ↦ (X i p.1, Y i p.2) :=
    ((hX i).comp measurable_fst).prodMk ((hY i).comp measurable_snd)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J B hB
  -- the sets outside `J` play no role: replace them by the whole space
  set C : ∀ i, Set (E i × F i) := fun i ↦ if i ∈ J then B i else Set.univ with hCdef
  have hCJ {i : ι} (hi : i ∈ J) : C i = B i := by simp only [hCdef, hi, ↓reduceIte]
  have hC (i : ι) : MeasurableSet (C i) := by
    by_cases hi : i ∈ J
    · rw [hCJ hi]; exact hB i hi
    · simp only [hCdef, hi, ↓reduceIte, MeasurableSet.univ]
  -- the measure of the section at `x` of the event `i`
  set g : ∀ i, E i → ℝ≥0∞ := fun i x ↦ ν (Y i ⁻¹' (Prod.mk x ⁻¹' C i))
  have hg (i : ι) : Measurable (g i) := measurable_measure_prodMk_left
    (s := (fun q : E i × Ω' ↦ (q.1, Y i q.2)) ⁻¹' C i)
    ((measurable_fst.prodMk ((hY i).comp measurable_snd)) (hC i))
  have hone (i : ι) : (μ.prod ν) ((fun p : Ω × Ω' ↦ (X i p.1, Y i p.2)) ⁻¹' C i) =
      ∫⁻ x, g i (X i x) ∂μ := Measure.prod_apply (hm i (hC i))
  calc (μ.prod ν) (⋂ i ∈ J, (fun p : Ω × Ω' ↦ (X i p.1, Y i p.2)) ⁻¹' B i)
  _ = (μ.prod ν) (⋂ i ∈ J, (fun p : Ω × Ω' ↦ (X i p.1, Y i p.2)) ⁻¹' C i) := by
    congr 1
    exact Set.iInter₂_congr fun i hi ↦ by rw [hCJ hi]
  _ = ∫⁻ x, ν (⋂ i ∈ J, Y i ⁻¹' (Prod.mk (X i x) ⁻¹' C i)) ∂μ := by
    rw [Measure.prod_apply (J.measurableSet_biInter fun i _ ↦ hm i (hC i))]
    refine lintegral_congr fun x ↦ congrArg ν ?_
    ext y
    simp
  _ = ∫⁻ x, ∏ i ∈ J, g i (X i x) ∂μ := lintegral_congr fun x ↦
    (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hYi) J
      fun i _ ↦ measurable_prodMk_left (hC i)
  _ = ∏ i ∈ J, ∫⁻ x, g i (X i x) ∂μ :=
    lintegral_prod_eq_prod_lintegral_of_indepFun J (fun i x ↦ g i (X i x)) (hXi.comp g hg)
      fun i ↦ (hg i).comp (hX i)
  _ = ∏ i ∈ J, (μ.prod ν) ((fun p : Ω × Ω' ↦ (X i p.1, Y i p.2)) ⁻¹' B i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [← hone i, hCJ hi]

end ProbabilityTheory
