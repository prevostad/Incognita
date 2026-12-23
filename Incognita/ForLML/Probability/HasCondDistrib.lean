/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
public import LMLExplore.Probability.HasCondDistrib

/-! # Conditional distribution of a constant; conditioning on a graph

Complements to LML's `LeanMachineLearning.ForMathlib.Probability.HasCondDistrib`.

## Main statements

* `Incognita.hasCondDistrib_const_dirac`: a constant random variable `c` has the
  conditional law `δ_c` given any measurable random variable (formerly in LML's namespace
  `ProbabilityTheory`, where the old name is a deprecated alias).
* `Incognita.HasCondDistrib.of_prodMk_comp`: conditioning on `(X, f X)` is conditioning on `X`
  (a converse of Mathlib's `HasCondDistrib.comp_right` for the graph of `f`, which need not be a
  measurable embedding).
* `ProbabilityTheory.HasCondDistrib.cond_preimage`: a conditional law given `X` is unchanged when
  the measure is conditioned on an event `{X ∈ s}` (from LMLExplore's
  `HasCondDistrib.restrict_preimage`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita

/-- A constant random variable has the conditional law `δ_c` given any measurable `X`. -/
lemma hasCondDistrib_const_dirac {Ω β γ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → β} (hX : Measurable X)
    (c : γ) : HasCondDistrib (fun _ ↦ c) X (Kernel.const β (Measure.dirac c)) P where
  aemeasurable := (hX.prodMk measurable_const).aemeasurable
  map_eq := by
    rw [Measure.compProd_const, Measure.prod_dirac, Measure.map_map measurable_prodMk_right hX]
    rfl

/-- Conditioning on the pair `(X, f X)`, for a measurable `f`, is conditioning on `X`: if `Y` has
the conditional law `η` given `(X, f X)`, it has the conditional law `x ↦ η (x, f x)` given `X`. -/
lemma HasCondDistrib.of_prodMk_comp {Ω β γ 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace 𝓨] {P : Measure Ω} [SFinite P]
    {X : Ω → β} {Y : Ω → 𝓨} {f : β → γ} (hf : Measurable f) {η : Kernel (β × γ) 𝓨}
    [IsSFiniteKernel η] (h : HasCondDistrib Y (fun ω ↦ (X ω, f (X ω))) η P) :
    HasCondDistrib Y X (η.comap (fun x ↦ (x, f x)) (measurable_id.prodMk hf)) P := by
  have hX : AEMeasurable X P := measurable_fst.comp_aemeasurable h.aemeasurable_fst
  have hg : Measurable (fun x : β ↦ (x, f x)) := measurable_id.prodMk hf
  have hgi : Measurable (Prod.map (fun x : β ↦ (x, f x)) (id : 𝓨 → 𝓨)) :=
    hg.prodMap measurable_id
  have hq : Measurable (fun q : (β × γ) × 𝓨 ↦ (q.1.1, q.2)) := by fun_prop
  refine ⟨hX.prodMk h.aemeasurable_snd, ?_⟩
  calc P.map (fun ω ↦ (X ω, Y ω))
      = (P.map (fun ω ↦ ((X ω, f (X ω)), Y ω))).map (fun q ↦ (q.1.1, q.2)) := by
        rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable h.aemeasurable]
        rfl
    _ = ((P.map X).map (fun x ↦ (x, f x)) ⊗ₘ η).map (fun q ↦ (q.1.1, q.2)) := by
        rw [h.map_eq, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX]
        rfl
    _ = ((P.map X ⊗ₘ η.comap _ hg).map (Prod.map (fun x ↦ (x, f x)) id)).map
          (fun q ↦ (q.1.1, q.2)) := by
        congr 1
        ext s hs
        rw [Measure.map_apply hgi hs, Measure.compProd_apply (hs.preimage hgi),
          Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
        rfl
    _ = P.map X ⊗ₘ η.comap _ hg := by
        rw [Measure.map_map hq hgi]
        exact Measure.map_id

/-- A conditional law given `X` is unchanged when the measure is conditioned on an event
`{X ∈ s}` of `X`: LMLExplore's `HasCondDistrib.restrict_preimage`, up to the normalisation. -/
lemma _root_.ProbabilityTheory.HasCondDistrib.cond_preimage {Ω β 𝓨 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace β] [MeasurableSpace 𝓨] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → β} {Y : Ω → 𝓨} {κ : Kernel β 𝓨} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) {s : Set β} (hs : MeasurableSet s) :
    HasCondDistrib Y X κ (P[|X ⁻¹' s]) := by
  have h' := h.restrict_preimage hs
  refine ⟨h'.aemeasurable.smul_measure _, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ h'.aemeasurable, h'.map_eq,
    Measure.map_smul _ h'.aemeasurable_fst, Measure.compProd_smul_left]

end Incognita

namespace ProbabilityTheory

@[deprecated (since := "2026-11-19")]
alias hasCondDistrib_const_dirac := Incognita.hasCondDistrib_const_dirac

end ProbabilityTheory
