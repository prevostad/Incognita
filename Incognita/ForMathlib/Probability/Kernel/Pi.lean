/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite products of kernels and of measures indexed by `Fin (m + 1)`

## Main statements

* `Incognita.measurable_snoc`: appending a last coordinate is measurable.
* `Incognita.map_snoc_prod_pi`: the product of `m + 1` σ-finite measures is the image, by
  `(y, z) ↦ Fin.snoc y z`, of the product of the first `m` and the last one.
* `Incognita.exists_kernel_pi`: the product `b ↦ Measure.pi (fun i ↦ G i b)` of finitely many Markov
  kernels is a Markov kernel (its measurability is LMLExplore's `Measure.measurable_pi_comp`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita

/-- Appending a last coordinate, `(y, z) ↦ Fin.snoc y z`, is measurable. -/
lemma measurable_snoc {𝓨 : Type*} [MeasurableSpace 𝓨] {m : ℕ} :
    Measurable (fun p : (Fin m → 𝓨) × 𝓨 ↦ Fin.snoc (α := fun _ ↦ 𝓨) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The product of `m + 1` σ-finite measures is the image, by `(y, z) ↦ Fin.snoc y z`, of the
product of the first `m` and the last one. -/
lemma map_snoc_prod_pi {𝓨 : Type*} [MeasurableSpace 𝓨] {m : ℕ} (μ : Fin (m + 1) → Measure 𝓨)
    [∀ i, SigmaFinite (μ i)] :
    ((Measure.pi fun i : Fin m ↦ μ i.castSucc).prod (μ (Fin.last m))).map
      (fun p ↦ Fin.snoc (α := fun _ ↦ 𝓨) p.1 p.2) = Measure.pi μ := by
  have hS := measurable_snoc (𝓨 := 𝓨) (m := m)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : (fun p : (Fin m → 𝓨) × 𝓨 ↦ Fin.snoc (α := fun _ ↦ 𝓨) p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m ↦ s i.castSucc) ×ˢ s (Fin.last m) := by
    ext p
    simp [Fin.forall_fin_succ']
  rw [Measure.map_apply hS (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc (fun i ↦ μ i (s i))]

/-- The product `b ↦ Measure.pi (fun i ↦ G i b)` of finitely many Markov kernels is a Markov
kernel. -/
lemma exists_kernel_pi {β ι : Type*} [MeasurableSpace β] [Fintype ι] {𝓨 : ι → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] (G : ∀ i, Kernel β (𝓨 i)) [∀ i, IsMarkovKernel (G i)] :
    ∃ κ : Kernel β (∀ i, 𝓨 i), IsMarkovKernel κ ∧ ∀ b, κ b = Measure.pi fun i ↦ G i b := by
  have hmeas : Measurable fun b ↦ Measure.pi fun i ↦ G i b :=
    (Measure.measurable_pi_comp (Ω := fun _ ↦ β) (G := fun i ↦ ⇑(G i))
      fun i ↦ (G i).measurable).comp (Measurable.of_eval fun _ ↦ measurable_id)
  refine ⟨⟨fun b ↦ Measure.pi fun i ↦ G i b, hmeas⟩, ⟨fun b ↦ ?_⟩, fun _ ↦ rfl⟩
  simp only [Kernel.coe_mk]
  infer_instance

end Incognita
