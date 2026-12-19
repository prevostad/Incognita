/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.EValues.TestSupermartingale.IID

/-! # Ville's inequality for products of an e-variable along i.i.d. variables

Complement to LMLExplore's `LMLExplore.EValues.TestSupermartingale.IID`, whose
`ProbabilityTheory.measure_exists_le_seqBlockProd_le` is Ville's inequality for products over
blocks of the coordinates of `ℕ → 𝓧` under an i.i.d. law: its form for blocks of length `1` along
independent variables of a common law, on any probability space.

## Main statements

* `Incognita.measure_exists_le_prod_le_of_iIndepFun`: if `X 0, X 1, …` are independent of law
  `μ` and `e ≥ 0` is measurable with `∫⁻ e dμ ≤ 1`, then
  `P(∃ n, c ≤ ∏_{i < n} e (X i)) ≤ c⁻¹`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Ville's inequality for products of an e-variable along i.i.d. variables**: if `X 0, X 1, …`
are independent of law `μ`, and `e` is a measurable `[0, ∞]`-valued function with
`∫⁻ e dμ ≤ 1`, then `P(∃ n, c ≤ ∏_{i < n} e (X i)) ≤ c⁻¹`. LMLExplore's
`measure_exists_le_seqBlockProd_le` with blocks of length `1`, transferred from the coordinates of
`ℕ → 𝓧` by the law of the sequence. -/
lemma measure_exists_le_prod_le_of_iIndepFun {X : ℕ → Ω → 𝓧} {μ : Measure 𝓧}
    (hX : ∀ i, HasLaw (X i) μ P) (hind : iIndepFun X P) {e : 𝓧 → ℝ≥0∞} (he : Measurable e)
    (heμ : ∫⁻ x, e x ∂μ ≤ 1) (c : ℝ≥0∞) :
    P {ω | ∃ n : ℕ, c ≤ ∏ i ∈ Finset.range n, e (X i ω)} ≤ c⁻¹ := by
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hX i).aemeasurable
  -- the law of the sequence is the i.i.d. law of `μ`
  have hlaw : P.map (fun ω i ↦ X i ω) = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
    rw [hind.map_fun_eq_infinitePi_map₀' hXm]
    congr 1
    funext i
    exact (hX i).map_eq
  have h_map := Measure.le_map_apply (aemeasurable_pi_iff.2 hXm)
    {y : ℕ → 𝓧 | ∃ n : ℕ, c ≤ ∏ i ∈ Finset.range n, e (y i)}
  rw [hlaw] at h_map
  refine h_map.trans ?_
  -- blocks of length `1`
  have hV : Measurable fun x : Fin 1 → 𝓧 ↦ e (x 0) := he.comp (measurable_pi_apply 0)
  have hVP : ∫⁻ x, e (x 0) ∂Measure.pi (fun _ : Fin 1 ↦ μ) ≤ 1 := by
    rw [(measurePreserving_eval (μ := fun _ : Fin 1 ↦ μ) 0).lintegral_comp he]
    exact heμ
  have h := measure_exists_le_seqBlockProd_le μ hV hVP c
  convert h using 3 with y
  simp [seqBlockProd_def]

end Incognita
