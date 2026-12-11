/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.CondExp

/-! # Freezing an independent parameter

If a random element `W` is independent of `V`, and for every fixed parameter `a` the variables
`f a W` and `g a W` are independent, with `g a W` of a law `ν` that does not depend on `a`, then the
same holds at the random parameter `a = A(V)`: `g (A V) W` has the law `ν` and is independent of the
pair `(V, f (A V) W)`.

This is the step of the Markov property of a process at a time read from independent data (the
"freezing lemma").

The same identity for expectations: `E[H(V, W)] = E[∫ H(V, w) μ(dw)]` for independent `V`, `W`,
with `μ` the law of `W`.

## Main statements

* `ProbabilityTheory.indepFun_freeze`, `ProbabilityTheory.integral_comp_of_indepFun`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω S E T F G : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace E]
  [MeasurableSpace T] [MeasurableSpace F] [MeasurableSpace G]

/-- **Freezing lemma**: let `W` be independent of `V`, and `f a`, `g a` maps such that, under the
law `μ` of `W`, `f a` and `g a` are independent and `g a` has the law `ν`, for every parameter `a`.
Then for a measurable `A`, `g (A V) W` has the law `ν` and is independent of `(V, f (A V) W)`. -/
lemma indepFun_freeze {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} {W : Ω → E}
    (hV : Measurable V) (hW : Measurable W) (hVW : IndepFun V W P) {A : S → T} (hA : Measurable A)
    {f : T → E → F} {g : T → E → G} (hf : Measurable fun p : T × E ↦ f p.1 p.2)
    (hg : Measurable fun p : T × E ↦ g p.1 p.2) {ν : Measure G}
    (hfix : ∀ a, IndepFun (f a) (g a) (P.map W)) (hlaw : ∀ a, (P.map W).map (g a) = ν) :
    IndepFun (fun ω ↦ (V ω, f (A (V ω)) (W ω))) (fun ω ↦ g (A (V ω)) (W ω)) P ∧
      P.map (fun ω ↦ g (A (V ω)) (W ω)) = ν := by
  set μ := P.map W
  have hprod : P.map (fun ω ↦ (V ω, W ω)) = (P.map V).prod μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable).1 hVW
  have hfa : ∀ a, Measurable (f a) := fun a ↦ hf.comp (measurable_const.prodMk measurable_id)
  have hga : ∀ a, Measurable (g a) := fun a ↦ hg.comp (measurable_const.prodMk measurable_id)
  have hΨ : Measurable fun p : S × E ↦ (p.1, f (A p.1) p.2) :=
    measurable_fst.prodMk (hf.comp ((hA.comp measurable_fst).prodMk measurable_snd))
  have hΓ : Measurable fun p : S × E ↦ g (A p.1) p.2 :=
    hg.comp ((hA.comp measurable_fst).prodMk measurable_snd)
  -- the key identity `P((V, f) ∈ s, g ∈ t) = ν t * P((V, f) ∈ s)`
  have key : ∀ s t, MeasurableSet s → MeasurableSet t →
      P ((fun ω ↦ (V ω, f (A (V ω)) (W ω))) ⁻¹' s ∩ (fun ω ↦ g (A (V ω)) (W ω)) ⁻¹' t) =
        ν t * P ((fun ω ↦ (V ω, f (A (V ω)) (W ω))) ⁻¹' s) := by
    intro s t hs ht
    have hst : MeasurableSet ((fun p : S × E ↦ (p.1, f (A p.1) p.2)) ⁻¹' s ∩
        (fun p : S × E ↦ g (A p.1) p.2) ⁻¹' t) := (hΨ hs).inter (hΓ ht)
    have e1 : (fun ω ↦ (V ω, f (A (V ω)) (W ω))) ⁻¹' s ∩ (fun ω ↦ g (A (V ω)) (W ω)) ⁻¹' t =
        (fun ω ↦ (V ω, W ω)) ⁻¹' ((fun p : S × E ↦ (p.1, f (A p.1) p.2)) ⁻¹' s ∩
          (fun p : S × E ↦ g (A p.1) p.2) ⁻¹' t) := rfl
    have e2 : (fun ω ↦ (V ω, f (A (V ω)) (W ω))) ⁻¹' s =
        (fun ω ↦ (V ω, W ω)) ⁻¹' ((fun p : S × E ↦ (p.1, f (A p.1) p.2)) ⁻¹' s) := rfl
    rw [e1, e2, ← Measure.map_apply (hV.prodMk hW) hst,
      ← Measure.map_apply (hV.prodMk hW) (hΨ hs), hprod, Measure.prod_apply hst,
      Measure.prod_apply (hΨ hs),
      ← lintegral_const_mul (ν t) (measurable_measure_prodMk_left (hΨ hs))]
    refine lintegral_congr fun v ↦ ?_
    have hsv : MeasurableSet (Prod.mk v ⁻¹' s) := measurable_prodMk_left hs
    change μ (f (A v) ⁻¹' (Prod.mk v ⁻¹' s) ∩ g (A v) ⁻¹' t) =
      ν t * μ (f (A v) ⁻¹' (Prod.mk v ⁻¹' s))
    rw [(hfix (A v)).measure_inter_preimage_eq_mul _ _ hsv ht, mul_comm, ← hlaw (A v),
      Measure.map_apply (hga (A v)) ht]
  have hm : Measurable fun ω ↦ g (A (V ω)) (W ω) := hΓ.comp (hV.prodMk hW)
  have hlaw' : P.map (fun ω ↦ g (A (V ω)) (W ω)) = ν := by
    ext t ht
    rw [Measure.map_apply hm ht]
    simpa using key Set.univ t MeasurableSet.univ ht
  refine ⟨?_, hlaw'⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [key s t hs ht, mul_comm, ← hlaw', Measure.map_apply hm ht]

/-- For independent `V` and `W` and a bounded measurable `H`, `E[H(V, W)] = E[∫ H(V, w) μ(dw)]`,
where `μ` is the law of `W`: the variable `V` may be frozen in the integral over `W`. The mean of
Tau Ceti's `condExp_comp_prodMk_ae_eq_integral_of_indep`, given `σ(V)`. -/
lemma integral_comp_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} {W : Ω → E}
    (hV : Measurable V) (hW : Measurable W) (hVW : IndepFun V W P) {H : S × E → ℝ}
    (hH : Measurable H) {C : ℝ} (hC : ∀ z, |H z| ≤ C) :
    ∫ ω, H (V ω, W ω) ∂P = ∫ ω, ∫ w, H (V ω, w) ∂(P.map W) ∂P := by
  have hm : MeasurableSpace.comap V inferInstance ≤ mΩ := hV.comap_le
  have hint : Integrable (fun ω ↦ H (V ω, W ω)) P :=
    Integrable.of_bound (hH.comp (hV.prodMk hW)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hC (V ω, W ω))
  have h := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm
    (comap_measurable V) hW ((IndepFun_iff_Indep V W P).1 hVW).symm hH.stronglyMeasurable hint
  rw [← integral_condExp hm]
  exact integral_congr_ae h

end ProbabilityTheory
