/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteCellLaw
public import Incognita.P001.DiscreteLikelihood

/-! # P001, `lem:g-restart`: restarting a Brownian motion at a level known in advance

The proof of [INC-P001, Lemma `lem:g-restart`], a step of the proof of `lem:g-step` (the frozen
statement `Incognita.Statements.P001.discrete_dense`, still open): let `Y` be `|ι|` independent
standard Brownian motions (the law `𝕎^{⊗ι}`), independent of a σ-algebra `𝒢`, and let
`b ∈ [0, ∞)^ι`, `c ∈ (0, ∞)^ι` be `𝒢`-measurable. Then

* (a) the paths restarted at the levels `b`, `(Y_k(b_k + r) - Y_k(b_k))_{r, k}`, have the law
  `𝕎^{⊗ι}` and are independent of `𝒢 ∨ σ(Y_k(r ∧ b_k) : r ≥ 0, k)`;
* (b) the rescaled paths `(Y_k(c_k r) / √c_k)_{r, k}` have the law `𝕎^{⊗ι}` and are independent
  of `𝒢`.

The proof is the paper's: freeze `b` and `c` (the freezing lemma
`ProbabilityTheory.indepFun_freeze`, the paper's `(eq:g-freeze)`); at fixed levels, (a) is the
Markov property at a fixed time (`Incognita.P001.fixedTime_markov`, read on the canonical strong
model of `𝕎^{⊗ι}`, `wiener_stop_restart`) and (b) is Brownian scaling (Tau Ceti's
`TauCeti.map_scale_wienerMeasure`).

## Main statements

* `Incognita.P001.restart_at_level` [INC-P001, Lemma `lem:g-restart`(a)].
* `Incognita.P001.scale_at_level` [INC-P001, Lemma `lem:g-restart`(b)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

variable {ι : Type*} [Fintype ι]

/-- **The Markov property of `𝕎^{⊗ι}` at fixed levels**: under the law of `|ι|` independent
standard Brownian motions, the paths stopped at the levels `a_k` are independent of the paths
restarted at `a_k`, which have the same law. `Incognita.P001.fixedTime_markov` on the canonical
strong model `Leb|_{[0,1]} ⊗ 𝕎^{⊗ι}` (`isStrongModel_of_brownian`). -/
lemma wiener_stop_restart (a : ι → ℝ≥0) :
    IndepFun (fun w : ι → C(ℝ≥0, ℝ) ↦
        fun k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
      (fun w : ι → C(ℝ≥0, ℝ) ↦ fun k ↦ restartPath (a k) (w k))
      (Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure) ∧
    (Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure).map
        (fun w : ι → C(ℝ≥0, ℝ) ↦ fun k ↦ restartPath (a k) (w k)) =
      Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure := by
  have hM := isStrongModel_of_brownian (α := ι) TauCeti.wienerMeasure (fun t y ↦ y t)
    (fun t ↦ (continuous_eval_const t).measurable) (fun y ↦ y.continuous)
    TauCeti.isPreBrownianReal_eval_wienerMeasure
  have h := fixedTime_markov hM 0 a
  simp only [drift_zero] at h
  rwa [show (fun ω ↦ productModelPaths (α := ι) (fun t (y : C(ℝ≥0, ℝ)) ↦ y t)
      (fun y ↦ y.continuous) ω) = productModelPaths (fun t (y : C(ℝ≥0, ℝ)) ↦ y t)
      (fun y ↦ y.continuous) from rfl, map_Y_eq_pi_wienerMeasure hM] at h

variable {Ω : Type*}

/-- [INC-P001, Lemma `lem:g-restart`(a)] **Restarting at a level known in advance**: let `Y` be
`|ι|` independent standard Brownian motions (`P.map Y = 𝕎^{⊗ι}`), independent of a σ-algebra
`𝒢 ⊆ ℱ`, and `b ∈ [0, ∞)^ι` a `𝒢`-measurable level. Then the restarted paths
`(Y_k(b_k + r) - Y_k(b_k))_{r ≥ 0, k}` have the law `𝕎^{⊗ι}` and are independent of
`𝒢 ∨ σ(Y_k(r ∧ b_k) : r ≥ 0, k)`. -/
theorem restart_at_level (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ι → C(ℝ≥0, ℝ)} (hYm : Measurable Y)
    (hlaw : P.map Y = Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure)
    (hind : Indep G (MeasurableSpace.comap Y inferInstance) P)
    {b : Ω → ι → ℝ≥0} (hb : Measurable[G] b) :
    P.map (fun ω k ↦ restartPath (b ω k) (Y ω k)) =
        Measure.pi (fun _ : ι ↦ TauCeti.wienerMeasure) ∧
      Indep (G ⊔ MeasurableSpace.comap (fun ω k ↦
          (⟨fun s ↦ Y ω k (min s (b ω k)), by fun_prop⟩ : C(ℝ≥0, ℝ))) inferInstance)
        (MeasurableSpace.comap (fun ω k ↦ restartPath (b ω k) (Y ω k)) inferInstance) P := by
  have hV : @Measurable Ω Ω mΩ G id := measurable_id'' hG
  have hVW : @IndepFun Ω Ω (ι → C(ℝ≥0, ℝ)) mΩ G _ id Y P := by
    rw [@IndepFun_iff_Indep Ω Ω (ι → C(ℝ≥0, ℝ)) mΩ G, MeasurableSpace.comap_id]
    exact hind
  have key := @indepFun_freeze Ω Ω (ι → C(ℝ≥0, ℝ)) (ι → ℝ≥0) (ι → C(ℝ≥0, ℝ))
    (ι → C(ℝ≥0, ℝ)) mΩ G _ _ _ _ P _ id Y hV hYm hVW b hb
    (fun a w k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
    (fun a w k ↦ restartPath (a k) (w k)) measurable_stopPaths measurable_restartPaths
    (Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure) (fun a ↦ hlaw ▸ (wiener_stop_restart a).1)
    (fun a ↦ hlaw ▸ (wiener_stop_restart a).2)
  refine ⟨key.2, ?_⟩
  have h1 := key.1
  rw [@IndepFun_iff_Indep Ω (Ω × (ι → C(ℝ≥0, ℝ))) (ι → C(ℝ≥0, ℝ)) mΩ (G.prod _),
    MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id] at h1
  exact h1

omit [Fintype ι] in
/-- The rescaled paths `(Y_k(a_k r) / √a_k)_{r, k}` are a jointly Borel function of the scales and
the paths. -/
lemma measurable_scalePaths :
    Measurable fun p : {a : ι → ℝ≥0 // ∀ k, a k ≠ 0} × (ι → C(ℝ≥0, ℝ)) ↦ fun k ↦
      (⟨fun r ↦ (√(p.1.val k : ℝ))⁻¹ * p.2 k (p.1.val k * r), by fun_prop⟩ : C(ℝ≥0, ℝ)) := by
  refine measurable_pi_continuousMap_of_eval fun k r ↦ ?_
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := continuous_eval.measurable
  have ha : Measurable fun p : {a : ι → ℝ≥0 // ∀ k, a k ≠ 0} × (ι → C(ℝ≥0, ℝ)) ↦ p.1.val k :=
    (measurable_pi_apply k).comp (measurable_subtypeVal.comp measurable_fst)
  exact (measurable_coe_nnreal_real.comp ha).sqrt.inv.mul
    (hev.comp (((measurable_pi_apply k).comp measurable_snd).prodMk (ha.mul measurable_const)))

/-- [INC-P001, Lemma `lem:g-restart`(b)] **Brownian scaling by proportions known in advance**: let
`Y` be `|ι|` independent standard Brownian motions (`P.map Y = 𝕎^{⊗ι}`), independent of a
σ-algebra `𝒢 ⊆ ℱ`, and `c ∈ (0, ∞)^ι` `𝒢`-measurable. Then the rescaled paths
`(Y_k(c_k r) / √c_k)_{r ≥ 0, k}` have the law `𝕎^{⊗ι}` and are independent of `𝒢`. -/
theorem scale_at_level (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ι → C(ℝ≥0, ℝ)} (hYm : Measurable Y)
    (hlaw : P.map Y = Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure)
    (hind : Indep G (MeasurableSpace.comap Y inferInstance) P)
    {c : Ω → ι → ℝ≥0} (hc : Measurable[G] c) (hc0 : ∀ ω k, c ω k ≠ 0) :
    P.map (fun ω k ↦
        (⟨fun r ↦ (√(c ω k : ℝ))⁻¹ * Y ω k (c ω k * r), by fun_prop⟩ : C(ℝ≥0, ℝ))) =
        Measure.pi (fun _ : ι ↦ TauCeti.wienerMeasure) ∧
      Indep G (MeasurableSpace.comap (fun ω k ↦
        (⟨fun r ↦ (√(c ω k : ℝ))⁻¹ * Y ω k (c ω k * r), by fun_prop⟩ : C(ℝ≥0, ℝ)))
          inferInstance) P := by
  have hV : @Measurable Ω Ω mΩ G id := measurable_id'' hG
  have hVW : @IndepFun Ω Ω (ι → C(ℝ≥0, ℝ)) mΩ G _ id Y P := by
    rw [@IndepFun_iff_Indep Ω Ω (ι → C(ℝ≥0, ℝ)) mΩ G, MeasurableSpace.comap_id]
    exact hind
  have hA : @Measurable Ω {a : ι → ℝ≥0 // ∀ k, a k ≠ 0} G _ fun ω ↦ ⟨c ω, hc0 ω⟩ :=
    @Measurable.subtype_mk Ω (ι → ℝ≥0) G _ _ _ hc _
  have hlawa : ∀ a : {a : ι → ℝ≥0 // ∀ k, a k ≠ 0}, (P.map Y).map (fun w k ↦
      (⟨fun r ↦ (√(a.val k : ℝ))⁻¹ * w k (a.val k * r), by fun_prop⟩ : C(ℝ≥0, ℝ))) =
      Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure := by
    intro a
    have hS : ∀ k, Measurable fun y : C(ℝ≥0, ℝ) ↦
        (⟨fun r ↦ (√(a.val k : ℝ))⁻¹ * y (a.val k * r), by fun_prop⟩ : C(ℝ≥0, ℝ)) := fun k ↦
      ContinuousMap.measurable_iff_eval.2 fun r ↦
        (continuous_eval_const _).measurable.const_mul _
    rw [hlaw, Measure.pi_map_pi fun k ↦ (hS k).aemeasurable]
    congr 1
    funext k
    exact TauCeti.map_scale_wienerMeasure (a.property k)
  have key := @indepFun_freeze Ω Ω (ι → C(ℝ≥0, ℝ)) {a : ι → ℝ≥0 // ∀ k, a k ≠ 0} Unit
    (ι → C(ℝ≥0, ℝ)) mΩ G _ _ _ _ P _ id Y hV hYm hVW (fun ω ↦ ⟨c ω, hc0 ω⟩) hA
    (fun _ _ ↦ ()) (fun a w k ↦
      (⟨fun r ↦ (√(a.val k : ℝ))⁻¹ * w k (a.val k * r), by fun_prop⟩ : C(ℝ≥0, ℝ)))
    measurable_const measurable_scalePaths (Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure)
    (fun a ↦ indepFun_const_left () _) hlawa
  refine ⟨key.2, ?_⟩
  have h1 := key.1
  rw [@IndepFun_iff_Indep Ω (Ω × Unit) (ι → C(ℝ≥0, ℝ)) mΩ (G.prod _),
    MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id, MeasurableSpace.comap_const,
    sup_bot_eq] at h1
  exact h1

end Incognita.P001
