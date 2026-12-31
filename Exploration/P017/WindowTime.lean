/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowClock
public import Exploration.P017.WindowExit
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Process.HittingTime

/-! # The exit time of a window, and the clocks up to this time

For a closed set `𝒦'` of states, `κ = t ∧ inf {v ≥ u : st(v) ∉ 𝒦'}` [INC-P017, Lemma `lem:window`]:

* `measurableSet_hittingBtwn_lt`: `{κ < v} ∈ 𝒥_v`, by the continuity of the state;
* `pathState_mem_of_le_hittingBtwn`, `exists_pathState_mem_closeStates`: the state is in `𝒦'` on
  `(u, κ]`, and just after `κ` it is at distance at most `2 η` from `𝒦`;
* `exists_window_measure`: the measure `1_F 1{u < v ≤ κ} dτ_k(v) dR` on the pairs of a path and a
  time, for Fubini's theorem.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-- The state is continuous in time on `(0, 1]`. -/
lemma continuousAt_pathState (ω : Omega α) {v : I} (hv : 0 < v) :
    ContinuousAt (fun v ↦ pathState v ω) v := by
  have hv' : (v : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hv).ne'
  unfold pathState empiricalMean
  fun_prop (disch := exact hv')

section Hitting

variable {u t : I} {G : Set ((α → ℝ) × (α → ℝ))}

/-- The exit time `κ` of a closed set of states satisfies `{κ < v} ∈ 𝒥_v` for `v ≤ t`. -/
lemma measurableSet_hittingBtwn_lt (hG : IsClosed G) (hu : 0 < u) {v : I} (hv : v ≤ t) :
    MeasurableSet[invariantFiltration α v] {ω | hittingBtwn pathState Gᶜ u t ω < v} := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense I
  have h : {ω : Omega α | hittingBtwn pathState Gᶜ u t ω < v} =
      ⋃ j ∈ D ∩ Set.Ico u v, pathState j ⁻¹' Gᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, hittingBtwn_lt_iff v hv, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨j, hj, hjG⟩ ↦ ?_, fun ⟨j, hj, hjG⟩ ↦ ⟨j, hj.2, hjG⟩⟩
    have h1 : ∀ᶠ x in 𝓝[>] j, pathState x ω ∈ Gᶜ :=
      ((continuousAt_pathState ω (hu.trans_le hj.1)).eventually
        (hG.isOpen_compl.mem_nhds hjG)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hbG⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hj.2).1 h1
    obtain ⟨x, hxD, hx⟩ := hDd.exists_mem_open (isOpen_Ioo (a := j) (b := min b v))
      (Set.nonempty_Ioo.2 (lt_min hb hj.2))
    exact ⟨x, ⟨hxD, hj.1.trans hx.1.le, hx.2.trans_le (min_le_right _ _)⟩,
      hbG ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩⟩
  rw [h]
  exact @MeasurableSet.biUnion _ _ (invariantFiltration α v) _ _ (hD.mono Set.inter_subset_left)
    fun j hj ↦ (invariantFiltration α).mono hj.2.2.le _
      (measurable_pathState_invariantFiltration j hG.isOpen_compl.measurableSet)

/-- The state is in the closed set `G` on `(u, κ]`. -/
lemma pathState_mem_of_le_hittingBtwn (hG : IsClosed G) {ω : Omega α} {v : I}
    (hv : v ∈ Set.Ioc u (hittingBtwn pathState Gᶜ u t ω)) : pathState v ω ∈ G := by
  have h1 : Tendsto (fun x ↦ pathState x ω) (𝓝[<] v) (𝓝 (pathState v ω)) :=
    (continuousAt_pathState ω (unitInterval.nonneg'.trans_lt hv.1)).tendsto.mono_left
      nhdsWithin_le_nhds
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨u, hv.1⟩
  refine hG.mem_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hv.1] with x hx
  exact not_not.1 (notMem_of_lt_hittingBtwn (hx.2.trans_le hv.2) hx.1.le)

/-- Just after the exit time `κ` of the states close to `𝒦`, the state is at distance at most `2 η`
from `𝒦`. -/
lemma exists_pathState_mem_closeStates {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η m : ℝ}
    (h𝒦 : 𝒦 ⊆ stateSpace α) (hη : 0 < η) (hm0 : 0 < m) (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k)
    (hG : IsClosed (closeStates 𝒦 η)) {ω : Omega α} (hω : ω.2 ∈ allocations α) (hu : 0 < u)
    (hut : u ≤ t) (hωu : pathState u ω ∈ 𝒦) :
    let κ := hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω
    κ < t → ∃ b > κ, ∀ v ∈ Set.Ioc κ b, pathState v ω ∈ closeStates 𝒦 (2 * η) := by
  intro κ hκt
  have huκ : u ≤ κ := le_hittingBtwn hut ω
  have hκG : pathState κ ω ∈ closeStates 𝒦 η := by
    rcases huκ.eq_or_lt with h | h
    · rw [← h]; exact subset_closeStates h𝒦 hη.le hωu
    · exact pathState_mem_of_le_hittingBtwn hG ⟨h, le_rfl⟩
  have hc : ContinuousAt (fun v ↦ stateDist (pathState v ω) (pathState κ ω)) κ := by
    have h1 := continuousAt_pathState ω (hu.trans_le huκ)
    have h2 : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ stateDist s (pathState κ ω) := by
      unfold stateDist; fun_prop
    exact h2.continuousAt.comp h1
  have h0 : stateDist (pathState κ ω) (pathState κ ω) < η := by simpa [stateDist] using hη
  have h1 := (hc.eventually_lt_const h0).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi κ))
  obtain ⟨b', hb', hbG⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hκt).1 h1
  obtain ⟨b, hb, hbb⟩ := exists_between (show κ < b' from hb')
  refine ⟨b, hb, fun v hv ↦ ?_⟩
  obtain ⟨-, s', hs', hd⟩ := hκG
  have h2 : stateDist (pathState v ω) (pathState κ ω) < η :=
    hbG ⟨hv.1, hv.2.trans_lt hbb⟩
  refine ⟨pathState_mem_stateSpace (hu.trans_le (huκ.trans hv.1.le)) hω fun k ↦ ?_, s', hs', ?_⟩
  · have h3 : m + η ≤ ω.2 u k := hm _ hωu k
    linarith [hω.1 k (huκ.trans hv.1.le)]
  · rw [stateDist_eq_dist] at h2 hd ⊢
    linarith [dist_triangle (WithLp.toLp 2 (WithLp.toLp 2 (pathState v ω).1,
      WithLp.toLp 2 (pathState v ω).2) : WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α))
      (WithLp.toLp 2 (WithLp.toLp 2 (pathState κ ω).1, WithLp.toLp 2 (pathState κ ω).2))
      (WithLp.toLp 2 (WithLp.toLp 2 s'.1, WithLp.toLp 2 s'.2))]

end Hitting

/-- **The clock of an arm up to a random time**: for a limit policy `R`, an event `F` and a random
time `κ ≥ u`, the measure `1_F 1{u < v ≤ κ} dτ_k(v) dR` on the pairs `(ω, v)`. -/
lemma exists_window_measure [DecidableEq α] {R : Measure (Omega α)} (hR : IsLimitPolicy α R)
    {F : Set (Omega α)} (hF : MeasurableSet F) {κ : Omega α → I} (hκ : Measurable κ) (u : I)
    (k : α) :
    ∃ ν : Measure (Omega α × I), IsFiniteMeasure ν ∧
      (∀ᵐ p ∂ν, p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1)) ∧
      (∀ f : Omega α × I → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
        ∫⁻ ω in F, ∫⁻ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R) ∧
      ∀ f : Omega α × I → ℝ, Integrable f ν →
        Integrable (fun ω ↦ ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k) (R.restrict F) ∧
        ∫ p, f p ∂ν = ∫ ω in F, ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R := by
  classical
  have := hR.isProbabilityMeasure
  set S : Set (Omega α) := {ω | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} with hS
  have hSm : MeasurableSet S := measurableSet_setOf_mem_allocations α
  have hae : ∀ᵐ ω ∂R.restrict F, ω ∈ S := ae_restrict_of_ae hR.ae_mem
  let N : Omega α → Measure I := fun ω ↦
    if ω ∈ S then (clockMeasure ω.2 k).restrict (Set.Ioc u (κ ω)) else 0
  have hN : ∀ ω ∈ S, N ω = (clockMeasure ω.2 k).restrict (Set.Ioc u (κ ω)) := fun ω h ↦
    ite_eq_left h
  have hN1 : ∀ ω, N ω Set.univ ≤ 1 := fun ω ↦ by
    by_cases h : ω ∈ S
    · rw [hN ω h]
      exact (Measure.restrict_apply_le _ _).trans ((clockMeasure_le_volume h.2 k _).trans_eq
        measure_univ)
    · simp [N, h]
  have hNf : ∀ ω, IsFiniteMeasure (N ω) := fun ω ↦ ⟨(hN1 ω).trans_lt ENNReal.one_lt_top⟩
  have hNb : ∀ b, Measurable fun ω ↦ N ω (Set.Iic b) := fun b ↦ by
    have h1 : (fun ω ↦ N ω (Set.Iic b)) = S.indicator fun ω ↦
        ENNReal.ofReal (ω.2 (min (κ ω) b) k - ω.2 u k) := by
      funext ω
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h, hN ω h, Measure.restrict_apply measurableSet_Iic,
          Set.inter_comm, Set.Ioc_inter_Iic, clockMeasure_Ioc (h.2.1 k)]
      · simp [N, h]
    have h2 : Measurable fun p : Omega α × I ↦ p.1.2 p.2 k :=
      Continuous.measurable (by fun_prop)
    have h3 : Measurable fun ω : Omega α ↦ ω.2 u k := Continuous.measurable (by fun_prop)
    rw [h1]
    exact (((h2.comp (measurable_id.prodMk (hκ.min measurable_const))).sub
      h3).ennreal_ofReal).indicator hSm
  have hNm : Measurable N := Measurable.measure_of_isPiSystem (S := Set.range Set.Iic)
    ((BorelSpace.measurable_eq (α := I)).trans (borel_eq_generateFrom_Iic I)) isPiSystem_Iic
    (by rintro _ ⟨b, rfl⟩; exact hNb b) (by
      rw [← Set.Iic_top]; exact hNb ⊤)
  let 𝒩 : Kernel (Omega α) I := ⟨N, hNm⟩
  have : IsFiniteKernel 𝒩 := ⟨1, ENNReal.one_lt_top, hN1⟩
  refine ⟨(R.restrict F) ⊗ₘ 𝒩, inferInstance, ?_, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have h1 : ∀ᵐ p ∂((R.restrict F) ⊗ₘ 𝒩), p.1 ∈ F ∩ S ∧ p.2 ∈ Set.Ioc u (κ p.1) := by
      refine (Measure.ae_compProd_iff ((measurable_fst (hF.inter hSm)).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (hκ.comp measurable_fst))))).2 ?_
      filter_upwards [hae, ae_restrict_mem hF] with ω h1 h2
      change ∀ᵐ v ∂N ω, _
      rw [hN ω h1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact ⟨⟨h2, h1⟩, hv⟩
    exact h1.mono fun p hp ↦ ⟨hp.1.1, hp.1.2.2, hp.2⟩
  · rw [Measure.lintegral_compProd hf]
    refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
    change ∫⁻ v, f (ω, v) ∂N ω = _
    rw [hN ω hω]
  · have h1 : ∀ᵐ ω ∂R.restrict F, ∫ v, f (ω, v) ∂𝒩 ω =
        ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k := hae.mono fun ω hω ↦ by
      change ∫ v, f (ω, v) ∂N ω = _
      rw [hN ω hω]
    refine ⟨hf.integral_compProd'.congr h1, ?_⟩
    rw [Measure.integral_compProd hf]
    exact integral_congr_ae h1

end Incognita.Exploration.P017
