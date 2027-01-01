/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Excursions
public import Incognita.P017.RequestLaw

/-! # P017, `lem:ends`: the clocks of the tied arms at the end of an excursion

The proof of the frozen statement `Incognita.Statements.P017.ends` [INC-P017, Lemma `lem:ends`],
with the plan of the paper.

* `ae_ne_of_clock_lt`, `ae_reward_ne_of_clock_lt`: the value of the rewards of an arm, when its
  clock reaches a larger level known at the time `q`, is not a number known at the time `q`, since
  the next rewards of the arm are a Brownian motion independent of the past ([INC-P017, Lemma
  `lem:fresh`]).
* `eq_excursionEnd_of_mem_component`: an arm that does not lead an excursion has the same clock and
  the same rewards at its end.

## Main statement

* `Incognita.P017.ends` [INC-P017, Lemma `lem:ends`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Fresh

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **The next rewards of an arm are not known** [INC-P017, proof of Lemma `lem:ends`(ii)], on
`[0, ∞)`: if `τ_j(q) < τ_k(q)`, then `X_j` is not `X_k(q)` when `τ_j` is `τ_k(q)`. -/
lemma ae_ne_of_clock_lt {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q) (q : ℝ≥0)
    (j k : α) :
    ∀ᵐ ω ∂Q, ω.2 q j < ω.2 q k → ∀ t, ω.2 t j = ω.2 q k → ω.1 t j ≠ ω.1 q k := by
  have := hQ.isProbabilityMeasure
  have hθ := isStoppingTime_const ((halfLineFiltration α).rightCont.nullAugment Q) q
  obtain ⟨Z, hZm, hZ, hlaw⟩ := exists_restarted_extendedArm hQ hθ
    (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
  set W : Measure (α → C(ℝ≥0, ℝ)) := Measure.pi fun _ : α ↦ TauCeti.wienerMeasure
  let g : OmegaHalfLine α → ℝ≥0 × ℝ := fun ω ↦ ((ω.2 q k - ω.2 q j).toNNReal, ω.1 q k - ω.1 q j)
  have hg : Measurable[halfLineFiltration α q] g := by
    have h1 : Measurable[halfLineFiltration α q] fun ω : OmegaHalfLine α ↦ (ω.1 q, ω.2 q) :=
      (Filtration.stronglyAdapted_natural
        (fun s ↦ (measurable_coord_halfLine α s).stronglyMeasurable) q).measurable
    exact (by fun_prop : Measurable fun x : (α → ℝ) × (α → ℝ) ↦
      ((x.2 k - x.2 j).toNNReal, x.1 k - x.1 j)).comp h1
  have hg' : Measurable g := hg.mono ((halfLineFiltration α).le q) le_rfl
  have hGZ : AEMeasurable (fun p ↦ (g p.1, Z p)) (gameLaw Q) :=
    (hg'.comp measurable_fst).aemeasurable.prodMk hZm
  -- `g` is known at the time `q`, and `Z` is independent of it
  have hprod : (Q.map g).prod W = (gameLaw Q).map fun p ↦ (g p.1, Z p) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    have hA : MeasurableSet[hθ.measurableSpace] (g ⁻¹' s) := by
      rw [IsStoppingTime.measurableSpace_const]
      exact ((halfLineFiltration α).le_rightCont q).trans (Filtration.le_nullAugment _ Q q) _
        (hg hs)
    rw [Measure.map_apply_of_aemeasurable hGZ (hs.prod ht), Measure.map_apply hg' hs,
      ← smul_eq_mul, ← smul_apply, ← hlaw _ hA, Measure.map_apply_of_aemeasurable hZm.restrict ht,
      Measure.restrict_apply' (measurable_fst (hg' hs)), Set.inter_comm]
    rfl
  have hS : MeasurableSet {x : (ℝ≥0 × ℝ) × (α → C(ℝ≥0, ℝ)) | 0 < x.1.1 → x.2 j x.1.1 ≠ x.1.2} := by
    have h1 : Measurable fun x : (ℝ≥0 × ℝ) × (α → C(ℝ≥0, ℝ)) ↦ x.2 j x.1.1 :=
      (((continuous_apply j).comp continuous_snd).eval continuous_fst.fst).measurable
    exact measurableSet_setOfPred.2 (.imp (measurableSet_setOfPred.1
      (measurableSet_lt measurable_const measurable_fst.fst))
        (measurableSet_setOfPred.1 (measurableSet_eq_fun h1 measurable_fst.snd).compl))
  have hnull : ∀ᵐ x ∂(Q.map g).prod W, 0 < x.1.1 → x.2 j x.1.1 ≠ x.1.2 := by
    refine (Measure.ae_prod_iff_ae_ae hS).2 (ae_of_all _ fun x ↦ ?_)
    rcases eq_or_lt_of_le (zero_le (a := x.1)) with h | h
    · simp [← h]
    have h1 := (TauCeti.isPreBrownianReal_eval_wienerMeasure.hasLaw_eval x.1)
    have h2 : NullSingletonClass (gaussianReal 0 x.1) := nullSingletonClass_gaussianReal h.ne'
    have h3 : ∀ᵐ y ∂TauCeti.wienerMeasure, y x.1 ≠ x.2 := by
      refine ae_of_ae_map h1.aemeasurable (p := fun z ↦ z ≠ x.2) ?_
      rw [h1.map_eq]
      simp [ae_iff]
    filter_upwards [(measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) j)
      |>.quasiMeasurePreserving.ae h3] with y hy _ using hy
  rw [hprod] at hnull
  have h4 : ∀ᵐ p ∂gameLaw Q, p.1.2 q j < p.1.2 q k → ∀ t, p.1.2 t j = p.1.2 q k →
      p.1.1 t j ≠ p.1.1 q k := by
    filter_upwards [ae_of_ae_map hGZ hnull, hZ, ae_extendedArm_clock hQ,
      Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p h1 h2 hext hp hlt t ht heq
    have hq := clock_nonneg hp.2 q j
    refine h1 (Real.toNNReal_pos.2 (sub_pos.2 hlt)) ?_
    have h5 := h2 j (p.1.2 q k - p.1.2 q j).toNNReal
    simp only [WithTop.untopD_coe] at h5
    rw [← Real.toNNReal_add hq (sub_nonneg.2 hlt.le), add_sub_cancel, ← ht, hext, hext, heq] at h5
    simpa only [g, ht] using h5
  exact (Measure.ae_ae_of_ae_prod h4).mono fun ω hω ↦ hω.exists.choose_spec

/-- **The next rewards of an arm are not known** [INC-P017, proof of Lemma `lem:ends`(ii)], for the
policies on `[0, 1]` (`ae_ne_of_clock_lt` and [INC-P017, Lemma `lem:scaling`(ii)]). -/
lemma ae_reward_ne_of_clock_lt {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (q : I) (j k : α) :
    ∀ᵐ ω ∂Q, ω.2 q j < ω.2 q k → ∀ t : I, ω.2 t j = ω.2 q k → ω.1 t j ≠ ω.1 q k := by
  obtain ⟨Q', hQ', rfl⟩ := scaling_extend Q hQ zero_lt_one
  have hc : IsClosed {p : Omega α × I | p.1.2 p.2 j = p.1.2 q k ∧ p.1.1 p.2 j = p.1.1 q k} := by
    have h := fun (f : Omega α × I → C(I, α → ℝ)) (hf : Continuous f) (g : Omega α × I → I)
      (hg : Continuous g) (l : α) ↦ (continuous_apply l).comp (hf.eval hg)
    exact (isClosed_eq (h _ continuous_fst.snd _ continuous_snd j)
      (h _ continuous_fst.snd _ continuous_const k)).inter
      (isClosed_eq (h _ continuous_fst.fst _ continuous_snd j)
        (h _ continuous_fst.fst _ continuous_const k))
  have hm : MeasurableSet {ω : Omega α | ω.2 q j < ω.2 q k → ∀ t : I, ω.2 t j = ω.2 q k →
      ω.1 t j ≠ ω.1 q k} := by
    have h1 : {ω : Omega α | ω.2 q j < ω.2 q k → ∀ t : I, ω.2 t j = ω.2 q k → ω.1 t j ≠ ω.1 q k} =
        {ω | ω.2 q j < ω.2 q k}ᶜ ∪ (Prod.fst '' {p : Omega α × I | p.1.2 p.2 j = p.1.2 q k ∧
          p.1.1 p.2 j = p.1.1 q k})ᶜ := by
      ext ω
      simp [imp_iff_not_or]
    rw [h1]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.compl.union
      (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl
  refine (ae_map_iff (continuous_rescaleMap _ _).measurable.aemeasurable hm).2 ?_
  filter_upwards [ae_ne_of_clock_lt hQ' (unitToHalfLine 1 q) j k] with ω hω hlt t ht
  simp only [rescaleMap, NNReal.coe_one, Real.sqrt_one, inv_one, one_smul] at hlt ht ⊢
  exact hω hlt _ ht

end Fresh

section Excursions

variable {α : Type*} [Fintype α] {ρ : Measure (α → ℝ)} {ω : Omega α} {u v : I}

/-- The times of an excursion after `u` are those before its end. -/
lemma mem_component_of_lt_excursionEnd (hu : u ∈ oneLeaderTimes ρ ω) (huv : u ≤ v)
    (hv : v < excursionEnd ρ ω u) : v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u := by
  obtain ⟨w, hw, hvw⟩ := lt_sSup_iff.1 hv
  exact isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hu) hw
    ⟨huv, hvw.le⟩

/-- A clock and the rewards of its arm that are constant on an excursion have the same values at the
end of the excursion. -/
lemma eq_excursionEnd_of_mem_component (hu : u ∈ oneLeaderTimes ρ ω) {k : α}
    (h : ∀ v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u,
      ∀ v' ∈ connectedComponentIn (oneLeaderTimes ρ ω) u, ω.2 v k = ω.2 v' k ∧ ω.1 v k = ω.1 v' k)
    (hv : v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u) :
    ω.2 (excursionEnd ρ ω u) k = ω.2 v k ∧ ω.1 (excursionEnd ρ ω u) k = ω.1 v k := by
  have hc : IsClosed {t : I | ω.2 t k = ω.2 v k ∧ ω.1 t k = ω.1 v k} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  exact closure_minimal (fun t ht ↦ h t ht v hv) hc (excursionEnd_mem_closure hu)

/-- The times with one leader are dense when they have measure `1`. -/
lemma dense_oneLeaderTimes (hO : IsOpen (oneLeaderTimes ρ ω))
    (h1 : volume (oneLeaderTimes ρ ω) = 1) : Dense (oneLeaderTimes ρ ω) := by
  have := isOpenPosMeasure_volume_unitInterval
  exact Measure.dense_of_ae ((prob_compl_eq_zero_iff hO.measurableSet).2 h1)

end Excursions

/-- [INC-P017, Lemma `lem:ends`] **The clocks of the tied arms at the end of an excursion**: the
frozen statement `Incognita.Statements.P017.ends`. -/
theorem ends
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ ω ∂Q,
      (∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1) ∧
      ∀ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω, ∀ j,
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState u ω) = {j} →
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 →
        ∀ k ∈ Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω), k ≠ j →
          ω.2 (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) j ≠
            ω.2 (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) k := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have hρe := hρ.isExchangeablePrior
  filter_upwards [hW.ae_mem, ae_clock_pos hQ, excursions hQ hρ,
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦
      ae_reward_ne_of_clock_lt hW (TopologicalSpace.denseSeq I n) j k]
    with ω hω hpos ⟨⟨hO, hvol⟩, hexc⟩ hne
  replace hω := hω.2
  have hdense := dense_oneLeaderTimes hO hvol
  refine ⟨?_, fun u hu j hj hβ k hk hkj heq ↦ ?_⟩
  · -- otherwise there is one excursion, and a clock that does not move on it
    by_contra! h
    have hend : ∀ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u = 1 := fun u hu ↦
      le_antisymm unitInterval.le_one' (h u hu)
    obtain ⟨u, hu⟩ := hdense.nonempty
    obtain ⟨j, -, hconst, -⟩ := hexc u hu
    obtain ⟨k, hk⟩ := exists_ne j
    have hmem : ∀ v ∈ oneLeaderTimes ρ ω, v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u := by
      intro v hv
      rcases le_total u v with huv | huv
      · exact mem_component_of_lt_excursionEnd hu huv (hend u hu ▸ hv.2.1)
      · rw [← connectedComponentIn_eq
          (mem_component_of_lt_excursionEnd hv huv (hend v hv ▸ hu.2.1))]
        exact mem_connectedComponentIn hv
    have hc : ∀ t, ω.2 t k = ω.2 u k := fun t ↦ congrFun
      (Continuous.ext_on hdense (f := fun t ↦ ω.2 t k) (g := fun _ ↦ ω.2 u k) (by fun_prop)
        continuous_const fun v hv ↦ (hconst k hk v (hmem v hv) u (mem_connectedComponentIn hu)).1) t
    have h1 := hpos 1 one_pos k
    rw [hc, ← hc 0, hω.2.1] at h1
    exact lt_irrefl _ h1
  · obtain ⟨j', hlead, hconst, hlast⟩ := hexc u hu
    obtain rfl : j' = j :=
      Set.singleton_injective ((hlead u (mem_connectedComponentIn hu)).symm.trans hj)
    obtain ⟨hst, -, hjβ⟩ := hlast hβ
    set β := excursionEnd ρ ω u
    -- a time `q` of the excursion in a countable dense set
    obtain ⟨a, b, hab, hab'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hu.1⟩ ⟨1, hu.2.1⟩).1
      (hO.mem_nhds hu)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open isOpen_Ioo ⟨u, hab⟩
    replace hn := isPreconnected_Ioo.subset_connectedComponentIn hab hab' hn
    set q := TopologicalSpace.denseSeq I n
    have hqβ : q < β := (le_sSup hn).lt_of_ne fun h ↦
      excursionEnd_notMem hO (h ▸ connectedComponentIn_subset _ _ hn)
    have hk' := fun l (hl : l ≠ j') ↦ eq_excursionEnd_of_mem_component hu (hconst l hl) hn
    -- the arm `j'` is the only one pulled from `q` to `β`
    have hlt : ω.2 q j' < ω.2 β j' := by
      have h1 := hω.2.2 q
      have h2 := hω.2.2 β
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j')] at h1 h2
      rw [Finset.sum_congr rfl fun l hl ↦ (hk' l (Finset.ne_of_mem_erase hl)).1] at h2
      have h3 : (q : ℝ) < β := hqβ
      linarith
    have hβ0 : 0 < β := hu.1.trans_le (le_excursionEnd hu)
    have htie := le_antisymm ((mem_leaders_pathState hω).1 hk j')
      ((mem_leaders_pathState hω).1 hjβ k)
    have hrew := (informative hρe hρ.nondegenerate ⟨unitInterval.coe_pos.2 hβ0, β.property.2⟩ hst
      hkj.symm htie).1 heq
    simp only [pathState, heq, sub_left_inj] at hrew
    refine hne n j' k ?_ β ?_ ?_
    · rw [← (hk' k hkj).1, ← heq]; exact hlt
    · rw [heq, (hk' k hkj).1]
    · rw [hrew, (hk' k hkj).2]

end Incognita.P017
