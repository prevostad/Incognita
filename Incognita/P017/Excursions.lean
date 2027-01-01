/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Follow
public import Incognita.P017.FreshArms
public import Incognita.P017.OneLeader
public import Incognita.P017.ScalingExtend
public import Incognita.StochasticBandits.TieWindowsChecks
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # P017, `lem:excursions`: the structure of the excursions

The proof of the frozen statement `Incognita.Statements.P017.excursions` [INC-P017, Lemma
`lem:excursions`], with the plan of the paper.

* `ae_reward_eq_of_clock_eq`: the rewards of an arm are constant when its clock is. The paper uses
  that the clock is the bracket of the rewards; here the policy is extended to `[0, ∞)`
  ([INC-P017, Lemma `lem:scaling`(ii)]), where the rewards are a path read at the clock.
* `ae_ae_deriv_clock_eq_zero`: almost surely, at almost every time at which `j` is the only leader,
  the clocks of the other arms have derivative `0` ([INC-P017, Lemma `lem:follow`]).
* `isOpen_leaders_eq`, `leaders_eq_of_mem_component`, `excursionEnd_notMem`,
  `mem_leaders_excursionEnd`: the topology of the excursions of one path.

## Main statement

* `Incognita.P017.excursions` [INC-P017, Lemma `lem:excursions`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Clocks

variable {α : Type*} [Fintype α]

/-- A clock whose derivative is `0` at almost every time of `[v, v']` is constant on `[v, v']`. -/
lemma clock_eq_of_ae_deriv_eq_zero {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) (k : α) {v v' : I}
    (hv : v ≤ v') (h : ∀ᵐ t : I, t ∈ Set.Icc v v' →
      deriv (Set.IccExtend zero_le_one fun r : I ↦ τ r k) (t : ℝ) = 0) : τ v k = τ v' k := by
  have h1 : LipschitzWith 1 fun r : I ↦ τ r k := LipschitzWith.of_le_add fun x y ↦ by
    rcases le_total x y with hxy | hxy
    · exact (hτ.1 k hxy).trans (le_add_of_nonneg_right dist_nonneg)
    · have h2 := (Incognita.P001.sub_mem_Icc_of_mem_allocations hτ hxy k).2
      have h3 : dist x y = (x : ℝ) - y := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy))]
      linarith
  have h2 : LipschitzWith 1 (Set.IccExtend zero_le_one fun r : I ↦ τ r k) := by
    simpa using! h1.comp (LipschitzWith.projIcc (zero_le_one' ℝ))
  have h3 := (h2.lipschitzOnWith (s := Set.uIcc (v : ℝ) v')).absolutelyContinuousOnInterval
    |>.integral_deriv_eq_sub
  have h4 : ∀ᵐ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (v : ℝ) v' →
      deriv (Set.IccExtend zero_le_one fun r : I ↦ τ r k) x = 0 := by
    rw [← ae_restrict_iff' measurableSet_Icc,
      ← unitInterval.measurePreserving_subtypeVal.map_eq]
    exact (MeasurableEmbedding.subtypeVal measurableSet_Icc).ae_map_iff.2 h
  rw [intervalIntegral.integral_zero_ae (h4.mono fun x hx hxv ↦ by
    rw [Set.uIoc_of_le (Subtype.coe_le_coe.2 hv)] at hxv
    exact hx ⟨v.property.1.trans hxv.1.le, hxv.2.trans v'.property.2⟩ ⟨hxv.1.le, hxv.2⟩),
    Set.IccExtend_val, Set.IccExtend_val] at h3
  linarith

variable (α) in
omit [Fintype α] in
/-- The paths whose rewards are constant when the clocks are form a measurable set. -/
lemma measurableSet_reward_eq_of_clock_eq [Finite α] : MeasurableSet {ω : Omega α |
    ∀ k, ∀ s t : I, ω.2 s k = ω.2 t k → ω.1 s k = ω.1 t k} := by
  have := Fintype.ofFinite α
  have h2 : {ω : Omega α | ∀ k, ∀ s t : I, ω.2 s k = ω.2 t k → ω.1 s k = ω.1 t k} =
      ⋂ k, ⋂ n : ℕ, (Prod.fst '' {p : Omega α × (I × I) | p.1.2 p.2.1 k = p.1.2 p.2.2 k ∧
        1 / ((n : ℝ) + 1) ≤ |p.1.1 p.2.1 k - p.1.1 p.2.2 k|})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_image, not_exists,
      not_and]
    refine ⟨?_, fun h k s t hst ↦ ?_⟩
    · rintro h k n ⟨ω', s, t⟩ ⟨h3, h4⟩ rfl
      rw [h k s t h3, sub_self, abs_zero] at h4
      exact absurd h4 (not_le.2 (by positivity))
    · by_contra h3
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 h3))
      exact h k n (ω, s, t) ⟨hst, hn.le⟩ rfl
  rw [h2]
  refine .iInter fun k ↦ .iInter fun n ↦ (isClosedMap_fst_of_compactSpace _ ?_).measurableSet.compl
  have hc : ∀ f : Omega α × (I × I) → C(I, α → ℝ), Continuous f → ∀ g : Omega α × (I × I) → I,
      Continuous g → Continuous fun p ↦ f p (g p) k := fun f hf g hg ↦
    (continuous_apply k).comp (hf.eval hg)
  have h3 := hc _ continuous_fst.snd _ continuous_snd.fst
  have h4 := hc _ continuous_fst.snd _ continuous_snd.snd
  have h5 := hc _ continuous_fst.fst _ continuous_snd.fst
  have h6 := hc _ continuous_fst.fst _ continuous_snd.snd
  exact (isClosed_eq h3 h4).inter (isClosed_le continuous_const (h5.sub h6).abs)

variable [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}

/-- **The rewards of an arm are constant when its clock is** [INC-P017, proof of Lemma
`lem:excursions`(ii)]. -/
lemma ae_reward_eq_of_clock_eq (hQ : IsLimitPolicy α Q) :
    ∀ᵐ ω ∂Q, ∀ k, ∀ s t : I, ω.2 s k = ω.2 t k → ω.1 s k = ω.1 t k := by
  obtain ⟨Q', hQ', rfl⟩ := scaling_extend Q hQ zero_lt_one
  have h1 : ∀ᵐ ω ∂Q', ∀ k, ∀ s t, ω.2 s k = ω.2 t k → ω.1 s k = ω.1 t k := by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_exists_comp_clock hQ')] with ω hω k s t h
    obtain ⟨β, y, hy⟩ := hω.exists
    exact (hy k s).trans ((congrArg (fun x : ℝ ↦ y k x.toNNReal) h).trans (hy k t).symm)
  refine (ae_map_iff (continuous_rescaleMap _ _).measurable.aemeasurable
    (measurableSet_reward_eq_of_clock_eq α)).2 ?_
  filter_upwards [h1] with ω hω k s t h
  simp only [rescaleMap, NNReal.coe_one, Real.sqrt_one, inv_one, one_smul] at h ⊢
  exact hω k _ _ h

/-- Under Assumption `ass:good`, almost surely, at almost every time at which the arm `j` is the
only leader, the clocks of the other arms have derivative `0` [INC-P017, Lemma `lem:follow`]. -/
lemma ae_ae_deriv_clock_eq_zero (hQ : IsGoodPolicy α Q) {ρ : Measure (α → ℝ)}
    (hρ : IsLeastFavourableLimit α ρ) :
    ∀ᵐ ω ∂Q, ∀ᵐ t : I, ∀ j, leaders ρ (pathState t ω) = {j} → ∀ k, k ≠ j →
      deriv (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) (t : ℝ) = 0 := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have := hQ.isInvariantPolicy.isLimitPolicy.isProbabilityMeasure
  have hm : MeasurableSet {p : I × Omega α | ∀ j, leaders ρ (pathState p.1 p.2) = {j} →
      ∀ k, k ≠ j → deriv (Set.IccExtend zero_le_one fun r : I ↦ p.2.2 r k) (p.1 : ℝ) = 0} := by
    refine measurableSet_setOfPred.2 (.forall fun j ↦ .imp (measurableSet_setOfPred.1
      ((measurable_pathState_joint.comp measurable_swap)
        (measurableSet_leaders_eq (ρ := ρ) {j}))) (.forall fun k ↦ .forall fun _ ↦ ?_))
    refine measurableSet_setOfPred.1 ?_
    have hc : Continuous (Function.uncurry fun (ω : Omega α) (x : ℝ) ↦
        Set.IccExtend zero_le_one (fun r : I ↦ ω.2 r k) x) := by
      simp only [Set.IccExtend, Function.comp_apply]
      fun_prop
    exact measurableSet_eq_fun ((measurable_deriv_with_param hc).comp
      (measurable_snd.prodMk (measurable_subtypeVal.comp measurable_fst))) measurable_const
  refine (Measure.ae_ae_comm hm).1 ?_
  filter_upwards [follow hQ hρ] with t ht
  filter_upwards [ht] with ω ⟨d, hd, hd0⟩ j hj k hk
  rw [(hd k).deriv, hd0 k (by simpa [hj] using hk)]

/-- Under Assumption `ass:good`, almost surely the path has one leader at almost every time
[INC-P017, Lemma `lem:oneleader`]. -/
lemma ae_volume_oneLeaderTimes (hQ : IsGoodPolicy α Q) {ρ : Measure (α → ℝ)}
    (hρ : IsLeastFavourableLimit α ρ) : ∀ᵐ ω ∂Q, volume (oneLeaderTimes ρ ω) = 1 := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have := hQ.isInvariantPolicy.isLimitPolicy.isProbabilityMeasure
  have hm : MeasurableSet {p : I × Omega α | ∃ k, leaders ρ (pathState p.1 p.2) = {k}} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun k ↦ (measurable_pathState_joint.comp measurable_swap)
      (measurableSet_leaders_eq (ρ := ρ) {k})
  have h01 : ∀ x : I, ∀ᵐ u : I, u ≠ x := fun x ↦ by simp [ae_iff]
  filter_upwards [(Measure.ae_ae_comm hm).1 (one_leader hQ hρ)] with ω hω
  rw [← measure_univ (μ := (volume : Measure I))]
  refine measure_congr (eventuallyEqSet_univ.2 ?_)
  filter_upwards [hω, h01 0, h01 1] with u h1 h2 h3
  exact ⟨unitInterval.pos_iff_ne_zero.2 h2, unitInterval.lt_one_iff_ne_one.2 h3, h1⟩

end Clocks

section Path

variable {α : Type*} [Fintype α] {ρ : Measure (α → ℝ)} {ω : Omega α} {u v : I} {j : α}

/-- The leaders at the time `u` maximise the posterior means for the prior `ρ_u`. -/
lemma mem_leaders_pathState (hω : ω.2 ∈ allocations α) :
    j ∈ leaders ρ (pathState u ω) ↔
      ∀ k, postMean ρ u (pathState u ω) k ≤ postMean ρ u (pathState u ω) j := by
  have h : ∑ i, (pathState u ω).2 i = u := hω.2.2 u
  simp only [leaders, Set.mem_ofPred_eq, h]

/-- The arm `j` is the only leader when its posterior mean is larger than the other ones. -/
lemma leaders_pathState_eq_singleton (hω : ω.2 ∈ allocations α) :
    leaders ρ (pathState u ω) = {j} ↔
      ∀ k, k ≠ j → postMean ρ u (pathState u ω) k < postMean ρ u (pathState u ω) j := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk ↦ ?_⟩⟩
  · have hj := (mem_leaders_pathState hω).1 (h ▸ rfl : j ∈ leaders ρ (pathState u ω))
    refine (hj k).lt_of_ne fun h1 ↦ hk ?_
    have h2 : k ∈ leaders ρ (pathState u ω) :=
      (mem_leaders_pathState hω).2 fun l ↦ (hj l).trans h1.ge
    rwa [h] at h2
  · refine (mem_leaders_pathState hω).2 fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hk
    exacts [le_rfl, (h k hk).le]
  · by_contra hkj
    exact (h k hkj).not_ge ((mem_leaders_pathState hω).1 hk j)

/-- The end of an excursion is not in the set `𝒪` of the times with one leader, when this set is
open. -/
lemma excursionEnd_notMem (hO : IsOpen (oneLeaderTimes ρ ω)) :
    excursionEnd ρ ω u ∉ oneLeaderTimes ρ ω := by
  intro hβ
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hβ.1⟩ ⟨1, hβ.2.1⟩).1
    (hO.mem_nhds hβ)
  obtain ⟨c, hc, hac⟩ := lt_sSup_iff.1 ha
  have hcβ : c ≤ excursionEnd ρ ω u := le_sSup hc
  obtain ⟨d, hd, hdb⟩ := exists_between hb
  have h1 : d ∈ connectedComponentIn (oneLeaderTimes ρ ω) c :=
    isPreconnected_Ioo.subset_connectedComponentIn ⟨hac, hcβ.trans_lt hb⟩ hab
      ⟨ha.trans hd, hdb⟩
  rw [← connectedComponentIn_eq hc] at h1
  exact hd.not_ge (le_sSup h1)

/-- The end of an excursion is in its closure. -/
lemma excursionEnd_mem_closure (hu : u ∈ oneLeaderTimes ρ ω) :
    excursionEnd ρ ω u ∈ closure (connectedComponentIn (oneLeaderTimes ρ ω) u) :=
  csSup_mem_closure ⟨u, mem_connectedComponentIn hu⟩ (OrderTop.bddAbove _)

variable [Nontrivial α] [IsFiniteMeasure ρ]

/-- The posterior means are continuous along a path, at the positive times, when all the clocks are
positive. -/
lemma continuousAt_postMean_pathState (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (hu : 0 < u) (k : α) :
    ContinuousAt (fun v : I ↦ postMean ρ v (pathState v ω) k) u :=
  ContinuousAt.comp (g := fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ postMean ρ x.1 x.2 k)
    (f := fun v : I ↦ ((v : ℝ), pathState v ω))
    (gauss_smooth hρ ⟨unitInterval.coe_pos.2 hu, u.property.2⟩
      (pathState_mem_stateSpace hu hω (hpos u hu)) k).1.1.continuousAt
    (continuous_subtypeVal.continuousAt.prodMk (continuousAt_pathState ω hu))

/-- The times of `(0, 1)` at which `j` is the only leader form an open set. -/
lemma isOpen_leaders_eq (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (j : α) :
    IsOpen {u : I | 0 < u ∧ u < 1 ∧ leaders ρ (pathState u ω) = {j}} := by
  refine isOpen_iff_mem_nhds.2 fun u ⟨h0, h1, h2⟩ ↦ ?_
  have h3 : ∀ᶠ v : I in 𝓝 u, ∀ k, k ≠ j →
      postMean ρ v (pathState v ω) k < postMean ρ v (pathState v ω) j :=
    eventually_all.2 fun k ↦ by
      by_cases hk : k = j
      · exact .of_forall fun v h ↦ absurd hk h
      · exact ((continuousAt_postMean_pathState hρ hω hpos h0 k).eventually_lt
          (continuousAt_postMean_pathState hρ hω hpos h0 j)
          ((leaders_pathState_eq_singleton hω).1 h2 k hk)).mono fun v h _ ↦ h
  filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1, h3] with v h4 h5 h6
  exact ⟨h4, h5, (leaders_pathState_eq_singleton hω).2 h6⟩

/-- The set `𝒪` of the times with one leader is open. -/
lemma isOpen_oneLeaderTimes (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) : IsOpen (oneLeaderTimes ρ ω) := by
  have h : oneLeaderTimes ρ ω =
      ⋃ j, {u : I | 0 < u ∧ u < 1 ∧ leaders ρ (pathState u ω) = {j}} := by
    ext u; simp [oneLeaderTimes]
  rw [h]
  exact isOpen_iUnion (isOpen_leaders_eq hρ hω hpos)

/-- **The leader is constant on an excursion** [INC-P017, Lemma `lem:excursions`(ii)]. -/
lemma leaders_eq_of_mem_component (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (hu : u ∈ oneLeaderTimes ρ ω)
    (hj : leaders ρ (pathState u ω) = {j})
    (hv : v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u) :
    leaders ρ (pathState v ω) = {j} := by
  set U : α → Set I := fun k ↦ {u : I | 0 < u ∧ u < 1 ∧ leaders ρ (pathState u ω) = {k}}
  have hU := isOpen_leaders_eq (ρ := ρ) hρ hω hpos
  have h := isPreconnected_connectedComponentIn.subset_left_of_subset_union (u := U j)
    (v := ⋃ k ∈ {k | k ≠ j}, U k) (hU j) (isOpen_biUnion fun k _ ↦ hU k)
    (Set.disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx'
      exact hk (Set.singleton_injective (hxk.2.2.symm.trans hx.2.2)))
    (fun x hx ↦ by
      obtain ⟨h0, h1, k, hk⟩ := connectedComponentIn_subset _ _ hx
      by_cases hkj : k = j
      · exact .inl ⟨h0, h1, hkj ▸ hk⟩
      · exact .inr (Set.mem_biUnion (Set.mem_ofPred_eq ▸ hkj) ⟨h0, h1, hk⟩))
    ⟨u, mem_connectedComponentIn hu, hu.1, hu.2.1, hj⟩
  exact (h hv).2.2

/-- The leader of an excursion is a leader at its end [INC-P017, Lemma `lem:excursions`(iii)]. -/
lemma mem_leaders_excursionEnd (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (hu : u ∈ oneLeaderTimes ρ ω)
    (hj : leaders ρ (pathState u ω) = {j}) :
    j ∈ leaders ρ (pathState (excursionEnd ρ ω u) ω) := by
  have hβ : 0 < excursionEnd ρ ω u := hu.1.trans_le (le_excursionEnd hu)
  have := mem_closure_iff_nhdsWithin_neBot.1 (excursionEnd_mem_closure hu)
  refine (mem_leaders_pathState hω).2 fun k ↦ le_of_tendsto_of_tendsto
    (b := 𝓝[connectedComponentIn (oneLeaderTimes ρ ω) u] excursionEnd ρ ω u)
    ((continuousAt_postMean_pathState hρ hω hpos hβ k).tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_postMean_pathState hρ hω hpos hβ j).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have h1 := leaders_eq_of_mem_component hρ hω hpos hu hj hv
  exact (mem_leaders_pathState hω).1 (h1 ▸ rfl : j ∈ leaders ρ (pathState v ω)) k

end Path

/-- [INC-P017, Lemma `lem:excursions`] **The structure of the excursions**: the frozen statement
`Incognita.Statements.P017.excursions`. -/
theorem excursions
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ ω ∂Q,
      (IsOpen (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) ∧
        MeasureTheory.volume (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) = 1) ∧
      ∀ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω, ∃ j,
        (∀ v ∈ connectedComponentIn
            (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
          Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState v ω) = {j}) ∧
        (∀ k, k ≠ j →
          ∀ v ∈ connectedComponentIn
              (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
          ∀ v' ∈ connectedComponentIn
              (Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω) u,
            ω.2 v k = ω.2 v' k ∧ ω.1 v k = ω.1 v' k) ∧
        (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 →
          Incognita.StochasticBandits.LimitGame.pathState
              (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω ∈
            Incognita.StochasticBandits.LimitGame.stateSpace α ∧
          (Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω)).Nontrivial ∧
          j ∈ Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω)) := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have hρe := hρ.isExchangeablePrior
  filter_upwards [hW.ae_mem, ae_clock_pos hQ, ae_reward_eq_of_clock_eq hW,
    ae_ae_deriv_clock_eq_zero hQ hρ, ae_volume_oneLeaderTimes hQ hρ]
    with ω hω hpos hrew hder hvol
  replace hω := hω.2
  have hO := isOpen_oneLeaderTimes hρe hω hpos
  refine ⟨⟨hO, hvol⟩, fun u hu ↦ ?_⟩
  obtain ⟨j, hj⟩ := hu.2.2
  have hlead : ∀ v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u,
      leaders ρ (pathState v ω) = {j} := fun v ↦ leaders_eq_of_mem_component hρe hω hpos hu hj
  have hclock : ∀ k, k ≠ j → ∀ v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u,
      ∀ v' ∈ connectedComponentIn (oneLeaderTimes ρ ω) u, v ≤ v' → ω.2 v k = ω.2 v' k := by
    intro k hk v hv v' hv' hvv
    refine clock_eq_of_ae_deriv_eq_zero hω k hvv (hder.mono fun t ht htv ↦ ?_)
    exact ht j (hlead t (isPreconnected_connectedComponentIn.ordConnected.out hv hv' htv)) k hk
  refine ⟨j, hlead, fun k hk v hv v' hv' ↦ ?_, fun hβ ↦ ?_⟩
  · have h1 : ω.2 v k = ω.2 v' k := by
      rcases le_total v v' with h | h
      exacts [hclock k hk v hv v' hv' h, (hclock k hk v' hv' v hv h).symm]
    exact ⟨h1, hrew k v v' h1⟩
  · have hβ0 : 0 < excursionEnd ρ ω u := hu.1.trans_le (le_excursionEnd hu)
    refine ⟨pathState_mem_stateSpace hβ0 hω (hpos _ hβ0), ?_,
      mem_leaders_excursionEnd hρe hω hpos hu hj⟩
    exact (leaders_nonempty ρ _).exists_eq_singleton_or_nontrivial.resolve_left fun h ↦
      excursionEnd_notMem hO ⟨hβ0, hβ, h⟩

end Incognita.P017
