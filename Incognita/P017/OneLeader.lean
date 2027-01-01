/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Affine
public import Incognita.P017.OptSpider
public import Incognita.P017.Pulled
public import Incognita.P017.TieDuration

/-! # P017, `lem:oneleader`: there is almost always one leader

The proof of the frozen statement `Incognita.Statements.P017.one_leader` [INC-P017, Lemma
`lem:oneleader`], with the tools of `Incognita.P017.TieDuration` and the plan of the paper: near a
tie with a positive duration, a limit point of the windows is an optimal policy of the local game
that stays at a tie, and [INC-P017, Lemma `lem:optspider`(i)] excludes it
(`measure_leaders_eq_zero`).

The density `(eq:density)` is taken path by path, by Lebesgue's density theorem for the times of
each path, and Fubini's theorem gives it at almost every time, for almost every path.

## Main statement

* `Incognita.P017.one_leader` [INC-P017, Lemma `lem:oneleader`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Tie

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
  {ρ : Measure (α → ℝ)} {J : Finset α}

/-- Under Assumption `ass:good`, almost surely all the clocks are positive at all the positive
times [INC-P017, Lemma `lem:pulled`]. -/
lemma ae_clock_pos (hQ : IsGoodPolicy α Q) :
    ∀ᵐ ω ∂Q, ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k := by
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have hV : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  let t : ℕ → I := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).2 (by
    simp)⟩
  have ht : ∀ n, 0 < t n := fun n ↦
    unitInterval.coe_pos.1 (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hpull : ∀ᵐ ω ∂Q, ∀ (n : ℕ) (k : α), ω.2 (t n) k ≠ 0 :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ by
      simpa [ae_iff] using pulled (V := (value α).toNNReal) hW (fun u hu h ↦ by
        rw [ENNReal.coe_toNNReal hV]; exact hQ.riskAt_le u hu h) k (ht n)
  filter_upwards [hpull, hW.ae_mem] with ω hp hω s hs k
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (unitInterval.coe_pos.2 hs)
  have h1 : 0 ≤ ω.2 (t n) k := by
    simpa [hω.2.2.1] using hω.2.1 k (unitInterval.nonneg' (t := t n))
  exact (h1.lt_of_ne (hp n k).symm).trans_le (hω.2.1 k hn.le)

/-- **Ties have no duration** [INC-P017, proof of Lemma `lem:oneleader`]: let `u ∈ (0, 1)` be such
that, almost surely, when the leaders are `J` at the time `u` they are `J` at most times just after
`u`. If `J` has at least two arms, then almost surely the leaders at `u` are not `J`. -/
lemma measure_leaders_eq_zero (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (hJ : J.Nontrivial) {u : I} (hu0 : 0 < u) (hu1 : u < 1)
    (hd : ∀ᵐ ω ∂Q, leaders ρ (pathState u ω) = J → Tendsto (fun n : ℕ ↦ volume.real {r : I |
      leaders ρ (pathState (windowTime u ((1 - u) / ((n : ℝ) + 2)) r) ω) ≠ J}) atTop (𝓝 0)) :
    Q {ω | leaders ρ (pathState u ω) = J} = 0 := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hQi := hQ.isInvariantPolicy
  have hW := hQi.isLimitPolicy
  have := hW.isProbabilityMeasure
  have hu1' : (0 : ℝ) < 1 - u := sub_pos.2 hu1
  by_contra h0
  -- a state `s₀` in the support of the law of `st(u)` given the tie
  have hst : Measurable (pathState (α := α) u) :=
    (measurable_pathState_invariantFiltration u).mono ((invariantFiltration α).le u) le_rfl
  set S : Set ((α → ℝ) × (α → ℝ)) := {s | s ∈ stateSpace α ∧ leaders ρ s = J ∧ ∑ k, s.2 k = u}
  have hSm : MeasurableSet S := (measurableSet_stateSpace α).inter
    ((measurableSet_leaders_eq (J : Set α)).inter
      (measurableSet_eq_fun (by fun_prop) measurable_const))
  have hS : Q.map (pathState u) S ≠ 0 := by
    rw [Measure.map_apply hst hSm]
    refine fun h ↦ h0 (le_antisymm ((measure_mono_ae ?_).trans h.le) zero_le)
    filter_upwards [hW.ae_mem, ae_clock_pos hQ] with ω hω hp h1
    exact ⟨pathState_mem_stateSpace hu0 hω.2 (hp u hu0), h1, hω.2.2.2 u⟩
  obtain ⟨s₀, hs₀, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hS
  have hdist : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ stateDist s s₀ := by
    unfold stateDist; fun_prop
  -- the events `F_i`
  have hSi : ∀ i : ℕ, MeasurableSet (S ∩ {s | stateDist s s₀ ≤ 1 / ((i : ℝ) + 1)}) := fun i ↦
    hSm.inter (measurableSet_le hdist.measurable measurable_const)
  set F : ℕ → Set (Omega α) := fun i ↦
    pathState u ⁻¹' (S ∩ {s | stateDist s s₀ ≤ 1 / ((i : ℝ) + 1)})
  have hFm : ∀ i, MeasurableSet[invariantFiltration α u] (F i) := fun i ↦
    measurable_pathState_invariantFiltration u (hSi i)
  have hF0 : ∀ i, 0 < Q (F i) := fun i ↦ by
    have h1 := hpos _ (inter_mem_nhdsWithin S ((hdist.tendsto s₀).eventually_le_const
      (show stateDist s₀ s₀ < 1 / ((i : ℝ) + 1) by
        rw [show stateDist s₀ s₀ = 0 by simp [stateDist]]; positivity)))
    rwa [Measure.map_apply hst (hSi i)] at h1
  -- the lengths `ζ_i`
  set D : ℕ → Omega α → ℝ := fun n ω ↦ volume.real {r : I |
    leaders ρ (pathState (windowTime u ((1 - u) / ((n : ℝ) + 2)) r) ω) ≠ J}
  have hDm : ∀ n, Measurable (D n) := fun n ↦ by
    have h1 : Measurable fun p : Omega α × I ↦
        pathState (windowTime u ((1 - u) / ((n : ℝ) + 2)) p.2) p.1 :=
      measurable_pathState_joint.comp (measurable_fst.prodMk
        ((windowTime u ((1 - u) / ((n : ℝ) + 2))).continuous.measurable.comp measurable_snd))
    exact (measurable_measure_prodMk_left
      (h1 (measurableSet_leaders_eq (ρ := ρ) (J : Set α))).compl).ennreal_toReal
  have hn : ∀ i : ℕ, ∃ n, i ≤ n ∧ ProbabilityTheory.cond Q (F i) {ω | 1 / ((i : ℝ) + 1) ≤ D n ω} ≤
      ENNReal.ofReal (1 / ((i : ℝ) + 1)) := fun i ↦ by
    have := ProbabilityTheory.cond_isProbabilityMeasure (hF0 i).ne'
    have h1 := tendstoInMeasure_of_tendsto_ae (μ := ProbabilityTheory.cond Q (F i)) (g := 0)
      (fun n ↦ (hDm n).aestronglyMeasurable) (by
        filter_upwards [ProbabilityTheory.ae_cond_mem ((invariantFiltration α).le u _ (hFm i)),
          (ProbabilityTheory.cond_absolutelyContinuous (μ := Q) (s := F i)).ae_le hd]
          with ω h1 h2 using h2 h1.1.2.1)
    have hi : 0 < ENNReal.ofReal (1 / ((i : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨n, h2, h3⟩ := (((h1 _ hi).eventually_le_const hi).and (eventually_ge_atTop i)).exists
    refine ⟨n, h3, (measure_mono fun ω hω ↦ ?_).trans h2⟩
    rw [Set.mem_ofPred_eq, Pi.zero_apply, edist_dist, Real.dist_0_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_trans hω (le_abs_self _))
  choose n hin hn using hn
  set ζ : ℕ → ℝ := fun i ↦ (1 - u) / ((n i : ℝ) + 2)
  have hwin : IsTieWindows Q ρ s₀ J ζ (fun _ ↦ u) F := by
    refine ⟨fun i ↦ by positivity, ?_, fun _ ↦ hu0, fun i ↦ ?_, hFm, hF0, fun i ω hω ↦ hω.2,
      fun i ω hω j hj k hk ↦ ?_⟩
    · have h1 : Tendsto (fun i ↦ (n i : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono hin tendsto_id))
      exact h1.const_div_atTop _
    · have h1 : ζ i < 1 - u := div_lt_self hu1' (by linarith [(n i).cast_nonneg (α := ℝ)])
      linarith
    · obtain ⟨⟨-, h1, h2⟩, -⟩ := hω
      have h3 := (h1 ▸ Finset.mem_coe.2 hj : j ∈ leaders ρ _) k
      have h4 := (h1 ▸ Finset.mem_coe.2 hk : k ∈ leaders ρ _) j
      rw [h2] at h3 h4
      rw [le_antisymm h4 h3, sub_self, abs_zero]
      positivity
  -- a limit point `R`
  have hlaw := fun i ↦ isLimitPolicy_windowLaw hW (hwin.length_pos i)
    (by linarith [hwin.end_lt_one i]) (hFm i).1 (hF0 i).ne'
  obtain ⟨R, hRl, φ, hφ, hlim⟩ := (Incognita.P001.limitPolicies_convex_compact (α := α)).2
    |>.tendsto_subseq (x := fun i ↦ ⟨_, (hlaw i).isProbabilityMeasure⟩) hlaw
  have hR : IsWindowLimit Q ζ (fun _ ↦ u) F (R : Measure (Omega α)) :=
    ⟨inferInstance, φ, hφ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim⟩
  obtain ⟨hz, hRJ, hmax⟩ := (blowup hQ hρ hs₀.1 (hs₀.2.2.trans_lt hu1)
    (hs₀.2.1 ▸ hJ.coe) hs₀.2.1.symm hwin).2 R hR
  -- it stays at the tie
  have hzero : ∀ᵐ p ∂(R : Measure (Omega α)), ∀ j ∈ J, ∀ k ∈ J, ∀ r : I,
      ⟪stateVector ρ s₀ j - stateVector ρ s₀ k, ∑ l, p.1 r l • stateVector ρ s₀ l⟫_ℝ = 0 := by
    refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun hj ↦ ae_all_iff.2 fun k ↦ ae_all_iff.2 fun hk ↦
      ae_inner_eq_zero_of_tendsto_volume hQi hρ.isExchangeablePrior hs₀.1 hwin (fun ε hε ↦ ?_)
        hR hj hk
    have h1 : Tendsto (fun i : ℕ ↦ ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε] with i hi
    exact (measure_mono fun ω hω ↦ hi.trans hω).trans (hn i)
  have : Nontrivial J := hJ.coe.coe_sort
  have hv : AffineIndependent ℝ fun j : J ↦ stateVector ρ s₀ j :=
    (affine hρ.isExchangeablePrior hρ.nondegenerate hs₀.1).comp_embedding
      (Function.Embedding.subtype (· ∈ J))
  obtain ⟨w, hw⟩ := exists_isLocalWeights fun j : J ↦ stateVector ρ s₀ j
  have hspan : ∀ᵐ p ∂(R : Measure (Omega α)).map (restrictArms J), ∀ r : I,
      p.1 r ∈ Submodule.span ℝ {w} := by
    have hsm : MeasurableSet {p : Omega J | ∀ r : I, p.1 r ∈ Submodule.span ℝ {w}} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun r ↦ (Submodule.isClosed_of_finiteDimensional _).preimage
        (by fun_prop : Continuous fun p : Omega J ↦ p.1 r)).measurableSet
    refine (ae_map_iff (measurable_restrictArms J).aemeasurable hsm).2 ?_
    filter_upwards [hzero, hz, ae_reward_eq_zero_of_clock hRl] with p h1 h2 h3 r
    refine mem_span_of_inner_sub_eq_zero hv hw fun j k ↦ ?_
    rw [← h1 j j.property k k.property r]
    congr 1
    refine (Finset.sum_coe_sort J fun l ↦ p.1 r l • stateVector ρ s₀ l).trans
      (Finset.sum_subset (Finset.subset_univ J) fun l _ hl ↦ ?_)
    rw [h3 l r (h2 l hl r) r le_rfl, zero_smul]
  have hspider : IsSpider (fun j : J ↦ stateVector ρ s₀ j) w
      ((R : Measure (Omega α)).map (restrictArms J)) := by
    obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
    refine ⟨hRJ, hspan.mono fun p hp s ↦ ⟨j₀, ?_⟩, hspan.mono fun p hp A _ hA ↦
      ⟨j₀, fun s hs ↦ absurd (hp s) (hA s hs), fun _ _ s hs ↦ absurd (hp s) (hA s hs)⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hp s)
    exact hc ▸ smul_mem_spiderLeg _ w c j₀
  have := hRJ.isProbabilityMeasure
  obtain ⟨p, h1, h2⟩ := ((optspider hv hw hspider hmax).1.and hspan).exists
  simp [h2] at h1

end Tie

/-- [INC-P017, Lemma `lem:oneleader`] **There is almost always one leader**: the frozen statement
`Incognita.Statements.P017.one_leader`. -/
theorem one_leader
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ u : unitInterval, ∀ᵐ ω ∂Q, ∃ k,
      Incognita.StochasticBandits.LimitGame.leaders ρ
        (Incognita.StochasticBandits.LimitGame.pathState u ω) = {k} := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have := hQ.isInvariantPolicy.isLimitPolicy.isProbabilityMeasure
  have key : ∀ J : Finset α, J.Nontrivial →
      ∀ᵐ u : I, ∀ᵐ ω ∂Q, leaders ρ (pathState u ω) ≠ J := fun J hJ ↦ by
    have hJm := measurableSet_leaders_eq (ρ := ρ) (J : Set α)
    have hm : MeasurableSet {p : I × Omega α | leaders ρ (pathState p.1 p.2) = J →
        Tendsto (fun n : ℕ ↦ volume.real {r : I | leaders ρ
          (pathState (windowTime p.1 ((1 - p.1) / ((n : ℝ) + 2)) r) p.2) ≠ J}) atTop (𝓝 0)} := by
      simp only [imp_iff_not_or, Set.ofPred_or]
      refine ((measurable_pathState_joint.comp measurable_swap) hJm).compl.union
        (measurableSet_tendsto (𝓝 0) fun n : ℕ ↦ ?_)
      have hc : Continuous fun q : (I × Omega α) × I ↦
          windowTime q.1.1 ((1 - q.1.1) / ((n : ℝ) + 2)) q.2 :=
        (continuous_projIcc (h := zero_le_one' ℝ)).comp (by fun_prop)
      have h1 : Measurable fun q : (I × Omega α) × I ↦
          pathState (windowTime q.1.1 ((1 - q.1.1) / ((n : ℝ) + 2)) q.2) q.1.2 :=
        measurable_pathState_joint.comp (measurable_fst.snd.prodMk hc.measurable)
      exact (measurable_measure_prodMk_left (h1 hJm).compl).ennreal_toReal
    have h01 : ∀ x : I, ∀ᵐ u : I, u ≠ x := fun x ↦ by simp [ae_iff]
    have hdens : ∀ᵐ u : I, ∀ᵐ ω ∂Q, leaders ρ (pathState u ω) = J →
        Tendsto (fun n : ℕ ↦ volume.real {r : I | leaders ρ
          (pathState (windowTime u ((1 - u) / ((n : ℝ) + 2)) r) ω) ≠ J}) atTop (𝓝 0) :=
      (Measure.ae_ae_comm hm).2 (ae_of_all Q fun ω ↦ by
      filter_upwards [ae_tendsto_volume_windowTime ((measurable_pathState_joint.comp
        (measurable_prodMk_left (x := ω))) hJm), h01 1] with u hu hu1 huJ
      have hu1' : (0 : ℝ) < 1 - u := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hu1)
      have h3 := hu huJ (fun n ↦ (1 - u) / ((n : ℝ) + 2)) (fun n ↦ by positivity) (fun n ↦ by
        have : (1 - (u : ℝ)) / ((n : ℝ) + 2) ≤ 1 - u :=
          div_le_self hu1'.le (by linarith [n.cast_nonneg (α := ℝ)])
        linarith)
        ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _)
      simpa [measureReal_def] using! (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3)
    filter_upwards [hdens, h01 0, h01 1] with u hu hu0 hu1
    simpa [ae_iff] using measure_leaders_eq_zero hQ hρ hJ (unitInterval.pos_iff_ne_zero.2 hu0)
      (unitInterval.lt_one_iff_ne_one.2 hu1) hu
  have key' : ∀ᵐ u : I, ∀ J : Finset α, J.Nontrivial → ∀ᵐ ω ∂Q, leaders ρ (pathState u ω) ≠ J :=
    ae_all_iff.2 fun J ↦ ae_all_iff.2 (key J)
  filter_upwards [key'] with u hu
  filter_upwards [ae_all_iff.2 fun J ↦ ae_all_iff.2 (hu J)] with ω hω
  rcases (leaders_nonempty ρ (pathState u ω)).exists_eq_singleton_or_nontrivial with h | h
  · exact h
  · have h1 := (Set.toFinite (leaders ρ (pathState u ω))).coe_toFinset
    exact absurd h1.symm (hω _ (Finset.nontrivial_coe.1 (h1.symm ▸ h)))

end Incognita.P017
