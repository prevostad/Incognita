/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.FollowClock
public import Incognita.P017.Pulled
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:follow`: a policy that is good at all times follows the leader

The proof of the frozen statement `Incognita.Statements.P017.follow` [INC-P017, Lemma `lem:follow`],
as in the paper. The derivatives of the clocks exist by Fubini's theorem
(`ae_ae_differentiableAt_clock`). By `exists_setLIntegral_clock_le` and Fatou's lemma, the
derivative of `τ_k` at `t` is `0` when, just before `t`, the state is in a compact set and the arm
`k` is behind the leader by `δ` (`ae_deriv_clock_eq_zero`). A sequence of compact sets covers the
states (`exists_compact_states`), and all the clocks are positive at `t` by [INC-P017, Lemma
`lem:pulled`].

## Main statement

* `Incognita.P017.follow` [INC-P017, Lemma `lem:follow`].
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal unitInterval Topology

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

variable (α) in
/-- **Compact sets of states**: there are compact sets `𝒦_n` of states, with clocks bounded below,
such that every state has a neighbourhood, in the set of the states, contained in some `𝒦_n`. -/
lemma exists_compact_states : ∃ 𝒦 : ℕ → Set ((α → ℝ) × (α → ℝ)),
    (∀ n, 𝒦 n ⊆ stateSpace α ∧ IsCompact (𝒦 n) ∧ ∃ η > 0, ∀ s ∈ 𝒦 n, ∀ k, η ≤ s.2 k / 4) ∧
    ∀ s ∈ stateSpace α, ∃ n, 𝒦 n ∈ 𝓝[stateSpace α] s := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  refine ⟨fun n ↦ Set.Icc (fun _ ↦ -(n : ℝ), fun _ ↦ 1 / ((n : ℝ) + 1))
      (fun _ ↦ (n : ℝ), fun _ ↦ 1) ∩ ({s | ∑ k, s.1 k = 0} ∩ {s | ∑ k, s.2 k ≤ 1}),
    fun n ↦ ⟨fun s hs ↦ ⟨hs.2.1, fun k ↦ (hpos n).trans_le (hs.1.1.2 k), hs.2.2⟩,
      isCompact_Icc.inter_right ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))),
      1 / ((n : ℝ) + 1) / 4, by positivity, fun s hs k ↦ ?_⟩, fun s hs ↦ ?_⟩
  · exact div_le_div_of_nonneg_right (hs.1.1.2 k) (by norm_num)
  · have h1 : ∀ᶠ n : ℕ in atTop, ∀ k, |s.1 k| < (n : ℝ) ∧ 1 / ((n : ℝ) + 1) < s.2 k :=
      eventually_all.2 fun k ↦ (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hs.2.1 k))
    obtain ⟨n, hn⟩ := h1.exists
    have h2 : ∀ᶠ s' in 𝓝 s, ∀ k, |s'.1 k| < (n : ℝ) ∧ 1 / ((n : ℝ) + 1) < s'.2 k :=
      eventually_all.2 fun k ↦ (ContinuousAt.eventually_lt (f := fun s' : (α → ℝ) × (α → ℝ) ↦
        |s'.1 k|) (by fun_prop) continuousAt_const (hn k).1).and (ContinuousAt.eventually_lt
          (g := fun s' : (α → ℝ) × (α → ℝ) ↦ s'.2 k) continuousAt_const (by fun_prop) (hn k).2)
    refine ⟨n, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with s' h3 h4
    exact ⟨⟨⟨fun k ↦ (abs_lt.1 (h4 k).1).1.le, fun k ↦ (h4 k).2.le⟩,
      ⟨fun k ↦ (abs_lt.1 (h4 k).1).2.le, fun k ↦ (Finset.single_le_sum (fun j _ ↦ (h3.2.1 j).le)
        (Finset.mem_univ k)).trans h3.2.2⟩⟩, h3.1, h3.2.2⟩

/-- **The clocks are differentiable** at almost every time, almost surely: they are monotone, and
Fubini's theorem exchanges the time and the path. -/
lemma ae_ae_differentiableAt_clock [DecidableEq α] {Q : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q) : ∀ᵐ t : I, ∀ᵐ ω ∂Q, ∀ k,
      DifferentiableAt ℝ (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) (t : ℝ) := by
  have := hQ.isProbabilityMeasure
  have hm : MeasurableSet {p : I × Omega α | ∀ k,
      DifferentiableAt ℝ (Set.IccExtend zero_le_one fun r : I ↦ p.2.2 r k) (p.1 : ℝ)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hc : Continuous (Function.uncurry fun (ω : Omega α) (x : ℝ) ↦
        Set.IccExtend zero_le_one (fun r : I ↦ ω.2 r k) x) := by
      simp only [Set.IccExtend, Function.comp_apply]
      fun_prop
    exact (measurableSet_of_differentiableAt_with_param ℝ hc).preimage
      (measurable_snd.prodMk (measurable_subtypeVal.comp measurable_fst))
  refine (Measure.ae_ae_comm hm).2 (hQ.ae_mem.mono fun ω hω ↦ ae_all_iff.2 fun k ↦ ?_)
  have hI : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  refine ae_of_ae_map hI.measurable.aemeasurable ?_
  rw [show (volume : Measure I).map Subtype.val = (volume : Measure ℝ).restrict (Set.range _) from
    hI.map_comap _]
  exact ae_restrict_of_ae ((hω.2.1 k).IccExtend zero_le_one).ae_differentiableAt

variable [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)} {ρ : Measure (α → ℝ)}
  {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η δ : ℝ} {t : I}

/-- **The conclusion of [INC-P017, Lemma `lem:follow`]** for one compact set `𝒦` and one gap `δ`, by
Fatou's lemma: the derivative of `τ_k` at `t` is `0` if, just before `t`, the state is in `𝒦` and
the posterior mean of `k` is smaller than that of another arm by `δ` at least. -/
lemma ae_deriv_clock_eq_zero (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (h𝒦 : 𝒦 ⊆ stateSpace α) (hcomp : IsCompact 𝒦) (hη : 0 < η)
    (hη' : ∀ s ∈ 𝒦, ∀ k, η ≤ s.2 k / 4) (ht : 0 < t) (k : α) (hδ : 0 < δ) :
    ∀ᵐ ω ∂Q, ∀ d : ℝ, HasDerivAt (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) d (t : ℝ) →
      (∀ᶠ u in 𝓝[<] t, pathState u ω ∈ 𝒦 ∧
        ∃ i, postMean ρ t (pathState u ω) k + δ ≤ postMean ρ t (pathState u ω) i) → d = 0 := by
  have ht0 : (0 : ℝ) < t := unitInterval.coe_pos.2 ht
  choose C hC using fun l ↦ exists_setLIntegral_clock_le hQ hρ h𝒦 hcomp hη hη' ht l k hδ
  -- the times `u_j = t - ζ_j`
  let ζ : ℕ → ℝ := fun j ↦ t * (1 / ((j : ℝ) + 1)) / 2
  have hζ0 : ∀ j, 0 < ζ j := fun j ↦ by positivity
  have hζt : ∀ j, ζ j < t := fun j ↦ by
    have h : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    simp only [ζ]
    nlinarith
  have hζl : Tendsto ζ atTop (𝓝 0) := by
    simpa [ζ] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)).div_const 2
  let u : ℕ → I := fun j ↦ ⟨t - ζ j, by linarith [hζt j], by linarith [hζ0 j, t.property.2]⟩
  have hu0 : ∀ j, 0 < u j := fun j ↦ unitInterval.coe_pos.1 (sub_pos.2 (hζt j))
  have hut : ∀ j, u j < t := fun j ↦ Subtype.coe_lt_coe.1 (sub_lt_self _ (hζ0 j))
  have huζ : ∀ j, (t : ℝ) - u j = ζ j := fun j ↦ sub_sub_cancel _ _
  have hul : Tendsto u atTop (𝓝[<] t) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_subtype_rng.2 (by simpa using hζl.const_sub (t : ℝ)), Eventually.of_forall hut⟩
  let F : ℕ → α → Set (Omega α) := fun j l ↦ {ω | pathState (u j) ω ∈ 𝒦 ∧
    (∀ i, postMean ρ t (pathState (u j) ω) i ≤ postMean ρ t (pathState (u j) ω) l) ∧
    postMean ρ t (pathState (u j) ω) k + δ ≤ postMean ρ t (pathState (u j) ω) l}
  have hF := fun j l ↦ hC l (u j) (hu0 j) (hut j) (F j l) rfl
  let Y : ℕ → Omega α → ℝ≥0∞ := fun j ω ↦ ENNReal.ofReal (ζ j)⁻¹ *
    ∑ l, (F j l).indicator (fun ω ↦ ENNReal.ofReal (ω.2 t k - ω.2 (u j) k)) ω
  have hτ : ∀ j, Measurable fun ω : Omega α ↦ ENNReal.ofReal (ω.2 t k - ω.2 (u j) k) := fun j ↦
    (Continuous.measurable (by fun_prop)).ennreal_ofReal
  have hYm : ∀ j, Measurable (Y j) := fun j ↦ (Finset.measurable_fun_sum _ fun l _ ↦
    (hτ j).indicator (hF j l).1).const_mul _
  have hYi : ∀ j, ∫⁻ ω, Y j ω ∂Q ≤ ∑ l, ENNReal.ofReal (C l * √(ζ j)) := fun j ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ ↦
      (hτ j).indicator (hF j l).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [lintegral_indicator (hF j l).1]
    refine (mul_le_mul_right (hF j l).2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hζ0 j).le), huζ]
    congr 1
    field_simp [(hζ0 j).ne']
  have hY0 : Tendsto (fun j ↦ ∫⁻ ω, Y j ω ∂Q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hYi
    have h : Tendsto (fun j ↦ ∑ l, ENNReal.ofReal (C l * √(ζ j))) atTop
        (𝓝 (∑ l, ENNReal.ofReal (C l * √0))) := tendsto_finsetSum _ fun l _ ↦
      ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto 0).comp hζl).const_mul (C l))
    simpa using h
  have hlim : ∀ᵐ ω ∂Q, liminf (fun j ↦ Y j ω) atTop = 0 :=
    (lintegral_eq_zero_iff (Measurable.liminf hYm)).1 (le_antisymm
      ((lintegral_liminf_le hYm).trans_eq hY0.liminf_eq) zero_le)
  filter_upwards [hlim, hQ.isInvariantPolicy.isLimitPolicy.ae_mem] with ω hω hω' d hd hev
  have hmono := (hω'.2.1 k).IccExtend zero_le_one
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm ?_ zero_le))
    (hd.deriv ▸ hmono.deriv_nonneg)
  -- the difference quotients at `t`
  have h1 : Tendsto (fun j ↦ ENNReal.ofReal ((ζ j)⁻¹ * (ω.2 t k - ω.2 (u j) k))) atTop
      (𝓝 (ENNReal.ofReal d)) := by
    have h2 : Tendsto (fun j ↦ ((u j : I) : ℝ)) atTop (𝓝[≠] (t : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtypeVal.tendsto t).comp
        (hul.mono_right nhdsWithin_le_nhds), Eventually.of_forall fun j ↦
          (Subtype.coe_lt_coe.2 (hut j)).ne⟩
    refine (ENNReal.tendsto_ofReal ((hasDerivAt_iff_tendsto_slope.1 hd).comp h2)).congr
      fun j ↦ congrArg ENNReal.ofReal ?_
    rw [Function.comp_apply, slope_comm, slope_def_field, Set.IccExtend_val, Set.IccExtend_val,
      huζ, div_eq_inv_mul]
  rw [← h1.liminf_eq, ← hω]
  refine liminf_le_liminf ((hul.eventually hev).mono fun j hj ↦ ?_)
  obtain ⟨hj1, i, hi⟩ := hj
  obtain ⟨l, hl⟩ := Finite.exists_max fun i ↦ postMean ρ t (pathState (u j) ω) i
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (hζ0 j).le)]
  refine mul_le_mul_right ?_ _
  have h3 : ω ∈ F j l := ⟨hj1, hl, hi.trans (hl i)⟩
  refine (Set.indicator_of_mem h3 _).symm.trans_le (Finset.single_le_sum
    (f := fun l ↦ (F j l).indicator (fun ω ↦ ENNReal.ofReal (ω.2 t k - ω.2 (u j) k)) ω)
      (fun _ _ ↦ zero_le) (Finset.mem_univ l))

end Helpers

/-- [INC-P017, Lemma `lem:follow`] **Follow the leader**: the frozen statement
`Incognita.Statements.P017.follow`. -/
theorem follow
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ t : unitInterval, ∀ᵐ ω ∂Q, ∃ d : α → ℝ,
      (∀ k, HasDerivAt (Set.IccExtend zero_le_one fun r : unitInterval ↦ ω.2 r k) (d k) (t : ℝ)) ∧
      ∀ k, k ∉ Incognita.StochasticBandits.LimitGame.leaders ρ
        (Incognita.StochasticBandits.LimitGame.pathState t ω) → d k = 0 := by
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hV : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  obtain ⟨𝒦, h𝒦, hcov⟩ := exists_compact_states α
  have ht0 : ∀ᵐ t : I, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_ae_differentiableAt_clock hW, ht0] with t hdiff ht0
  have ht : 0 < t := unitInterval.pos_iff_ne_zero.2 ht0
  have hzero : ∀ᵐ ω ∂Q, ∀ (k : α) (n m : ℕ) (d : ℝ),
      HasDerivAt (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) d (t : ℝ) →
      (∀ᶠ u in 𝓝[<] t, pathState u ω ∈ 𝒦 n ∧ ∃ i, postMean ρ t (pathState u ω) k +
        1 / ((m : ℝ) + 1) ≤ postMean ρ t (pathState u ω) i) → d = 0 := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ?_
    obtain ⟨h1, h2, η, hη, h3⟩ := h𝒦 n
    exact ae_deriv_clock_eq_zero hQ hρ h1 h2 hη h3 ht k (by positivity)
  have hpull : ∀ᵐ ω ∂Q, ∀ k : α, ω.2 t k ≠ 0 := ae_all_iff.2 fun k ↦ by
    simpa [ae_iff] using pulled (V := (value α).toNNReal) hW (fun u hu h ↦ by
      rw [ENNReal.coe_toNNReal hV]; exact hQ.riskAt_le u hu h) k ht
  filter_upwards [hdiff, hzero, hpull, hW.ae_mem] with ω hd hz hp hω
  refine ⟨fun k ↦ deriv (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) t,
    fun k ↦ (hd k).hasDerivAt, fun k hk ↦ ?_⟩
  have hpos : ∀ k, 0 < ω.2 t k := fun k ↦ (hp k).symm.lt_of_le (by
    simpa [hω.2.2.1] using hω.2.1 k (unitInterval.nonneg' (t := t)))
  have hst := pathState_mem_stateSpace ht hω.2 hpos
  -- an arm `j` has a larger posterior mean
  have hsum : ∑ i, (pathState t ω).2 i = t := hω.2.2.2 t
  obtain ⟨j, hj⟩ : ∃ j, postMean ρ t (pathState t ω) k < postMean ρ t (pathState t ω) j := by
    by_contra! h
    exact hk fun j ↦ by rw [hsum]; exact h j
  obtain ⟨n, hn⟩ := hcov _ hst
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hj)
  refine hz k n m _ (hd k).hasDerivAt ?_
  -- the states just before `t`
  have hcont : Tendsto (fun u ↦ pathState u ω) (𝓝[<] t) (𝓝 (pathState t ω)) :=
    (continuousAt_pathState ω ht).tendsto.mono_left nhdsWithin_le_nhds
  have hstate : ∀ᶠ u in 𝓝[<] t, pathState u ω ∈ stateSpace α := by
    have h1 : ∀ᶠ u in 𝓝 t, ∀ k, 0 < ω.2 u k := eventually_all.2 fun k ↦
      ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hpos k)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (lt_mem_nhds ht)] with u h2 h3
    exact pathState_mem_stateSpace h3 hω.2 h2
  have hmc : ∀ i, ContinuousAt (fun s ↦ postMean ρ t s i) (pathState t ω) := fun i ↦
    ((gauss_smooth hρ.isExchangeablePrior ⟨unitInterval.coe_pos.2 ht, t.property.2⟩ hst
      i).1.1.comp _ ((contDiffAt_const (c := (t : ℝ))).prodMk contDiffAt_id)).continuousAt
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hcont, hstate⟩).eventually hn, hcont.eventually
    (((hmc k).add continuousAt_const).eventually_lt (hmc j) (lt_sub_iff_add_lt'.1 hm))] with u h1 h2
  exact ⟨h1, j, h2.le⟩

end Incognita.P017
