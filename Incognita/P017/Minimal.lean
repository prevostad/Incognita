/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Ends
public import Incognita.P017.SpiderLimit

/-! # P017, `lem:minimal`: near a tie of minimal size, the limit is a spider

The proof of the frozen statement `Incognita.Statements.P017.minimal` [INC-P017, Lemma
`lem:minimal`]. The choice of the windows and the structure of the path on a window are those of the
paper. The limit is another one, for convenience: instead of Skorokhod's representation theorem, the
paths that are close to a spider up to `ε` form a closed set (`isClosed_almostSpider`), and the
portmanteau theorem gives it the probability `1` under the limit.

* `eventually_leaders_subset`: near a state, there are no other leaders.
* `ae_leaders_excursionEnd_eq`, `postMean_eq_of_notMem`: near `s₀`, all the ties are full
  (`(eq:full)`).
* `almostSpider_windowMap`: the rewards on a window are close to a spider.
* `exists_isTieWindows`: the choice of the windows.
* `exists_tendsto_windowLaw`, `ae_almostSpider`: the limit.

## Main statement

* `Incognita.P017.minimal` [INC-P017, Lemma `lem:minimal`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section States

variable {α : Type*} [Fintype α] {s₀ : (α → ℝ) × (α → ℝ)}

/-- The states close to `s₀` for the distance of states are close to `s₀`. -/
lemma exists_forall_stateDist_le {U : Set ((α → ℝ) × (α → ℝ))} (hU : U ∈ 𝓝 s₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, stateDist s s₀ ≤ δ → s ∈ U := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  exact ⟨δ, hδ, fun s hs ↦ h (mem_closedBall_iff_norm.2 ((norm_sub_le_stateDist s s₀).trans hs))⟩

/-- Near a state, there are no other leaders than those of this state. -/
lemma eventually_leaders_subset [Nontrivial α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α) :
    ∀ᶠ s in 𝓝 s₀, leaders ρ s ⊆ leaders ρ s₀ := by
  have ht : ∑ i, s₀.2 i ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty, hs₀.2.2⟩
  have hc : ∀ k, ContinuousAt (fun s : (α → ℝ) × (α → ℝ) ↦ postMean ρ (∑ i, s.2 i) s k) s₀ :=
    fun k ↦ ContinuousAt.comp (g := fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ postMean ρ x.1 x.2 k)
      (f := fun s : (α → ℝ) × (α → ℝ) ↦ (∑ i, s.2 i, s))
      (gauss_smooth hρ ht hs₀ k).1.1.continuousAt (by fun_prop)
  have h : ∀ᶠ s in 𝓝 s₀, ∀ k, k ∉ leaders ρ s₀ → k ∉ leaders ρ s := eventually_all.2 fun k ↦ by
    by_cases hk : k ∈ leaders ρ s₀
    · exact .of_forall fun s h ↦ absurd hk h
    · simp only [leaders, Set.mem_ofPred_eq, not_forall, not_le] at hk
      obtain ⟨j, hj⟩ := hk
      filter_upwards [(hc k).eventually_lt (hc j) hj] with s hs _ h using (h j).not_gt hs
  exact h.mono fun s hs k hk ↦ not_not.1 fun h ↦ hs k h hk

end States

section Path

variable {α : Type*} [Fintype α] [Nontrivial α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
  {ω : Omega α} {J : Finset α}

/-- **Near `s₀`, all the ties are full** [INC-P017, `(eq:full)`]: if all the excursions that end
with leaders in `J` end with the leaders `J`, then at a time `b` of no excursion, just before which
the leaders are in `J`, the arms of `J` have the same posterior mean. -/
lemma postMean_eq_of_notMem (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (hdense : Dense (oneLeaderTimes ρ ω))
    (hfull : ∀ v ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω v < 1 →
      leaders ρ (pathState (excursionEnd ρ ω v) ω) ⊆ J →
        leaders ρ (pathState (excursionEnd ρ ω v) ω) = J)
    {a b : I} (hab : a < b) (hb1 : b < 1) (hb : b ∉ oneLeaderTimes ρ ω)
    (hnear : ∀ t ∈ Set.Icc a b, leaders ρ (pathState t ω) ⊆ J) {j k : α} (hj : j ∈ J)
    (hk : k ∈ J) : postMean ρ b (pathState b ω) j = postMean ρ b (pathState b ω) k := by
  have h0 : 0 < b := unitInterval.nonneg'.trans_lt hab
  refine tendsto_nhds_unique_of_frequently_eq
    (continuousAt_postMean_pathState hρ hω hpos h0 j)
    (continuousAt_postMean_pathState hρ hω hpos h0 k) (frequently_iff.2 fun {U} hU ↦ ?_)
  obtain ⟨c, hc, hcU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨a, hab⟩
  obtain ⟨v, hvO, hv⟩ := hdense.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 (max_lt hab hc))
  have hβ : excursionEnd ρ ω v ≤ b := not_lt.1 fun h ↦
    hb (connectedComponentIn_subset _ _ (mem_component_of_lt_excursionEnd hvO hv.2.le h))
  have hvβ := hv.1.trans_le (le_excursionEnd hvO)
  have h1 := hfull v hvO (hβ.trans_lt hb1) (hnear _ ⟨((le_max_left a c).trans_lt hvβ).le, hβ⟩)
  exact ⟨_, hcU ⟨(le_max_right a c).trans_lt hvβ, hβ⟩,
    le_antisymm ((mem_leaders_pathState hω).1 (h1 ▸ Finset.mem_coe.2 hk) j)
      ((mem_leaders_pathState hω).1 (h1 ▸ Finset.mem_coe.2 hj) k)⟩

/-- **The rewards on a window are close to a spider** [INC-P017, proof of Lemma `lem:minimal`,
Step 2]: on an interval of the window either there is a tie, or only the leader is pulled. -/
lemma almostSpider_windowMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hρ : IsExchangeablePrior ρ) (hω : ω.2 ∈ allocations α)
    (hpos : ∀ t : I, 0 < t → ∀ k, 0 < ω.2 t k) (hdense : Dense (oneLeaderTimes ρ ω))
    (hexc : ∀ u ∈ oneLeaderTimes ρ ω, ∃ j,
      (∀ v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u, leaders ρ (pathState v ω) = {j}) ∧
      ∀ k, k ≠ j → ∀ v ∈ connectedComponentIn (oneLeaderTimes ρ ω) u,
        ∀ v' ∈ connectedComponentIn (oneLeaderTimes ρ ω) u, ω.1 v k = ω.1 v' k)
    (hfull : ∀ v ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω v < 1 →
      leaders ρ (pathState (excursionEnd ρ ω v) ω) ⊆ J →
        leaders ρ (pathState (excursionEnd ρ ω v) ω) = J)
    {u : I} {ζ ε : ℝ} (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ < 1) (hε : 0 < ε)
    (hnear : ∀ r : I, leaders ρ (pathState (windowTime u ζ r) ω) ⊆ J)
    (hstart : ∀ j ∈ J, ∀ k ∈ J,
      |postMean ρ u (pathState u ω) j - postMean ρ u (pathState u ω) k| ≤ √ζ * (ε / 2))
    (hdev : ∀ j ∈ J, ∀ k ∈ J, ∀ r : I, |(√ζ)⁻¹ *
      (postMean ρ (windowTime u ζ r) (pathState (windowTime u ζ r) ω) j -
        postMean ρ (windowTime u ζ r) (pathState (windowTime u ζ r) ω) k) -
      ⟪v j - v k, ∑ l, (windowMap u ζ ω).1 r l • v l⟫_ℝ| < ε / 2) :
    ∀ r r' : I, r ≤ r' →
      (∃ s ∈ Set.Icc r r', ∀ j ∈ J, ∀ k ∈ J,
        |⟪v j - v k, ∑ l, (windowMap u ζ ω).1 s l • v l⟫_ℝ| ≤ ε) ∨
      ∃ j ∈ J, (∀ k ∈ J, ∀ s ∈ Set.Icc r r',
          -ε ≤ ⟪v j - v k, ∑ l, (windowMap u ζ ω).1 s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r',
          (windowMap u ζ ω).1 s k = (windowMap u ζ ω).1 s' k := by
  intro r r' hr
  have hmono := monotone_windowTime hζ.le huζ.le
  have hζ' : 0 < (√ζ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hζ)
  by_cases hW : Set.Icc (windowTime u ζ r) (windowTime u ζ r') ⊆ oneLeaderTimes ρ ω
  · right
    have hu' := hW ⟨le_rfl, hmono hr⟩
    obtain ⟨j, hlead, hconst⟩ := hexc _ hu'
    have hmem : ∀ s ∈ Set.Icc r r', windowTime u ζ s ∈
        connectedComponentIn (oneLeaderTimes ρ ω) (windowTime u ζ r) := fun s hs ↦
      isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hmono hr⟩ hW
        ⟨hmono hs.1, hmono hs.2⟩
    have hjJ : j ∈ J := by
      have h1 := hnear r
      rw [hlead _ (mem_connectedComponentIn hu')] at h1
      exact h1 rfl
    refine ⟨j, hjJ, fun k hk s hs ↦ ?_, fun k hk s hs s' hs' ↦ ?_⟩
    · have h1 := (mem_leaders_pathState hω).1
        (hlead _ (hmem s hs) ▸ rfl : j ∈ leaders ρ (pathState (windowTime u ζ s) ω)) k
      have h2 := (abs_lt.1 (hdev j hjJ k hk s)).2
      have h3 := mul_nonneg hζ'.le (sub_nonneg.2 h1)
      linarith
    · have h1 := hconst k hk _ (hmem s hs) _ (hmem s' hs')
      simp [windowMap, rescaleMap, h1]
  · left
    obtain ⟨b, hb, hbO⟩ := Set.not_subset.1 hW
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hr (windowTime u ζ).continuous.continuousOn hb
    refine ⟨s, hs, fun j hj k hk ↦ ?_⟩
    have h1 : |(√ζ)⁻¹ * (postMean ρ (windowTime u ζ s) (pathState (windowTime u ζ s) ω) j -
        postMean ρ (windowTime u ζ s) (pathState (windowTime u ζ s) ω) k)| ≤ ε / 2 := by
      rcases (le_windowTime hζ.le huζ.le s).eq_or_lt with h | h
      · rw [← h, abs_mul, abs_of_pos hζ']
        exact (inv_mul_le_iff₀ (Real.sqrt_pos.2 hζ)).2 (hstart j hj k hk)
      · have h2 : windowTime u ζ s < 1 := by
          rw [← Subtype.coe_lt_coe, coe_windowTime hζ.le huζ.le]
          have := mul_le_of_le_one_right hζ.le s.property.2
          exact (by linarith : (u : ℝ) + ζ * s < 1)
        rw [postMean_eq_of_notMem hρ hω hpos hdense hfull h h2 hbO (fun t ht ↦ ?_) hj hk, sub_self,
          mul_zero, abs_zero]
        · exact (half_pos hε).le
        · obtain ⟨s', -, rfl⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := s))
            (windowTime u ζ).continuous.continuousOn (by rwa [windowTime_zero])
          exact hnear s'
    have h2 := abs_lt.1 (hdev j hj k hk s)
    have h3 := abs_le.1 h1
    exact abs_le.2 ⟨by linarith, by linarith⟩

end Path

section Windows

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
  {ρ : Measure (α → ℝ)} {s₀ : (α → ℝ) × (α → ℝ)} {J : Finset α} {ζ : ℕ → ℝ} {u : ℕ → I}
  {F : ℕ → Set (Omega α)}

omit [Nontrivial α] [DecidableEq α] in
/-- By the minimality of `J`, almost surely, all the excursions that end with leaders in `J` end
with the leaders `J` [INC-P017, proof of Lemma `lem:minimal`, Step 1]. -/
lemma ae_leaders_excursionEnd_eq
    (hmin : ∀ J' : Finset α, 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J'} → J.card ≤ J'.card) :
    ∀ᵐ ω ∂Q, ∀ v ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω v < 1 →
      leaders ρ (pathState (excursionEnd ρ ω v) ω) ⊆ J →
        leaders ρ (pathState (excursionEnd ρ ω v) ω) = J := by
  have h : ∀ᵐ ω ∂Q, ∀ J' : Finset α, J'.card < J.card → ¬∃ u ∈ oneLeaderTimes ρ ω,
      excursionEnd ρ ω u < 1 ∧ leaders ρ (pathState (excursionEnd ρ ω u) ω) = J' :=
    ae_all_iff.2 fun J' ↦ ae_all_iff.2 fun hJ' ↦ measure_eq_zero_iff_ae_notMem.1
      (not_not.1 fun h0 ↦ hJ'.not_ge (hmin J' (pos_iff_ne_zero.2 h0)))
  filter_upwards [h] with ω hω v hv hβ hsub
  have h1 := (Set.toFinite (leaders ρ (pathState (excursionEnd ρ ω v) ω))).coe_toFinset
  rw [← h1] at hsub ⊢
  refine congrArg _ (Finset.eq_of_subset_of_card_le (Finset.coe_subset.1 hsub) ?_)
  exact not_lt.1 fun h2 ↦ hω _ h2 ⟨v, hv, hβ, h1.symm⟩

/-- **The choice of the windows** [INC-P017, proof of Lemma `lem:minimal`]: if, with positive
probability, some excursion ends as close to `s₀` as we want with the leaders `J`, then there are
windows near `s₀`. Their lengths are `ζ_i = (1 - |a⁰|) / (2 i)`, so that `u_i < 1 - ζ_i` for every
`i ≥ 1`; with the lengths `1 / i` of the paper this holds for `i` large. -/
lemma exists_isTieWindows [IsFiniteMeasure ρ] (hQ : IsGoodPolicy α Q) (hρ : IsExchangeablePrior ρ)
    (hs₀' : ∑ k, s₀.2 k < 1)
    (hnear : ∀ δ : ℝ, 0 < δ → 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J ∧
        stateDist (pathState (excursionEnd ρ ω u) ω) s₀ < δ}) :
    ∃ (ζ : ℕ → ℝ) (u : ℕ → I) (F : ℕ → Set (Omega α)), IsTieWindows Q ρ s₀ J ζ u F := by
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have hdist : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ stateDist s s₀ := by
    unfold stateDist; fun_prop
  set c := 1 - ∑ k, s₀.2 k with hc'
  have hc : 0 < c := sub_pos.2 hs₀'
  let ζ : ℕ → ℝ := fun i ↦ c / 2 * (1 / ((i : ℝ) + 1))
  have hζ : ∀ i, 0 < ζ i := fun i ↦ by positivity
  have hζ' : ∀ i, ζ i ≤ c / 2 := fun i ↦ mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).2 (by simp))
  let G : ℕ → I → Set (Omega α) := fun i u ↦ pathState u ⁻¹' ({s | stateDist s s₀ ≤
    1 / ((i : ℝ) + 1)} ∩ ⋂ j ∈ J, ⋂ k ∈ J, {s | |postMean ρ u s j - postMean ρ u s k| ≤
      √(ζ i) / ((i : ℝ) + 1)})
  have hGm : ∀ i u, MeasurableSet[invariantFiltration α u] (G i u) := fun i u ↦
    measurable_pathState_invariantFiltration u
      ((measurableSet_le hdist.measurable measurable_const).inter
        (.biInter (Set.to_countable _) fun j _ ↦ .biInter (Set.to_countable _) fun k _ ↦
          measurableSet_le (((measurable_postMean u j).sub (measurable_postMean u k)).abs)
            measurable_const))
  have key : ∀ i, ∃ u : I, 0 < u ∧ (u : ℝ) < 1 - ζ i ∧ 0 < Q (G i u) := fun i ↦ by
    by_contra! h
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hK : (0 : ℝ) < Fintype.card α := by positivity
    refine (hnear (min (1 / ((i : ℝ) + 1)) (c / 2 / Fintype.card α)) (by positivity)).ne'
      (measure_eq_zero_iff_ae_notMem.2 ?_)
    have h1 : ∀ᵐ ω ∂Q, ∀ n, 0 < TopologicalSpace.denseSeq I n →
        (TopologicalSpace.denseSeq I n : ℝ) < 1 - ζ i → ω ∉ G i (TopologicalSpace.denseSeq I n) :=
      ae_all_iff.2 fun n ↦ ae_all_iff.2 fun h0 ↦ ae_all_iff.2 fun h1 ↦
        measure_eq_zero_iff_ae_notMem.1 (le_antisymm (h _ h0 h1) zero_le)
    filter_upwards [h1, hW.ae_mem, ae_clock_pos hQ] with ω h1 hω hpos ⟨v, hv, hβ1, hlead, hd⟩
    have hβ0 : 0 < excursionEnd ρ ω v := hv.1.trans_le (le_excursionEnd hv)
    set β := excursionEnd ρ ω v
    have hβ : (β : ℝ) < 1 - ζ i := by
      have h2 := (abs_le.1 (abs_sub_sum_clock_le hω.2 β s₀)).2
      have h3 := (lt_div_iff₀' hK).1 (hd.trans_le (min_le_right _ _))
      linarith [hζ' i]
    have hev : ∀ᶠ t : I in 𝓝 β, 0 < t ∧ (t : ℝ) < 1 - ζ i ∧ ω ∈ G i t := by
      have h2 : ∀ᶠ t : I in 𝓝 β, ∀ j k, j ∈ J → k ∈ J →
          |postMean ρ t (pathState t ω) j - postMean ρ t (pathState t ω) k| ≤
            √(ζ i) / ((i : ℝ) + 1) := by
        refine eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ ?_
        by_cases hjk : j ∈ J ∧ k ∈ J
        · have h3 := ((continuousAt_postMean_pathState hρ hω.2 hpos hβ0 j).sub
            (continuousAt_postMean_pathState hρ hω.2 hpos hβ0 k)).abs
          have h4 : |postMean ρ β (pathState β ω) j - postMean ρ β (pathState β ω) k| = 0 := by
            rw [abs_eq_zero, sub_eq_zero]
            exact le_antisymm
              ((mem_leaders_pathState hω.2).1 (hlead ▸ Finset.mem_coe.2 hjk.2) j)
              ((mem_leaders_pathState hω.2).1 (hlead ▸ Finset.mem_coe.2 hjk.1) k)
          have h5 : 0 < √(ζ i) / ((i : ℝ) + 1) :=
            div_pos (Real.sqrt_pos.2 (hζ i)) (by positivity)
          exact (h3.tendsto.eventually_le_const (h4.trans_lt h5)).mono fun t ht _ _ ↦ ht
        · exact .of_forall fun t h3 h4 ↦ absurd ⟨h3, h4⟩ hjk
      filter_upwards [lt_mem_nhds hβ0,
        (continuous_subtypeVal.tendsto β).eventually_lt_const hβ,
        ((hdist.tendsto _).comp (continuousAt_pathState ω hβ0)).eventually_le_const
          (hd.trans_le (min_le_left _ _)), h2] with t h3 h4 h5 h6
      exact ⟨h3, h4, h5, Set.mem_iInter₂.2 fun j hj ↦ Set.mem_iInter₂.2 fun k hk ↦ h6 j k hj hk⟩
    obtain ⟨V, hV, hVo, hβV⟩ := mem_nhds_iff.1 hev
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open hVo ⟨β, hβV⟩
    exact h1 n (hV hn).1 (hV hn).2.1 (hV hn).2.2
  choose u hu0 hu1 hG using key
  refine ⟨ζ, u, fun i ↦ G i (u i), hζ, ?_, hu0, hu1, fun i ↦ hGm i (u i), hG, fun i ω hω ↦ hω.1,
    fun i ω hω j hj k hk ↦ Set.mem_iInter₂.1 (Set.mem_iInter₂.1 hω.2 j hj) k hk⟩
  simpa [ζ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c / 2)

/-- A limit point of the windows is the weak limit of a subsequence of laws of limit policies, and
it is a limit policy. -/
lemma exists_tendsto_windowLaw (hQ : IsLimitPolicy α Q) (hwin : IsTieWindows Q ρ s₀ J ζ u F)
    {R : Measure (Omega α)} (hR : IsWindowLimit Q ζ u F R) :
    IsLimitPolicy α R ∧ ∃ (φ : ℕ → ℕ) (R' : ProbabilityMeasure (Omega α))
      (Rs : ℕ → ProbabilityMeasure (Omega α)), StrictMono φ ∧ (R' : Measure (Omega α)) = R ∧
        (∀ i, (Rs i : Measure (Omega α)) = windowLaw Q (u (φ i)) (ζ (φ i)) (F (φ i))) ∧
        Tendsto Rs atTop (𝓝 R') := by
  have := hQ.isProbabilityMeasure
  obtain ⟨hRp, φ, hφ, hlim⟩ := hR
  have hlaw := fun i ↦ isLimitPolicy_windowLaw hQ (hwin.length_pos i)
    (by linarith [hwin.end_lt_one i]) (hwin.measurableSet i).1 (hwin.measure_pos i).ne'
  let Rs : ℕ → ProbabilityMeasure (Omega α) := fun i ↦ ⟨_, (hlaw (φ i)).isProbabilityMeasure⟩
  let R' : ProbabilityMeasure (Omega α) := ⟨R, hRp⟩
  have hRs : Tendsto Rs atTop (𝓝 R') :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hlim
  exact ⟨Incognita.P001.isLimitPolicy_of_tendsto hRs fun i ↦ hlaw (φ i), φ, R', Rs, hφ, rfl,
    fun _ ↦ rfl, hRs⟩

/-- **The limit is close to a spider** [INC-P017, proof of Lemma `lem:minimal`, Step 3]: near a tie
of minimal size, the paths of a limit point of the windows are almost spiders, up to every
`ε > 0`. -/
lemma ae_almostSpider (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (hmin : ∀ J' : Finset α, 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J'} → J.card ≤ J'.card)
    (hs₀ : s₀ ∈ stateSpace α) (hlead : leaders ρ s₀ = J) (hwin : IsTieWindows Q ρ s₀ J ζ u F)
    {R : Measure (Omega α)} (hR : IsWindowLimit Q ζ u F R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂R, ∀ r r' : I, r ≤ r' →
      (∃ s ∈ Set.Icc r r', ∀ j ∈ J, ∀ k ∈ J,
        |⟪stateVector ρ s₀ j - stateVector ρ s₀ k, ∑ l, p.1 s l • stateVector ρ s₀ l⟫_ℝ| ≤ ε) ∨
      ∃ j ∈ J, (∀ k ∈ J, ∀ s ∈ Set.Icc r r',
          -ε ≤ ⟪stateVector ρ s₀ j - stateVector ρ s₀ k, ∑ l, p.1 s l • stateVector ρ s₀ l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', p.1 s k = p.1 s' k := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hρe := hρ.isExchangeablePrior
  have hQi := hQ.isInvariantPolicy
  have hW := hQi.isLimitPolicy
  obtain ⟨-, φ, R', Rs, hφ, rfl, hRs, hlim⟩ := exists_tendsto_windowLaw hW hwin hR
  have hclosed := isClosed_almostSpider (stateVector ρ s₀) J ε
  obtain ⟨δ, hδ, hδJ⟩ := exists_forall_stateDist_le (eventually_leaders_subset hρe hs₀)
  have h0 := (tendsto_exit hQi hs₀ hwin hδ).add (tendsto_finsetSum J fun j hj ↦
    tendsto_finsetSum J fun k hk ↦ tendsto_postMean_sub hQi hρe hs₀ hwin hj hk (half_pos hε))
  simp only [Finset.sum_const_zero, add_zero] at h0
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hclosed.isOpen_compl
  refine (measure_eq_zero_iff_ae_notMem.1 (le_antisymm (h1.trans_eq (Tendsto.liminf_eq ?_))
    zero_le)).mono fun p hp ↦ not_not.1 hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0.comp hφ.tendsto_atTop) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hφ.tendsto_atTop.eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos hε))] with n hn
  rw [hRs, windowLaw, Measure.map_apply (measurable_windowMap _ _)
    hclosed.isOpen_compl.measurableSet]
  set i := φ n
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      measure_biUnion_finset_le _ _))))
  filter_upwards [(ProbabilityTheory.cond_absolutelyContinuous (μ := Q) (s := F i)).ae_le
      ((hW.ae_mem.and (ae_clock_pos hQ)).and
        ((excursions hQ hρ).and (ae_leaders_excursionEnd_eq hmin))),
    ProbabilityTheory.ae_cond_mem ((invariantFiltration α).le _ _ (hwin.measurableSet i))]
    with ω ⟨⟨hω, hpos⟩, ⟨⟨hO, hvol⟩, hexc⟩, hfull⟩ hF hbad
  by_contra hgood
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt,
    not_le] at hgood
  refine hbad (almostSpider_windowMap hρe hω.2 hpos (dense_oneLeaderTimes hO hvol)
    (fun v hv ↦ ?_) hfull (hwin.length_pos i) (by linarith [hwin.end_lt_one i]) hε
    (fun r ↦ (hδJ _ (hgood.1 r)).trans hlead.subset) (fun j hj k hk ↦ ?_)
    fun j hj k hk r ↦ hgood.2 j hj k hk r)
  · obtain ⟨j, h1, h2, -⟩ := hexc v hv
    exact ⟨j, h1, fun k hk v hv v' hv' ↦ (h2 k hk v hv v' hv').2⟩
  · refine (hwin.abs_postMean_sub_le i ω hF j hj k hk).trans ?_
    rw [div_eq_mul_one_div]
    gcongr

end Windows

/-- [INC-P017, Lemma `lem:minimal`] **Near a tie of minimal size, the limit is a spider**: the
frozen statement `Incognita.Statements.P017.minimal`. -/
theorem minimal
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {J : Finset α}
    (hJ : 0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
      Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
      Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
        (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J})
    (hmin : ∀ J' : Finset α,
      0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J'} →
      J.card ≤ J'.card)
    {s₀ : (α → ℝ) × (α → ℝ)} (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α)
    (hs₀' : ∑ k, s₀.2 k < 1)
    (hlead : Incognita.StochasticBandits.LimitGame.leaders ρ s₀ = J)
    (hnear : ∀ δ : ℝ, 0 < δ →
      0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J ∧
        Incognita.StochasticBandits.LimitGame.stateDist
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) s₀ < δ}) :
    ∃ (ζ : ℕ → ℝ) (u : ℕ → unitInterval)
      (F : ℕ → Set (Incognita.StochasticBandits.LimitGame.Omega α)),
      Incognita.StochasticBandits.LimitGame.IsTieWindows Q ρ s₀ J ζ u F ∧
      ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsWindowLimit Q ζ u F R →
        (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : unitInterval, p.2 r k = 0) ∧
        ∀ w : J → ℝ,
          Incognita.StochasticBandits.LimitGame.IsLocalWeights
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) w →
          Incognita.StochasticBandits.LimitGame.IsSpider
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) w
            (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hρe := hρ.isExchangeablePrior
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  obtain ⟨ζ, u, F, hwin⟩ := exists_isTieWindows hQ hρe hs₀' hnear
  refine ⟨ζ, u, F, hwin, fun R hR ↦ ?_⟩
  have hJt : J.Nontrivial := by
    obtain ⟨ω, ⟨v, hv, hβ, h1⟩, -, h2⟩ :=
      ((frequently_ae_mem_iff.2 hJ.ne').and_eventually (excursions hQ hρ)).exists
    obtain ⟨j, -, -, h3⟩ := h2 v hv
    exact Finset.nontrivial_coe.1 (h1 ▸ (h3 hβ).2.1)
  obtain ⟨hz, hRJ, -⟩ := (blowup hQ hρ hs₀ hs₀' (hlead ▸ Finset.nontrivial_coe.2 hJt) hlead.symm
    hwin).2 R hR
  refine ⟨hz, fun w hw ↦ ?_⟩
  have hRl := (exists_tendsto_windowLaw hW hwin hR).1
  have : Nontrivial J := (Finset.nontrivial_coe.2 hJt).coe_sort
  have hv : AffineIndependent ℝ fun j : J ↦ stateVector ρ s₀ j :=
    (affine hρe hρ.nondegenerate hs₀).comp_embedding (Function.Embedding.subtype (· ∈ J))
  -- the arms outside `J` are forgotten
  have hlim : ∀ᵐ p ∂R.map (restrictArms J), p.1 0 = 0 ∧ ∀ n : ℕ, p ∈ {q : Omega J |
      ∀ r r' : I, r ≤ r' → (∃ s ∈ Set.Icc r r', ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ,
        |⟪stateVector ρ s₀ (j : J) - stateVector ρ s₀ (k : J),
          ∑ l, q.1 s l • stateVector ρ s₀ l⟫_ℝ| ≤ 1 / ((n : ℝ) + 1)) ∨
      ∃ j ∈ Finset.univ, (∀ k ∈ Finset.univ, ∀ s ∈ Set.Icc r r', -(1 / ((n : ℝ) + 1)) ≤
        ⟪stateVector ρ s₀ (j : J) - stateVector ρ s₀ (k : J),
          ∑ l, q.1 s l • stateVector ρ s₀ l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', q.1 s k = q.1 s' k} := by
    have hm : ∀ᵐ p ∂R.map (restrictArms J), p.1 0 = 0 := hRJ.ae_mem.mono fun p hp ↦ hp.1
    refine hm.and (ae_all_iff.2 fun n ↦ (ae_map_iff (measurable_restrictArms J).aemeasurable
      (isClosed_almostSpider (fun j : J ↦ stateVector ρ s₀ j) Finset.univ _).measurableSet).2 ?_)
    filter_upwards [ae_almostSpider hQ hρ hmin hs₀ hlead hwin hR (ε := 1 / ((n : ℝ) + 1))
      (by positivity), hz, ae_reward_eq_zero_of_clock hRl] with p h1 h2 h3 r r' hr
    have hsum : ∀ s : I, ∑ l : J, (restrictArms J p).1 s l • stateVector ρ s₀ l =
        ∑ l, p.1 s l • stateVector ρ s₀ l := fun s ↦
      (Finset.sum_coe_sort J fun l ↦ p.1 s l • stateVector ρ s₀ l).trans
        (Finset.sum_subset (Finset.subset_univ J) fun l _ hl ↦ by
          rw [h3 l s (h2 l hl s) s le_rfl, zero_smul])
    simp only [hsum]
    refine (h1 r r' hr).imp (fun ⟨s, hs, h4⟩ ↦ ⟨s, hs, fun j _ k _ ↦
      h4 j j.property k k.property⟩) ?_
    rintro ⟨j, hj, h4, h5⟩
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, fun k _ ↦ h4 k k.property,
      fun k hk ↦ h5 k fun h ↦ hk (Subtype.ext h)⟩
  have hpath := hlim.mono fun p ⟨h0, hp⟩ ↦ isSpider_path hv hw h0 fun ε hε r r' hr ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine (hp n r r' hr).imp (fun ⟨s, hs, h4⟩ ↦ ⟨s, hs, fun j k ↦
      (h4 j (Finset.mem_univ _) k (Finset.mem_univ _)).trans hn.le⟩) ?_
    rintro ⟨j, -, h4, h5⟩
    exact ⟨j, fun k s hs ↦ (neg_le_neg hn.le).trans (h4 k (Finset.mem_univ _) s hs), h5⟩
  exact ⟨hRJ, hpath.mono fun p hp ↦ hp.1, hpath.mono fun p hp ↦ hp.2⟩

end Incognita.P017
