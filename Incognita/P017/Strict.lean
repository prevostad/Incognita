/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.MergeArms
public import Incognita.P017.Minimal
public import Incognita.P017.PriorLimit
public import Incognita.P017.ValueBounds
public import Incognita.P017.Witnesses

/-! # P017, `thm:strict`: the anytime value is larger than the value for a known horizon

The proof of the frozen statement `Incognita.Statements.P017.strict` [INC-P017, Theorem
`thm:strict`], with the plan of the paper: no policy is good at all times (`not_isGoodPolicy`), and
an induction on the number of arms.

* `anytimeValue_le_of_surjective`, `value_le_of_surjective`: the values are nondecreasing in the
  number of arms, for any types of arms; the policies are moved by merging arms.
* `exists_leader_of_clock_lt`: an arm that is pulled on an interval leads an excursion that meets
  this interval.
* `ae_excursionEnd_mem_goodTies`: almost surely, the excursions that end with the leaders `J` end at
  a good tie (`(eq:support)`).
* `exists_windows_pull_two`: at a good tie, two of the arms of `J` with the smallest clock are
  pulled by a limit point of the windows (`(eq:equalclocks)`).

The last step is done another way, for convenience: the paper uses the continuity of the weights of
the local game. Here the good tie `s₀` is chosen with the smallest number of arms of `J` that have
the smallest clock. Near `s₀` an arm of `J` that does not have the smallest clock at `s₀` does not
get it, so at the good ties near `s₀` the arms with the smallest clock are the same, and no
continuity of the weights is needed.

## Main statement

* `Incognita.P017.strict` [INC-P017, Theorem `thm:strict`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-! ### The values and the number of arms -/

section Merge

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {f : β → α}

omit [DecidableEq β] in
/-- The risk of a policy whose arms are merged by a surjective map `f`, in the instance `h`, is the
risk of the policy in the instance `h ∘ f`. -/
lemma riskAt_map_merge (hf : Function.Surjective f) {Φ : Omega β → Omega α} (hΦ : Measurable Φ)
    (h1 : ∀ ω s a, (Φ ω).1 s a = ∑ l with f l = a, ω.1 s l)
    (h2 : ∀ ω s a, (Φ ω).2 s a = ∑ l with f l = a, ω.2 s l) (Q : Measure (Omega β)) (h : α → ℝ)
    (t : I) : riskAt (Q.map Φ) h t = riskAt Q (h ∘ f) t := by
  have key : ∀ (g : α → ℝ) (x : β → ℝ), ∑ a, g a * ∑ l with f l = a, x l = ∑ l, g (f l) * x l := by
    intro g x
    rw [← Finset.sum_fiberwise Finset.univ f]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.1 hl).2]
  rw [riskAt, lintegral_map (measurable_likelihoodAt_mul_lossAt h t) hΦ, riskAt]
  refine lintegral_congr fun ω ↦ ?_
  have hs : ⨆ l, (h ∘ f) l = ⨆ a, h a := hf.iSup_comp h
  simp only [likelihoodAt, lossAt, h1, h2, hs]
  rw [key h, key fun a ↦ h a ^ 2, key fun a ↦ (⨆ i, h i) - h a]
  rfl

/-- The value of a window is nondecreasing in the number of arms. -/
lemma windowValue_le_of_surjective (hf : Function.Surjective f) (η : ℝ) :
    windowValue α η ≤ windowValue β η := by
  refine le_iInf₂ fun Q hQ ↦ ?_
  obtain ⟨Φ, hΦ, hpol, h1, h2⟩ := exists_isLimitPolicy_merge hQ f (ε := fun _ ↦ 1) (by simp)
  refine iInf₂_le_of_le _ hpol (iSup₂_mono fun t _ ↦ iSup_le fun h ↦ ?_)
  rw [riskAt_map_merge hf hΦ (by simpa using h1) h2]
  exact le_iSup (fun h ↦ riskAt Q h t / ENNReal.ofReal √(t : ℝ)) (h ∘ f)

/-- `V_K` is nondecreasing in the number of arms. -/
lemma value_le_of_surjective (hf : Function.Surjective f) : value α ≤ value β := by
  rw [← windowValue_one, ← windowValue_one]
  exact windowValue_le_of_surjective hf 1

/-- `W_K` is nondecreasing in the number of arms. -/
lemma anytimeValue_le_of_surjective [Nontrivial α] (hf : Function.Surjective f) :
    anytimeValue α ≤ anytimeValue β :=
  anytimeValue_le_of_windowValue_le fun η hη ↦
    (windowValue_le_of_surjective hf η).trans (windowValue_le_anytimeValue hη)

end Merge

/-! ### No policy is good at all times -/

section Good

variable {α : Type*} [Fintype α] {ρ : Measure (α → ℝ)} {J : Finset α}

/-- An arm whose clock increases between `a` and `b` is the leader of an excursion that meets
`[a, b]` [INC-P017, proof of Theorem `thm:strict`, Step 3]. -/
lemma exists_leader_of_clock_lt {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (hO : ∀ᵐ t : I, t ∈ oneLeaderTimes ρ ω)
    (hder : ∀ᵐ t : I, ∀ j, leaders ρ (pathState t ω) = {j} → ∀ k, k ≠ j →
      deriv (Set.IccExtend zero_le_one fun r : I ↦ ω.2 r k) (t : ℝ) = 0)
    {a b : I} (hab : a ≤ b) {j : α} (hj : ω.2 a j < ω.2 b j) :
    ∃ t ∈ Set.Icc a b, t ∈ oneLeaderTimes ρ ω ∧ leaders ρ (pathState t ω) = {j} := by
  by_contra! h
  refine hj.ne (clock_eq_of_ae_deriv_eq_zero hω j hab ?_)
  filter_upwards [hO, hder] with t ht hd htab
  obtain ⟨i, hi⟩ := ht.2.2
  exact hd i hi j fun hji ↦ h t htab ht (hji ▸ hi)

variable {Q : Measure (Omega α)}

variable (ρ J Q) in
/-- Almost surely, if an excursion ends at `β < 1` with the leaders `J`, then `st(β)` is a good tie:
excursions end with the leaders `J` as close to it as we want, with positive probability
[INC-P017, `(eq:support)`]. -/
lemma ae_excursionEnd_mem_goodTies :
    ∀ᵐ ω ∂Q, ∀ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 →
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J → ∀ δ : ℝ, 0 < δ →
        0 < Q {ω' | ∃ u' ∈ oneLeaderTimes ρ ω', excursionEnd ρ ω' u' < 1 ∧
          leaders ρ (pathState (excursionEnd ρ ω' u') ω') = J ∧
            stateDist (pathState (excursionEnd ρ ω' u') ω')
              (pathState (excursionEnd ρ ω u) ω) < δ} := by
  let N : (α → ℝ) × (α → ℝ) → ℝ → Set (Omega α) := fun s δ ↦
    {ω' | ∃ u' ∈ oneLeaderTimes ρ ω', excursionEnd ρ ω' u' < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω' u') ω') = J ∧
        stateDist (pathState (excursionEnd ρ ω' u') ω') s < δ}
  let T : Set ((α → ℝ) × (α → ℝ)) := {s | ∃ δ : ℝ, 0 < δ ∧ Q (N s δ) = 0}
  have hT : ∀ s ∈ T, ∃ δ : ℝ, 0 < δ ∧ Q (N s δ) = 0 := fun s hs ↦ hs
  choose! δ hδ hN using hT
  obtain ⟨T', hT', hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := T) (f := fun s ↦ {s' | stateDist s' s < δ s}) fun s hs ↦ by
      have hdist : Continuous fun s' : (α → ℝ) × (α → ℝ) ↦ stateDist s' s := by
        unfold stateDist; fun_prop
      refine mem_nhdsWithin_of_mem_nhds ((hdist.tendsto s).eventually_lt_const ?_)
      rw [show stateDist s s = 0 by simp [stateDist]]
      exact hδ s hs
  filter_upwards [(ae_ball_iff hc).2 fun s hs ↦ measure_eq_zero_iff_ae_notMem.1 (hN s (hT' hs))]
    with ω hω u hu hβ hlead ε hε
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  obtain ⟨s, hs, hd⟩ := Set.mem_iUnion₂.1 (hcov (⟨ε, hε, h0⟩ :
    pathState (excursionEnd ρ ω u) ω ∈ T))
  exact hω s hs ⟨u, hu, hβ, hlead, hd⟩

variable [Nontrivial α] [DecidableEq α]

/-- **At a good tie, two arms with the smallest clock are pulled** [INC-P017, proof of Theorem
`thm:strict`, Step 2, with `(eq:equalclocks)`]: near a good tie `s₀` of minimal size there are
windows with a limit point `R`, and two arms of `J` with the smallest clock at `s₀` that `R` pulls
almost surely. -/
lemma exists_windows_pull_two (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (hJ : 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J})
    (hmin : ∀ J' : Finset α, 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J'} → J.card ≤ J'.card)
    {s₀ : (α → ℝ) × (α → ℝ)} (hs₀ : s₀ ∈ stateSpace α) (hs₀' : ∑ k, s₀.2 k < 1)
    (hlead : leaders ρ s₀ = J)
    (hnear : ∀ δ : ℝ, 0 < δ → 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J ∧
        stateDist (pathState (excursionEnd ρ ω u) ω) s₀ < δ}) :
    ∃ (ζ : ℕ → ℝ) (u : ℕ → I) (F : ℕ → Set (Omega α)) (R : Measure (Omega α)),
      IsTieWindows Q ρ s₀ J ζ u F ∧ IsWindowLimit Q ζ u F R ∧
      ∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧ (∀ l ∈ J, s₀.2 j ≤ s₀.2 l) ∧ (∀ l ∈ J, s₀.2 k ≤ s₀.2 l) ∧
        ∀ᵐ p ∂R, 0 < p.2 1 j ∧ 0 < p.2 1 k := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hρe := hρ.isExchangeablePrior
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have hJt : J.Nontrivial := by
    obtain ⟨ω, ⟨v, hv, hβ, h1⟩, -, h2⟩ :=
      ((frequently_ae_mem_iff.2 hJ.ne').and_eventually (excursions hQ hρ)).exists
    obtain ⟨j, -, -, h3⟩ := h2 v hv
    exact Finset.nontrivial_coe.1 (h1 ▸ (h3 hβ).2.1)
  obtain ⟨ζ, u, F, hwin, hspider⟩ := minimal hQ hρ hJ hmin hs₀ hs₀' hlead hnear
  -- a limit point `R`
  have hlaw := fun i ↦ isLimitPolicy_windowLaw hW (hwin.length_pos i)
    (by linarith [hwin.end_lt_one i]) (hwin.measurableSet i).1 (hwin.measure_pos i).ne'
  obtain ⟨R, -, φ, hφ, hlim⟩ := (Incognita.P001.limitPolicies_convex_compact (α := α)).2
    |>.tendsto_subseq (x := fun i ↦ ⟨_, (hlaw i).isProbabilityMeasure⟩) hlaw
  have hR : IsWindowLimit Q ζ u F (R : Measure (Omega α)) :=
    ⟨inferInstance, φ, hφ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim⟩
  refine ⟨ζ, u, F, R, hwin, hR, ?_⟩
  have : Nontrivial J := hJt.coe_sort
  have hv : AffineIndependent ℝ fun j : J ↦ stateVector ρ s₀ j :=
    (affine hρe hρ.nondegenerate hs₀).comp_embedding (Function.Embedding.subtype (· ∈ J))
  obtain ⟨w, hw⟩ := exists_isLocalWeights fun j : J ↦ stateVector ρ s₀ j
  have hmax := ((blowup hQ hρ hs₀ hs₀' (hlead ▸ Finset.nontrivial_coe.2 hJt) hlead.symm
    hwin).2 R hR).2.2
  obtain ⟨-, ⟨-, j, k, hjk, hwj, hwk⟩, hopt⟩ := optspider hv hw ((hspider R hR).2 w hw) hmax
  -- an arm with a positive weight has the smallest clock
  have hclock : ∀ j : J, 0 < w j → ∀ l ∈ J, s₀.2 j ≤ s₀.2 l := fun j hj l hl ↦ by
    by_contra! hlt
    have ht : ∑ i, s₀.2 i ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty, hs₀.2.2⟩
    have hmj : (j : α) ∈ leaders ρ s₀ := hlead ▸ j.property
    have hml : l ∈ leaders ρ s₀ := hlead ▸ hl
    have h1 := (informative hρe hρ.nondegenerate ht hs₀ (i := j) (k := l)
      (fun h ↦ hlt.ne (by rw [h])) (le_antisymm (hml j) (hmj l))).2 hlt
    rw [← norm_stateVector_sq hρe hs₀, ← norm_stateVector_sq hρe hs₀] at h1
    exact h1.not_ge (pow_le_pow_left₀ (norm_nonneg _) ((hopt j hj).1 ⟨l, hl⟩) 2)
  refine ⟨j, j.property, k, k.property, fun h ↦ hjk (Subtype.ext h), hclock j hwj, hclock k hwk, ?_⟩
  have h1 := fun (i : J) (hi : 0 < w i) ↦
    ae_of_ae_map (measurable_restrictArms J).aemeasurable (hopt i hi).2
  filter_upwards [h1 j hwj, h1 k hwk] with p hpj hpk
  exact ⟨hpj 1 one_pos, hpk 1 one_pos⟩

/-- **No policy is good at all times** [INC-P017, proof of Theorem `thm:strict`, Steps 2 and 3]:
Assumption `ass:good` is contradictory. -/
lemma not_isGoodPolicy : ¬IsGoodPolicy α Q := by
  intro hQ
  have hW := hQ.isInvariantPolicy.isLimitPolicy
  have := hW.isProbabilityMeasure
  obtain ⟨ρs, ρ, hρs, hlim, hex, hmass, hnd⟩ := prior_limit hQ.value_lt
  have hρ : IsLeastFavourableLimit α ρ := ⟨hex, hmass, hnd, ρs, fun n ↦ ⟨(hρs n).1, (hρs n).2.1,
    (hρs n).2.2.1, by simpa using (hρs n).2.2.2⟩, fun f hf hf0 ↦ hlim ⟨⟨f, hf⟩, hf0⟩⟩
  have : IsFiniteMeasure ρ := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  -- the set `J` of minimal cardinal
  let E : Finset α → Set (Omega α) := fun J ↦ {ω | ∃ u ∈ oneLeaderTimes ρ ω,
    excursionEnd ρ ω u < 1 ∧ leaders ρ (pathState (excursionEnd ρ ω u) ω) = J}
  have hE : {J | 0 < Q (E J)}.Nonempty := by
    by_contra! h
    have h1 : ∀ᵐ ω ∂Q, ∀ J, ω ∉ E J := ae_all_iff.2 fun J ↦ measure_eq_zero_iff_ae_notMem.1
      (not_not.1 fun h0 ↦ (h ▸ pos_iff_ne_zero.2 h0 : J ∈ (∅ : Set (Finset α))))
    obtain ⟨ω, h2, ⟨u, hu, hβ⟩, -⟩ := (h1.and (ends hQ hρ)).exists
    exact h2 (Set.toFinite (leaders ρ (pathState (excursionEnd ρ ω u) ω))).toFinset
      ⟨u, hu, hβ, (Set.Finite.coe_toFinset _).symm⟩
  obtain ⟨J, hJ, hmin⟩ := Set.exists_min_image _ Finset.card (Set.toFinite _) hE
  -- the good ties
  let S : Set ((α → ℝ) × (α → ℝ)) := {s | s ∈ stateSpace α ∧ ∑ k, s.2 k < 1 ∧ leaders ρ s = J ∧
    ∀ δ : ℝ, 0 < δ → 0 < Q {ω | ∃ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 ∧
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J ∧
        stateDist (pathState (excursionEnd ρ ω u) ω) s < δ}}
  have hS : ∀ᵐ ω ∂Q, ∀ u ∈ oneLeaderTimes ρ ω, excursionEnd ρ ω u < 1 →
      leaders ρ (pathState (excursionEnd ρ ω u) ω) = J →
        pathState (excursionEnd ρ ω u) ω ∈ S := by
    filter_upwards [hW.ae_mem, excursions hQ hρ, ae_excursionEnd_mem_goodTies ρ J Q]
      with ω hω hexc hsupp u hu hβ hlead
    obtain ⟨j, -, -, hlast⟩ := hexc.2 u hu
    exact ⟨(hlast hβ).1, (hω.2.2.2 _).trans_lt hβ, hlead, hsupp u hu hβ hlead⟩
  have hSn : S.Nonempty := by
    obtain ⟨ω, ⟨u, hu, hβ, h1⟩, h2⟩ :=
      ((frequently_ae_mem_iff.2 (ne_of_gt hJ)).and_eventually hS).exists
    exact ⟨_, h2 u hu hβ h1⟩
  -- a good tie with the smallest number of arms with the smallest clock
  let A : (α → ℝ) × (α → ℝ) → Finset α := fun s ↦ J.filter fun j ↦ ∀ l ∈ J, s.2 j ≤ s.2 l
  have hA : ∀ s j, j ∈ A s ↔ j ∈ J ∧ ∀ l ∈ J, s.2 j ≤ s.2 l := fun s j ↦ Finset.mem_filter
  obtain ⟨s₀, hs₀S, hs₀min⟩ : ∃ s₀ ∈ S, ∀ s ∈ S, (A s₀).card ≤ (A s).card :=
    ⟨_, Function.argminOn_mem (fun s ↦ (A s).card) S hSn, fun s hs ↦
      Function.argminOn_le (fun s ↦ (A s).card) S hs⟩
  obtain ⟨hs₀, hs₀', hlead, hnear⟩ := hs₀S
  obtain ⟨ζ, u, F, R, hwin, hR, j, hj, k, hk, hjk, hj0, hk0, hRpos⟩ :=
    exists_windows_pull_two hQ hρ hJ hmin hs₀ hs₀' hlead hnear
  -- near `s₀`, the good ties have the same arms with the smallest clock
  have hev : ∀ᶠ s in 𝓝 s₀, leaders ρ s ⊆ leaders ρ s₀ ∧
      ∀ i l, s₀.2 l < s₀.2 i → s.2 l < s.2 i := by
    refine (eventually_leaders_subset hex hs₀).and (eventually_all.2 fun i ↦ eventually_all.2
      fun l ↦ ?_)
    by_cases hil : s₀.2 l < s₀.2 i
    · have h1 : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ s.2 l := by fun_prop
      have h2 : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ s.2 i := by fun_prop
      exact (h1.continuousAt.eventually_lt h2.continuousAt hil).mono fun s hs _ ↦ hs
    · exact .of_forall fun s h ↦ absurd h hil
  obtain ⟨δ, hδ, hδs⟩ := exists_forall_stateDist_le hev
  have heq : ∀ s ∈ S, stateDist s s₀ ≤ δ → s.2 j = s.2 k := fun s hs hd ↦ by
    have hsub : A s ⊆ A s₀ := fun i hi ↦ by
      obtain ⟨hiJ, hi⟩ := (hA s i).1 hi
      exact (hA s₀ i).2 ⟨hiJ, fun l hl ↦ not_lt.1 fun hlt ↦
        ((hδs s hd).2 i l hlt).not_ge (hi l hl)⟩
    have hAA := Finset.eq_of_subset_of_card_le hsub (hs₀min s hs)
    have hj1 := (hA s j).1 (hAA ▸ (hA s₀ j).2 ⟨hj, hj0⟩)
    have hk1 := (hA s k).1 (hAA ▸ (hA s₀ k).2 ⟨hk, hk0⟩)
    exact le_antisymm (hj1.2 k hk) (hk1.2 j hj)
  -- on some window, the two arms are pulled and the state stays near `s₀`
  obtain ⟨-, φ, R', Rs, hφ, rfl, hRs, hlim'⟩ := exists_tendsto_windowLaw hW hwin hR
  set U : Set (Omega α) := {p | 0 < p.2 1 j ∧ 0 < p.2 1 k}
  have hc : ∀ l, Continuous fun p : Omega α ↦ p.2 1 l := fun l ↦ by fun_prop
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hc j)).inter (isOpen_lt continuous_const (hc k))
  have hRU : (R' : Measure (Omega α)) U = 1 := (mem_ae_iff_prob_eq_one hU.measurableSet).1 hRpos
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim' hU
  rw [hRU] at h1
  have h2 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  have h3 := (tendsto_exit hQ.isInvariantPolicy hs₀ hwin hδ).comp hφ.tendsto_atTop
  obtain ⟨n, hn1, hn2⟩ := ((eventually_lt_of_lt_liminf (h2.trans_le h1)).and
    (h3.eventually_lt_const (show (0 : ℝ≥0∞) < 2⁻¹ by simp))).exists
  rw [hRs, windowLaw, Measure.map_apply (measurable_windowMap _ _) hU.measurableSet] at hn1
  set i := φ n
  have hζ := hwin.length_pos i
  have huζ : (u i : ℝ) + ζ i ≤ 1 := by linarith [hwin.end_lt_one i]
  refine (hn2.trans hn1).not_ge (measure_mono_ae ?_)
  filter_upwards [(ProbabilityTheory.cond_absolutelyContinuous (μ := Q) (s := F i)).ae_le
    ((hW.ae_mem.and (excursions hQ hρ)).and (((ae_ae_deriv_clock_eq_zero hQ hρ).and
      (ae_leaders_excursionEnd_eq hmin)).and ((ends hQ hρ).and hS)))]
    with ω ⟨⟨hω, ⟨hO, hvol⟩, hexc⟩, ⟨hder, hfull⟩, ⟨_, hends⟩, hωS⟩ hωU
  by_contra hstay
  simp only [not_exists, not_lt] at hstay
  have hOae : ∀ᵐ t : I, t ∈ oneLeaderTimes ρ ω :=
    (prob_compl_eq_zero_iff hO.measurableSet).2 hvol
  -- each of the two arms leads an excursion that meets the window
  have hpull : ∀ l, 0 < (windowMap (u i) (ζ i) ω).2 1 l →
      ∃ t ∈ Set.Icc (u i) (windowTime (u i) (ζ i) 1), t ∈ oneLeaderTimes ρ ω ∧
        leaders ρ (pathState t ω) = {l} := fun l hl ↦ by
    refine exists_leader_of_clock_lt hω.2 hOae hder (le_windowTime hζ.le huζ 1) ?_
    have h4 : 0 < (ζ i)⁻¹ * (ω.2 (windowTime (u i) (ζ i) 1) l - ω.2 (u i) l) := by
      simpa [windowMap, rescaleMap] using hl
    exact sub_pos.1 (pos_of_mul_pos_right h4 (inv_pos.2 hζ).le)
  -- the first of the two excursions ends in the window, at a good tie with equal clocks
  have hfirst : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → (∀ s ∈ S, stateDist s s₀ ≤ δ → s.2 j = s.2 k) →
      ∀ t ∈ Set.Icc (u i) (windowTime (u i) (ζ i) 1), t ∈ oneLeaderTimes ρ ω →
        leaders ρ (pathState t ω) = {j} → ∀ t' ∈ Set.Icc (u i) (windowTime (u i) (ζ i) 1),
          t' ∈ oneLeaderTimes ρ ω → leaders ρ (pathState t' ω) = {k} → ¬t ≤ t' := by
    intro j _ k hk hjk heq t ht htO htj t' ht' htO' htk' htt
    obtain ⟨j', hlead', -, -⟩ := hexc t htO
    have hβ : excursionEnd ρ ω t ≤ t' := not_lt.1 fun h ↦ hjk (Set.singleton_injective
      ((htj.symm.trans (hlead' t (mem_connectedComponentIn htO))).trans
        ((hlead' t' (mem_component_of_lt_excursionEnd htO htt h)).symm.trans htk')))
    have hβ1 := hβ.trans_lt htO'.2.1
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := (1 : I)))
      (windowTime (u i) (ζ i)).continuous.continuousOn
      (show excursionEnd ρ ω t ∈ Set.Icc (windowTime (u i) (ζ i) 0) (windowTime (u i) (ζ i) 1) by
        rw [windowTime_zero]
        exact ⟨ht.1.trans (le_excursionEnd htO), hβ.trans ht'.2⟩)
    have hd := hstay r
    rw [hr] at hd
    have hβJ := hfull t htO hβ1 ((hδs _ hd).1.trans hlead.subset)
    exact hends t htO j htj hβ1 k (hβJ ▸ hk) hjk.symm (heq _ (hωS t htO hβ1 hβJ) hd)
  obtain ⟨t, ht, htO, htj⟩ := hpull j hωU.1
  obtain ⟨t', ht', htO', htk⟩ := hpull k hωU.2
  rcases le_total t t' with h | h
  · exact hfirst j hj k hk hjk heq t ht htO htj t' ht' htO' htk h
  · exact hfirst k hk j hj hjk.symm (fun s hs hd ↦ (heq s hs hd).symm) t' ht' htO' htk t ht htO htj
      h

/-- If `V_{K-1} < V_K` then `V_K < W_K` [INC-P017, proof of Theorem `thm:strict`, Step 1]. -/
lemma value_lt_anytimeValue_of_lt (hV : value (Fin (Fintype.card α - 1)) < value α) :
    value α < anytimeValue α := by
  by_contra! hle
  have htop : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  obtain ⟨⟨Q, hQ, hQW⟩, -⟩ := value_attained (α := α)
  have hrisk : ∀ t : I, 0 < t → ∀ h : α → ℝ, riskAt (rescaleHalfLine α 1 Q) h t ≤
      (value α).toNNReal * ENNReal.ofReal √(t : ℝ) := fun t ht h ↦ by
    have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (unitInterval.coe_pos.2 ht)
    rw [ENNReal.coe_toNNReal htop, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hs).ne'
      ENNReal.ofReal_ne_top]
    have hpos : 0 < unitToHalfLine 1 t := by
      rw [← NNReal.coe_pos, coe_unitToHalfLine, NNReal.coe_one, one_mul]
      exact unitInterval.coe_pos.2 ht
    have h1 := riskAt_div_sqrt_rescaleHalfLine one_pos Q h t
    rw [NNReal.coe_one, Real.sqrt_one, one_smul] at h1
    rw [← h1]
    refine le_trans ?_ (hQW.trans_le hle)
    exact le_iSup₂_of_le (unitToHalfLine 1 t) hpos (le_iSup (fun h ↦
      riskAt Q h (unitToHalfLine 1 t) / ENNReal.ofReal √(unitToHalfLine 1 t : ℝ≥0)) h)
  obtain ⟨Q', hQ', hQV⟩ := invariant_policy (isLimitPolicy_rescaleHalfLine hQ one_pos) hrisk
  exact not_isGoodPolicy ⟨hV, hQ', fun t ht h ↦
    (hQV t ht h).trans_eq (by rw [ENNReal.coe_toNNReal htop])⟩

end Good

/-- `V_K < W_K` for the arms `Fin K`, `K ≥ 2`, by induction on `K` [INC-P017, proof of Theorem
`thm:strict`, Step 1]. -/
lemma value_fin_lt_anytimeValue (n : ℕ) :
    value (Fin (n + 2)) < anytimeValue (Fin (n + 2)) := by
  induction n with
  | zero =>
    refine value_lt_anytimeValue_of_lt ?_
    have h1 : value (Fin (Fintype.card (Fin (0 + 2)) - 1)) = 0 :=
      value_eq_zero_of_subsingleton (α := Fin 1)
    rw [h1]
    exact (value_bounds (α := Fin (0 + 2))).1
  | succ n ih =>
    by_cases hV : value (Fin (n + 2)) < value (Fin (n + 1 + 2))
    · exact value_lt_anytimeValue_of_lt (by rw [Fintype.card_fin]; exact hV)
    · refine (not_lt.1 hV).trans_lt (ih.trans_le
        (anytimeValue_le_of_surjective (f := Function.invFun (Fin.castSucc (n := n + 2))) ?_))
      exact Function.invFun_surjective (Fin.castSucc_injective _)

/-- [INC-P017, Theorem `thm:strict`; Theorem `thm:main`(iii), first claim] **The price of an unknown
horizon is strict**: for every `K ≥ 2`, `W_K > V_K`. The frozen statement
`Incognita.Statements.P017.strict`. -/
theorem strict
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α <
      Incognita.StochasticBandits.LimitGame.anytimeValue α := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := α))
  let e : α ≃ Fin (n + 2) := Fintype.equivFinOfCardEq hn
  exact (value_le_of_surjective e.symm.surjective).trans_lt
    ((value_fin_lt_anytimeValue n).trans_le (anytimeValue_le_of_surjective e.surjective))

end Incognita.P017
