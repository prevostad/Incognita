/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourInvariant
public import Incognita.StochasticBandits.PosteriorStates
public import LMLExplore.OnlineLearning.AdaHedge

/-! # Checks of the invariant policies, the posterior states and the leaders

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.PosteriorStates`
[INC-P017, Definitions `def:invariant`, `def:bayes`, `def:state`, `def:leaders`, `def:excursion`].

## Main statements

* `exists_isInvariantPolicy` (witness, from [INC-P001, Proposition `prop:four`(c)]).
* `measurable_clock_invariantFiltration`, `measurable_pathState_invariantFiltration`,
  `measurable_invariantLikelihood_invariantFiltration` (known cases: the clocks, `st(u)` and
  `Λ_g(u)` are `𝒥`-adapted), `inf_iInf_invariants_le_invariantFiltration` (relation to Mathlib's
  `MeasurableSpace.invariants`), `not_measurableSet_invariantFiltration` (exclusion: `{X_k(1) > 0}`
  is not an invariant event).
* `empiricalMean_shiftMap`, `invariantLikelihood_shiftMap`, `pathState_shiftMap` (known cases:
  `X̄(u) ∘ Φ_c = X̄(u) + c`, and `Λ_g(u)` and `st(u)` do not change), `stateLikelihood_pathState`
  (known case: `Λ_g(st(u))` is `Λ_g(u)`), `pathState_mem_stateSpace` (witness).
* `isExchangeablePrior_dirac_zero` (witness), `not_isExchangeablePrior_dirac` (exclusion),
  `scaledPrior_one`, `IsExchangeablePrior.scaledPrior`, `bayesValue_le_invariantBayesValue` (known
  cases).
* `postMean_perm`, `postDispersion_perm`, `leaders_nonempty`, `leaders_eq_univ` (known cases:
  relabelling the arms relabels the posterior means and dispersions, there is a leader, and when all
  the arms have the same data they are all leaders), `oneLeaderTimes_eq_empty` (exclusion: the zero
  prior never has one leader), `coe_leaders_neg_postMean` (relation to LMLExplore's `leaders`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-! ### Invariant policies, events and likelihoods -/

/-- **Witness**: there is an invariant policy. -/
lemma exists_isInvariantPolicy [Nontrivial α] [DecidableEq α] :
    ∃ Q : Measure (Omega α), IsInvariantPolicy α Q :=
  let ⟨Q, hQ, hinv, _⟩ := P001.exists_translate_invariant_le_value (α := α)
  ⟨Q, hQ, hinv⟩

/-- A function that is measurable for `𝓕_u`, and invariant by the maps `Φ_c` at the points of the
paper's `Ω`, is measurable for `𝒥_u`. -/
lemma measurable_invariantFiltration {β : Type*} [MeasurableSpace β] {u : I} {f : Omega α → β}
    (hf : Measurable[filtration α u] f)
    (h : ∀ c ω, ω.1 0 = 0 → ω.2 ∈ allocations α → f (shiftMap α c ω) = f ω) :
    Measurable[invariantFiltration α u] f := fun A hA ↦
  ⟨hf hA, fun c ω h0 hω ↦ by rw [Set.mem_preimage, h c ω h0 hω, Set.mem_preimage]⟩

/-- The coordinate `(X(u), τ(u))` is measurable for `𝓕_u`. -/
lemma measurable_coord_filtration (u : I) :
    Measurable[filtration α u] fun ω : Omega α ↦ (ω.1 u, ω.2 u) :=
  (Filtration.stronglyAdapted_natural (fun t ↦ (measurable_coord α t).stronglyMeasurable)
    u).measurable

/-- **Known case**: the clocks are adapted to the invariant σ-algebras. -/
lemma measurable_clock_invariantFiltration (u : I) (k : α) :
    Measurable[invariantFiltration α u] fun ω : Omega α ↦ ω.2 u k :=
  measurable_invariantFiltration
    (((measurable_pi_apply k).comp measurable_snd).comp (measurable_coord_filtration u))
    fun _ _ _ _ ↦ rfl

/-- The events of `𝓕_u` that every `Φ_c` leaves invariant on the whole space of paths (Mathlib's
`MeasurableSpace.invariants`) are in `𝒥_u`, which asks the invariance on the paper's `Ω` only. -/
lemma inf_iInf_invariants_le_invariantFiltration (u : I) :
    filtration α u ⊓ ⨅ c, MeasurableSpace.invariants (shiftMap α c) ≤ invariantFiltration α u := by
  intro F hF
  obtain ⟨hu, hF⟩ := MeasurableSpace.measurableSet_inf.1 hF
  exact ⟨hu, fun c ω _ _ ↦ Set.ext_iff.1 (MeasurableSpace.measurableSet_iInf.1 hF c).2 ω⟩

/-- **Exclusion**: `{X_k(1) > 0}` is not an invariant event. -/
lemma not_measurableSet_invariantFiltration (k : α) :
    ¬ MeasurableSet[invariantFiltration α 1] {ω : Omega α | 0 < ω.1 1 k} := by
  classical
  rintro ⟨-, h⟩
  have := (h 1 (0, singleArm α k) rfl (singleArm_mem_allocations α k)).1
    (by simp [shiftMap, singleArm])
  simp at this

/-- **Known case**: `X̄(u) ∘ Φ_c = X̄(u) + c` on the allocations, for `u > 0`. -/
lemma empiricalMean_shiftMap {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (c : ℝ) : empiricalMean u (shiftMap α c ω) = empiricalMean u ω + c := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  simp [empiricalMean, shiftMap, Finset.sum_add_distrib, ← Finset.mul_sum, hω.2.2 u]
  field_simp

/-- **Known case**: the state of a path does not change when a constant is added to all the
rewards. -/
lemma pathState_shiftMap {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α) (c : ℝ) :
    pathState u (shiftMap α c ω) = pathState u ω := by
  refine Prod.ext (funext fun k ↦ ?_) rfl
  simp only [pathState, empiricalMean_shiftMap hu hω]
  simp only [shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Known case** [INC-P017, after Definition `def:state`]: `Λ_g(st(u))` is the `Λ_g(u)` of
`(eq:Lambda)`. -/
lemma stateLikelihood_pathState {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (g : α → ℝ) : stateLikelihood g (pathState u ω) = invariantLikelihood g u ω := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  have hs : ∑ k, ω.2 u k = u := hω.2.2 u
  have key : ∀ m : ℝ, ∑ k, ω.2 u k * (g k - m) ^ 2 =
      ∑ k, ω.2 u k * g k ^ 2 - 2 * m * ∑ k, ω.2 u k * g k + m ^ 2 * u := fun m ↦ by
    rw [← hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [stateLikelihood, invariantLikelihood, pathState, clockMean, key, hs]
  congr 3
  field_simp
  ring

/-- **Known case**: `Λ_g(u)` does not change when a constant is added to all the rewards. -/
lemma invariantLikelihood_shiftMap {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (c : ℝ) (g : α → ℝ) :
    invariantLikelihood g u (shiftMap α c ω) = invariantLikelihood g u ω := by
  rw [← stateLikelihood_pathState hu hω, ← stateLikelihood_pathState (ω := shiftMap α c ω) hu hω,
    pathState_shiftMap hu hω]

/-- **Known case** [INC-P017, Definition `def:state`]: the state `st(u)` is measurable for
`𝒥_u`. -/
lemma measurable_pathState_invariantFiltration (u : I) :
    Measurable[invariantFiltration α u] (pathState (α := α) u) := by
  refine measurable_invariantFiltration ?_ fun c ω h0 hω ↦ ?_
  · have hg : Measurable fun p : (α → ℝ) × (α → ℝ) ↦
        ((fun k ↦ p.1 k - p.2 k * ((u : ℝ)⁻¹ * ∑ j, p.1 j), p.2) : (α → ℝ) × (α → ℝ)) := by
      fun_prop
    exact hg.comp (measurable_coord_filtration u)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [pathState, shiftMap, h0, hω.2.1]
    · exact pathState_shiftMap (unitInterval.pos_iff_ne_zero.2 hu) hω c

/-- **Known case** [INC-P017, Lemma `lem:flat`(i)]: `Λ_g(u)` is measurable for `𝒥_u`, as the
martingale property of `(Λ_g(u))_u` for `𝒥` requires. -/
lemma measurable_invariantLikelihood_invariantFiltration (g : α → ℝ) (u : I) :
    Measurable[invariantFiltration α u] (invariantLikelihood g u) := by
  refine measurable_invariantFiltration ?_ fun c ω h0 hω ↦ ?_
  · have hg : Measurable fun p : (α → ℝ) × (α → ℝ) ↦
        Real.exp (∑ k, g k * (p.1 k - p.2 k * ((u : ℝ)⁻¹ * ∑ j, p.1 j)) -
          (∑ k, p.2 k * g k ^ 2 - (u : ℝ)⁻¹ * (∑ k, p.2 k * g k) ^ 2) / 2) := by
      fun_prop
    exact hg.comp (measurable_coord_filtration u)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [invariantLikelihood, shiftMap, h0, hω.2.1]
    · exact invariantLikelihood_shiftMap (unitInterval.pos_iff_ne_zero.2 hu) hω c g

/-- **Witness**: the state of a path at a positive time is a state as soon as all the clocks are
positive. -/
lemma pathState_mem_stateSpace {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (hpos : ∀ k, 0 < ω.2 u k) : pathState u ω ∈ stateSpace α := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  refine ⟨?_, hpos, (hω.2.2 u).trans_le u.property.2⟩
  simp [pathState, Finset.sum_sub_distrib, ← Finset.sum_mul, hω.2.2 u, empiricalMean, hu']

/-! ### Priors -/

omit [Fintype α] in
/-- The permutations of the coordinates of `ℝ^K` are measurable. -/
lemma measurable_perm_coord (e : Equiv.Perm α) : Measurable fun (g : α → ℝ) k ↦ g (e k) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (e k)

/-- **Witness**: the point mass at `0`. -/
lemma isExchangeablePrior_dirac_zero : IsExchangeablePrior (Measure.dirac (0 : α → ℝ)) :=
  ⟨by simp [ae_dirac_eq], mem_exchangeableLaws.2 fun e ↦ by
    rw [Measure.map_dirac' (measurable_perm_coord e)]; rfl⟩

/-- **Exclusion**: the point mass at an instance with two different coordinates is not
exchangeable. -/
lemma not_isExchangeablePrior_dirac {g : α → ℝ} {i k : α} (h : g i ≠ g k) :
    ¬ IsExchangeablePrior (Measure.dirac g) := by
  classical
  intro hρ
  have h1 := hρ.map_perm (Equiv.swap i k)
  rw [Measure.map_dirac' (measurable_perm_coord _), dirac_eq_dirac_iff] at h1
  exact h (by simpa using (congrFun h1 i).symm)

omit [Fintype α] in
/-- **Known case**: `ρ_1 = ρ`. -/
lemma scaledPrior_one (ρ : Measure (α → ℝ)) : scaledPrior 1 ρ = ρ := by
  simp [scaledPrior]

/-- **Known case**: `ρ_t` is exchangeable when `ρ` is. -/
lemma IsExchangeablePrior.scaledPrior {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ) (t : ℝ) :
    IsExchangeablePrior (scaledPrior t ρ) := by
  refine ⟨?_, ProbabilityTheory.mem_exchangeableLaws.2 fun e ↦ ?_⟩
  · refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
      (hρ.ae_sum_eq_zero.mono fun g hg ↦ ?_)
    simp [← Finset.mul_sum, hg]
  · rw [LimitGame.scaledPrior, Measure.map_map (measurable_perm_coord e) (by fun_prop)]
    nth_rw 2 [← hρ.map_perm e]
    rw [Measure.map_map (by fun_prop) (measurable_perm_coord e)]
    rfl

/-- **Known case**: `B_K(ρ) ≤ b(ρ)`, since `b(ρ)` is a minimum over fewer policies. -/
lemma bayesValue_le_invariantBayesValue [DecidableEq α] (ρ : Measure (α → ℝ)) :
    bayesValue α ρ ≤ invariantBayesValue α ρ :=
  le_iInf₂ fun Q hQ ↦ iInf₂_le (f := fun (Q : Measure (Omega α)) (_ : IsLimitPolicy α Q) ↦
    ∫⁻ h, risk α Q h ∂ρ) Q hQ.isLimitPolicy

/-! ### Posterior means and leaders -/

/-- Relabelling the arms of the instance and of the state does not change `ḡ`. -/
lemma clockMean_perm (e : Equiv.Perm α) (g : α → ℝ) (s : (α → ℝ) × (α → ℝ)) :
    clockMean (fun k ↦ g (e k)) (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) = clockMean g s := by
  simp only [clockMean, Equiv.sum_comp e s.2, Equiv.sum_comp e fun k ↦ s.2 k * g k]

/-- Relabelling the arms of the instance and of the state does not change the likelihood. -/
lemma stateLikelihood_perm (e : Equiv.Perm α) (g : α → ℝ) (s : (α → ℝ) × (α → ℝ)) :
    stateLikelihood (fun k ↦ g (e k)) (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) =
      stateLikelihood g s := by
  simp only [stateLikelihood, clockMean_perm, Equiv.sum_comp e fun k ↦ g k * s.1 k,
    Equiv.sum_comp e fun k ↦ s.2 k * (g k - clockMean g s) ^ 2]

/-- **Known case**: for an exchangeable prior, relabelling the arms of the state relabels the
posterior means. -/
lemma postMean_perm {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ) (t : ℝ)
    (e : Equiv.Perm α) (s : (α → ℝ) × (α → ℝ)) (k : α) :
    postMean ρ t (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) k = postMean ρ t s (e k) := by
  have hmeas : Measurable fun g : α → ℝ ↦
      g k * stateLikelihood g (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) := by
    unfold stateLikelihood clockMean
    fun_prop
  rw [postMean, ← (hρ.scaledPrior t).map_perm e,
    integral_map (measurable_perm_coord e).aemeasurable hmeas.aestronglyMeasurable, postMean]
  simp only [stateLikelihood_perm]

/-- **Known case**: for an exchangeable prior, relabelling the arms of the state relabels the
posterior dispersions. -/
lemma postDispersion_perm {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ) (t : ℝ)
    (e : Equiv.Perm α) (s : (α → ℝ) × (α → ℝ)) (k : α) :
    postDispersion ρ t (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) k = postDispersion ρ t s (e k) := by
  have hmeas : Measurable fun g : α → ℝ ↦
      (g k - clockMean g (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k))) ^ 2 *
        stateLikelihood g (fun k ↦ s.1 (e k), fun k ↦ s.2 (e k)) := by
    unfold stateLikelihood clockMean
    fun_prop
  rw [postDispersion, ← (hρ.scaledPrior t).map_perm e,
    integral_map (measurable_perm_coord e).aemeasurable hmeas.aestronglyMeasurable, postDispersion]
  simp only [stateLikelihood_perm, clockMean_perm]

/-- **Known case**: the leaders at a state are LMLExplore's leaders (the arms of minimal cumulative
loss) for the losses `-m_k(|a|, s)`. -/
lemma coe_leaders_neg_postMean (ρ : Measure (α → ℝ)) (s : (α → ℝ) × (α → ℝ)) :
    (LMLExplore.OnlineLearning.leaders fun k ↦ -postMean ρ (∑ i, s.2 i) s k : Set α) =
      leaders ρ s := by
  ext k
  simp [leaders]

/-- **Known case**: there is a leader at every state. -/
lemma leaders_nonempty [Nonempty α] (ρ : Measure (α → ℝ)) (s : (α → ℝ) × (α → ℝ)) :
    (leaders ρ s).Nonempty :=
  let ⟨k, hk⟩ := Finite.exists_max (postMean ρ (∑ i, s.2 i) s)
  ⟨k, hk⟩

/-- **Known case**: for an exchangeable prior, when all the arms have the same data they are all
leaders. With two arms or more, such a state is a tie. -/
lemma leaders_eq_univ {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ) (y a : ℝ) :
    leaders ρ (fun _ ↦ y, fun _ ↦ a) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun k j ↦ le_of_eq ?_
  simpa using (postMean_perm hρ (∑ _ : α, a) (Equiv.swap j k) (fun _ ↦ y, fun _ ↦ a) k).symm

/-- **Exclusion**: with two arms or more, the zero prior never has exactly one leader. -/
lemma oneLeaderTimes_eq_empty [Nontrivial α] (ω : Omega α) :
    oneLeaderTimes (0 : Measure (α → ℝ)) ω = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
  obtain ⟨-, -, k, hk⟩ := hu
  obtain ⟨j, hj⟩ := exists_ne k
  have : j ∈ leaders (0 : Measure (α → ℝ)) (pathState u ω) := fun i ↦ by
    simp [postMean, scaledPrior]
  rw [hk] at this
  exact hj this

end Incognita.StochasticBandits.LimitGame
