/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackEventsXOne
public import Incognita.P004.KInfEmpirical
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # P000: the probabilities of the stack events depend on the law of the stacks only

The events of [INC-P000, Definitions `def:evA`, `def:evC`, `def:amb`] are sets of outcomes
`X : α → ℕ → ℝ` of the reward stacks. Their probability is the same on any two spaces carrying
independent stacks with `X_(c,k) ∼ ν_c`, `ν_c` on `[0, 1]`. As `𝒦_inf` of an empirical law is only
known to be measurable for values in `[0, 1]`, the events are read on the clamped stacks
`max 0 (min 1 (X c k))`, which are almost surely the stacks.

* `measurable_dInf_clamp`: `X ↦ 𝒦_inf(ν̂_(a,n), μ)` on the clamped stack of `a` is measurable;
* `measurableSet_clamp_accurate`, `measurableSet_clamp_optExplored`,
  `measurableSet_clamp_exploredClimbs`, `measurableSet_clamp_lowDiv`, `measurableSet_clamp_highDiv`:
  the events, read on the clamped stacks, are measurable;
* `measure_stack_mem_eq_infinitePi`, `measure_stack_mem_eq`: the transfer between two spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P000

variable {α : Type*}

/-- For `μ ∈ [0, 1)`, `𝒦_inf(ν̂_(a,n), μ)`, the empirical law `ν̂_(a,n)` being that of the first `n`
values of the stack of `a` clamped to `[0, 1]`, is a measurable function of the stacks
([INC-P004, Lemma `lem:dualfacts`(c)]). -/
lemma measurable_dInf_clamp (a : α) (n : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    Measurable fun X : α → ℕ → ℝ ↦ dInf unitLaws ((n : ℝ≥0∞)⁻¹ •
      ∑ i ∈ Finset.range n, Measure.dirac (max 0 (min 1 (X a i)))) μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  let clamp : (α → ℕ → ℝ) → {y : Fin n → ℝ // ∀ l, y l ≤ 1} :=
    fun X ↦ ⟨fun l ↦ max 0 (min 1 (X a l)), fun _ ↦ max_le zero_le_one (min_le_left _ _)⟩
  have hclamp : Measurable clamp := Measurable.subtype_mk (by fun_prop)
  convert (P004.kinf_empirical_measurable hn μ).comp hclamp using 1
  funext X
  have h := P004.dInf_empirical_eq_dInf_unitLaws (m := 0) hμ0 hμ1 hn
    (x := fun l ↦ max 0 (min 1 (X a l))) (fun _ _ ↦ le_max_left _ _)
    (fun _ _ ↦ max_le zero_le_one (min_le_left _ _))
  simp only [sub_zero, div_one] at h
  rw [← h, Finset.sum_range]
  rfl

/-- The event `𝒜` (accurate means), read on the clamped stacks, is measurable. -/
lemma measurableSet_clamp_accurate [Countable α] [MeasurableSpace α] (ν : Kernel α ℝ) (ε U : ℝ) :
    MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ EvA.accurate ν ε U} := by
  simp only [EvA.accurate, Set.mem_ofPred_eq]
  exact measurableSet_setOfPred.2 (Measurable.forall fun c ↦ Measurable.forall fun n ↦
    measurable_const.imp (measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) measurable_const))))

/-- The event `𝒱⋆` (an optimal arm explored), read on the clamped stacks, is measurable. -/
lemma measurableSet_clamp_optExplored (a : α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z u : ℝ) :
    MeasurableSet
      {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ EvC.optExplored a r z u} := by
  simp only [EvC.optExplored, Set.mem_ofPred_eq]
  exact measurableSet_setOfPred.2 (Measurable.exists fun n ↦ measurable_const.and
    (measurable_const.and (measurableSet_setOfPred.1
      (measurableSet_le measurable_const ((measurable_dInf_clamp a n hr0 hr1).const_mul _)))))

/-- The event `𝒱^a` (`a` explored, then its mean climbs), read on the clamped stacks, is
measurable. -/
lemma measurableSet_clamp_exploredClimbs (a : α) {m ε : ℝ} (hr0 : 0 ≤ m + ε) (hr1 : m + ε < 1)
    (z u : ℝ) :
    MeasurableSet
      {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ EvC.exploredClimbs a m ε z u} := by
  simp only [EvC.exploredClimbs, Set.mem_ofPred_eq]
  exact measurableSet_setOfPred.2 (Measurable.exists fun n ↦ Measurable.exists fun n' ↦
    measurable_const.and (measurable_const.and (measurable_const.and
      ((measurableSet_setOfPred.1 (measurableSet_le measurable_const
        ((measurable_dInf_clamp a n hr0 hr1).const_mul _))).and
        (measurableSet_setOfPred.1 (measurableSet_le measurable_const (by fun_prop)))))))

/-- The event `ℒ` (low empirical divergence), read on the clamped stacks, is measurable. -/
lemma measurableSet_clamp_lowDiv (a : α) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (D u : ℝ) :
    MeasurableSet
      {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ EvA.lowDiv a μ D u} := by
  simp only [EvA.lowDiv, Set.mem_ofPred_eq]
  exact measurableSet_setOfPred.2 (Measurable.exists fun n ↦ measurable_const.and
    (measurableSet_setOfPred.1
      (measurableSet_lt (measurable_dInf_clamp a n hμ0 hμ1) measurable_const)))

/-- The event `𝒰` (high empirical divergence), read on the clamped stacks, is measurable. -/
lemma measurableSet_clamp_highDiv (a : α) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (K : ℝ≥0∞) (u : ℝ) :
    MeasurableSet
      {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ EvA.highDiv a μ K u} := by
  simp only [EvA.highDiv, Set.mem_ofPred_eq]
  exact measurableSet_setOfPred.2 (Measurable.exists fun n ↦ measurable_const.and
    (measurableSet_setOfPred.1
      (measurableSet_lt measurable_const (measurable_dInf_clamp a n hμ0 hμ1))))

/-- The union of two events measurable on the clamped stacks is so too. -/
lemma measurableSet_clamp_union {E F : Set (α → ℕ → ℝ)}
    (hE : MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ E})
    (hF : MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ F}) :
    MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ E ∪ F} :=
  hE.union hF

/-- The complement of an event measurable on the clamped stacks is so too. -/
lemma measurableSet_clamp_compl {E : Set (α → ℕ → ℝ)}
    (hE : MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ E}) :
    MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ Eᶜ} :=
  hE.compl

/-- [INC-P000, Definition `def:stacks`] The probability of an event `E` on independent reward stacks
`X_(c,k) ∼ ν_c`, `ν_c` on `[0, 1]`, is that of `E` read on the clamped coordinates under the
product law `⨂_(c,k) ν_c`. -/
lemma measure_stack_mem_eq_infinitePi [Countable α] [MeasurableSpace α] {ν : Kernel α ℝ}
    (hν : ∀ c, ν c ∈ unitLaws) {E : Set (α → ℕ → ℝ)}
    (hE : MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ E})
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : α → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (hlaw : ∀ c k, HasLaw (X c k) (ν c) P) :
    P {ω | (fun c k ↦ X c k ω) ∈ E} = Measure.infinitePi (fun p : α × ℕ ↦ ν p.1)
      {x | (fun c k ↦ max 0 (min 1 (x (c, k)))) ∈ E} := by
  have hX : AEMeasurable (fun ω (p : α × ℕ) ↦ X p.1 p.2 ω) P :=
    aemeasurable_pi_iff.2 fun p ↦ (hlaw p.1 p.2).aemeasurable
  have hm : MeasurableSet {x : α × ℕ → ℝ | (fun c k ↦ max 0 (min 1 (x (c, k)))) ∈ E} :=
    hE.preimage (f := fun (x : α × ℕ → ℝ) c k ↦ x (c, k)) (by fun_prop)
  rw [← (hindep.hasLaw_infinitePi (μ := fun p : α × ℕ ↦ ν p.1)
      (fun p ↦ hlaw p.1 p.2) hX).map_eq,
    Measure.map_apply_of_aemeasurable hX hm]
  -- almost surely the stacks are in `[0, 1]`, where the clamp is the identity
  have hae : ∀ᵐ ω ∂P, ∀ c k, X c k ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun c ↦ ae_all_iff.2 fun k ↦ ?_
    refine ae_of_ae_map (hlaw c k).aemeasurable ?_
    rw [(hlaw c k).map_eq]
    exact (hν c).2
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hae] with ω hω
  have h : (fun c k ↦ max 0 (min 1 (X c k ω))) = fun c k ↦ X c k ω := by
    funext c k
    rw [min_eq_right (hω c k).2, max_eq_right (hω c k).1]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, h]

/-- [INC-P000, Definition `def:stacks`] The probability of an event `E` on the reward stacks
depends on the law of the stacks only: it is the same on two spaces carrying independent stacks
with `X_(c,k) ∼ ν_c`, `ν_c` on `[0, 1]`, if `E` read on the clamped stacks is measurable. -/
lemma measure_stack_mem_eq [Countable α] [MeasurableSpace α] {ν : Kernel α ℝ}
    (hν : ∀ c, ν c ∈ unitLaws) {E : Set (α → ℕ → ℝ)}
    (hE : MeasurableSet {X : α → ℕ → ℝ | (fun c k ↦ max 0 (min 1 (X c k))) ∈ E})
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : α → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (hlaw : ∀ c k, HasLaw (X c k) (ν c) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {X' : α → ℕ → Ω' → ℝ}
    (hindep' : iIndepFun (fun p : α × ℕ ↦ X' p.1 p.2) P')
    (hlaw' : ∀ c k, HasLaw (X' c k) (ν c) P') :
    P {ω | (fun c k ↦ X c k ω) ∈ E} = P' {ω | (fun c k ↦ X' c k ω) ∈ E} := by
  rw [measure_stack_mem_eq_infinitePi hν hE hindep hlaw,
    measure_stack_mem_eq_infinitePi hν hE hindep' hlaw']

end Incognita.P000
