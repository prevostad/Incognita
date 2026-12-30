/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.RequestPath
public import TauCeti.Probability.Process.Filtration.NullAugmentation

/-! # P017, `thm:upper`: the times of the requests are stopping times

Step 1 of the proof of [INC-P017, Theorem `thm:upper`]: under a policy `Q` on `[0, ∞)`, the time
`θ_n` of the request `n` is a stopping time of the usual augmentation of the filtration, and the
arms and the numbers of requests up to the request `n` are measurable with respect to its past.

The induction is on the events `{c^n = c, T(c) < t}`, where `T(c)` is the time of the next request
for the fixed numbers `c` of requests: they are, up to a null set, events of `𝓕_t`.

## Main statements

* `isStoppingTime_requestTime`: `θ_n` is a stopping time.
* `measurable_request_of_le`: for `i ≤ n`, the numbers of requests before the request `i` and its
  arm are measurable with respect to the past of `θ_n`.
* `exists_measurable_stopped_arm`: the value of `X_k` when its clock is `min(r, τ_k(θ))` is
  measurable with respect to the past of a stopping time `θ`.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace

open scoped NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- The usual augmentation of a filtration on `[0, ∞)` is right-continuous, in the order of the
frozen statements (right limits, then null sets). -/
lemma isRightContinuous_rightCont_nullAugment {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) : (ℱ.rightCont.nullAugment P).IsRightContinuous := by
  have h : ℱ.rightCont.nullAugment P = (ℱ.nullAugment P).rightCont :=
    Filtration.ext (funext fun t ↦ (ℱ.rightCont_nullAugment_apply P t).symm)
  rw [h]
  infer_instance

/-- An event `E` is in the past of a finite stopping time `θ` of a right-continuous filtration as
soon as `E ∩ {θ < t}` is known at the time `t`, for every `t`. -/
lemma measurableSet_of_inter_lt {Ω : Type*} {m : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 m}
    [𝒢.IsRightContinuous] {θ : Ω → ℝ≥0} (hθ : IsStoppingTime 𝒢 fun ω ↦ (θ ω : WithTop ℝ≥0))
    {E : Set Ω} (h : ∀ t : ℝ≥0, MeasurableSet[𝒢 t] (E ∩ {ω | θ ω < t})) :
    MeasurableSet[hθ.measurableSpace] E := by
  have h2 : ∀ t : ℝ≥0, MeasurableSet[𝒢 t] (E ∩ {ω | (θ ω : WithTop ℝ≥0) ≤ t}) := fun t ↦ by
    rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝒢), Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro s hs
    have hsub : E ∩ {ω | (θ ω : WithTop ℝ≥0) ≤ t} =
        (E ∩ {ω | θ ω < s}) ∩ {ω | (θ ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      exact ⟨fun hω ↦ ⟨⟨hω.1, (WithTop.coe_le_coe.1 hω.2).trans_lt hs⟩, hω.2⟩,
        fun hω ↦ ⟨hω.1.1, hω.2⟩⟩
    rw [hsub]
    exact (h s).inter (𝒢.mono hs.le _ (hθ t))
  refine ⟨?_, h2⟩
  have hE : E = ⋃ n : ℕ, E ∩ {ω | (θ ω : WithTop ℝ≥0) ≤ (n : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left,
      WithTop.coe_le_coe]
    exact ⟨fun hω ↦ ⟨hω, exists_nat_ge _⟩, fun hω ↦ hω.1⟩
  rw [hE]
  exact @MeasurableSet.iUnion _ _ (⨆ t, 𝒢 t) _ _ fun n ↦ le_iSup 𝒢 (n : ℝ≥0) _ (h2 n)

section Requests

variable {α : Type*} [Fintype α] {Q : Measure (OmegaHalfLine α)}

/-- The clocks and the arms at a time `s ≤ t` are known at the time `t`. -/
lemma measurable_coord_halfLineFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[halfLineFiltration α t] fun ω : OmegaHalfLine α ↦ (ω.1 s, ω.2 s) :=
  ((Filtration.stronglyAdapted_natural fun t ↦
    (measurable_coord_halfLine α t).stronglyMeasurable) s).measurable.mono
      ((halfLineFiltration α).mono hst) le_rfl

/-- The clocks and the arms at the time `t` are known at the time `t` for the usual augmentation. -/
lemma measurable_coord_nullAugment (Q : Measure (OmegaHalfLine α)) (t : ℝ≥0) :
    Measurable[(halfLineFiltration α).rightCont.nullAugment Q t]
      fun ω : OmegaHalfLine α ↦ (ω.1 t, ω.2 t) :=
  (measurable_coord_halfLineFiltration le_rfl).mono
    (((halfLineFiltration α).le_rightCont t).trans (Filtration.le_nullAugment _ Q t)) le_rfl

/-- The arms and the clocks at a stopping time are in its past. -/
lemma measurable_stopped_coord {θ : OmegaHalfLine α → ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (θ ω : WithTop ℝ≥0)) :
    Measurable[hθ.measurableSpace] fun ω ↦ (ω.1 (θ ω), ω.2 (θ ω)) :=
  measurable_stoppedValue (StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t ↦ (measurable_coord_nullAugment Q t).stronglyMeasurable) fun ω ↦ by fun_prop) hθ

variable [LinearOrder α] [Nonempty α]

/-- For fixed numbers `c` of requests, the event that the next request is before the time `t`, and
that its arm is `a`, is known at the time `t`. -/
lemma measurableSet_requestTime_lt_nextArm (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α)
    (M : ℕ → ℕ) (c : α → ℕ) (a : α) (t : ℝ≥0) :
    MeasurableSet[(halfLineFiltration α).rightCont.nullAugment Q t]
      {ω | requestTime M c ω.2 < t ∧ nextArm M c ω.2 = a} := by
  classical
  let g : (α → Prop) → α := fun P ↦
    if h : (Finset.univ.filter P).Nonempty then (Finset.univ.filter P).min' h
    else Classical.arbitrary α
  -- the levels exceeded at the times of a dense sequence that are less than `t`
  let P : OmegaHalfLine α → ℕ → α → Prop := fun ω i k ↦
    denseSeq ℝ≥0 i < t ∧ (M (c k) : ℝ) < ω.2 (denseSeq ℝ≥0 i) k
  have hP : Measurable[halfLineFiltration α t] P := by
    refine @Measurable.of_eval _ _ _ (halfLineFiltration α t) _ _ fun i ↦
      @Measurable.of_eval _ _ _ (halfLineFiltration α t) _ _ fun k ↦ ?_
    by_cases hi : denseSeq ℝ≥0 i < t
    · have h : Measurable fun q : (α → ℝ) × (α → ℝ) ↦ (M (c k) : ℝ) < q.2 k :=
        measurableSet_setOfPred.1 (measurableSet_lt measurable_const (by fun_prop))
      simp only [P, hi, true_and]
      exact h.comp (measurable_coord_halfLineFiltration hi.le)
    · simp only [P, hi, false_and]
      exact measurable_const
  let R : (ℕ → α → Prop) → α → Prop := fun p k ↦ ∀ i, (∃ j, p i j) → p i k
  have hE : MeasurableSet {p : ℕ → α → Prop | (∃ i j, p i j) ∧ g (R p) = a} :=
    (measurableSet_setOfPred.2 (by fun_prop)).inter
      ((by fun_prop : Measurable R) (Set.toFinite {q | g q = a}).measurableSet)
  refine (Filtration.measurableSet_nullAugment_iff _ _ _ _).2
    ⟨_, (halfLineFiltration α).le_rightCont t _ (hP hE), ?_⟩
  · filter_upwards [hQ] with ω hω
    have hT : requestTime M c ω.2 < t ↔ ∃ i j, P ω i j := by
      constructor
      · intro h
        obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (exists_level_lt hω M c) h
        have hopen : IsOpen {t | ∃ k, (M (c k) : ℝ) < ω.2 t k} := by
          simp only [Set.ofPred_exists]
          exact isOpen_iUnion fun k ↦ isOpen_lt continuous_const (by fun_prop)
        obtain ⟨i, hi, hit⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open (hopen.inter isOpen_Iio)
          ⟨s, hs, hst⟩
        exact ⟨i, hi.imp fun _ h ↦ ⟨hit, h⟩⟩
      · rintro ⟨i, j, hit, hj⟩
        exact (csInf_le' (s := {t | ∃ k, (M (c k) : ℝ) < ω.2 t k}) ⟨j, hj⟩).trans_lt hit
    change (_ ∧ _) ↔ ((∃ i j, P ω i j) ∧ g (R (P ω)) = a)
    rw [hT]
    refine and_congr_right fun ⟨i₀, hi₀⟩ ↦ ?_
    have hR : Finset.univ.filter (R (P ω)) = requestedArms M c ω.2 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_requestedArms_iff hω]
      refine ⟨fun h i ⟨j, hj⟩ ↦ ?_, fun h i ⟨j, hj⟩ ↦ ⟨hj.1, h i ⟨j, hj.2⟩⟩⟩
      rcases lt_or_ge (denseSeq ℝ≥0 i) t with hit | hit
      · exact (h i ⟨j, hit, hj⟩).2
      · exact (h i₀ hi₀).2.trans_le (hω.1 k ((h i₀ hi₀).1.le.trans hit))
    simp only [g, nextArm, hR]

/-- For fixed numbers `c` of requests, the event that the next request is before the time `t` is
known at the time `t`. -/
lemma measurableSet_requestTime_lt (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α)
    (M : ℕ → ℕ) (c : α → ℕ) (t : ℝ≥0) :
    MeasurableSet[(halfLineFiltration α).rightCont.nullAugment Q t]
      {ω | requestTime M c ω.2 < t} := by
  convert! @MeasurableSet.iUnion _ _ ((halfLineFiltration α).rightCont.nullAugment Q t) _ _
    fun a ↦ measurableSet_requestTime_lt_nextArm hQ M c a t using 1
  ext ω
  simp

/-- The event that the numbers of requests before the request `n` are `c`, and that this request is
before the time `t`, is known at the time `t`. -/
lemma measurableSet_requestCounts_eq (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α) {M : ℕ → ℕ}
    (hM : Monotone M) (n : ℕ) (c : α → ℕ) (t : ℝ≥0) :
    MeasurableSet[(halfLineFiltration α).rightCont.nullAugment Q t]
      {ω | requestCounts M ω.2 n = c ∧ requestTime M c ω.2 < t} := by
  induction n generalizing c with
  | zero =>
    by_cases hc : (0 : α → ℕ) = c
    · simpa only [requestCounts, hc, true_and] using measurableSet_requestTime_lt hQ M c t
    · simp [requestCounts, hc]
  | succ n ih =>
    have hset : {ω : OmegaHalfLine α | requestCounts M ω.2 (n + 1) = c ∧
        requestTime M c ω.2 < t} =ᵐ[Q] (⋃ q : (α → ℕ) × α, ⋃ _ : q.1 + Pi.single q.2 1 = c,
          {ω | requestCounts M ω.2 n = q.1 ∧ requestTime M q.1 ω.2 < t} ∩
            {ω | requestTime M q.1 ω.2 < t ∧ nextArm M q.1 ω.2 = q.2}) ∩
              {ω | requestTime M c ω.2 < t} := by
      filter_upwards [hQ] with ω hω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine and_congr_left fun hlt ↦ ⟨fun h ↦ ?_, ?_⟩
      · have hle : requestTime M (requestCounts M ω.2 n) ω.2 < t :=
          (requestTime_mono hω hM (h ▸ requestCounts_mono M ω.2 n.le_succ)).trans_lt hlt
        exact ⟨(requestCounts M ω.2 n, nextArm M (requestCounts M ω.2 n) ω.2), h,
          ⟨rfl, hle⟩, hle, rfl⟩
      · rintro ⟨q, hq, ⟨h1, -⟩, -, h2⟩
        rw [requestCounts, h1, h2, hq]
    have h := (@MeasurableSet.iUnion _ _ ((halfLineFiltration α).rightCont.nullAugment Q t) _ _
      fun q : (α → ℕ) × α ↦ @MeasurableSet.iUnion _ _
        ((halfLineFiltration α).rightCont.nullAugment Q t) _ _ fun _ : q.1 + Pi.single q.2 1 = c ↦
          (ih q.1).inter (measurableSet_requestTime_lt_nextArm hQ M q.1 q.2 t)).inter
            (measurableSet_requestTime_lt hQ M c t)
    rw [Filtration.nullAugment_apply] at h ⊢
    exact EventuallyMeasurableSet.congr h hset

/-- The event that the request `n` is before the time `t` is known at the time `t`. -/
lemma measurableSet_requestTime_requestCounts_lt (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α)
    {M : ℕ → ℕ} (hM : Monotone M) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet[(halfLineFiltration α).rightCont.nullAugment Q t]
      {ω | requestTime M (requestCounts M ω.2 n) ω.2 < t} := by
  convert! @MeasurableSet.iUnion _ _ ((halfLineFiltration α).rightCont.nullAugment Q t) _ _
    fun c ↦ measurableSet_requestCounts_eq hQ hM n c t using 1
  ext ω
  simp

/-- **The times of the requests are stopping times** of the usual augmentation [INC-P017, proof of
Theorem `thm:upper`, Step 1]. -/
lemma isStoppingTime_requestTime (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α) {M : ℕ → ℕ}
    (hM : Monotone M) (n : ℕ) :
    IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (requestTime M (requestCounts M ω.2 n) ω.2 : WithTop ℝ≥0) := by
  have := isRightContinuous_rightCont_nullAugment (halfLineFiltration α) Q
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ ?_
  simpa only [WithTop.coe_lt_coe] using measurableSet_requestTime_requestCounts_lt hQ hM n t

/-- **The past requests are known at the time of a request** [INC-P017, proof of Theorem
`thm:upper`, Step 1]: for `i ≤ n`, the numbers of requests before the request `i`, and its arm, are
measurable with respect to the past of the time of the request `n`. -/
lemma measurable_request_of_le [MeasurableSpace α]
    (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α) {M : ℕ → ℕ}
    (hM : Monotone M) {i n : ℕ} (hin : i ≤ n) :
    Measurable[(isStoppingTime_requestTime hQ hM n).measurableSpace]
      fun ω ↦ (requestCounts M ω.2 i, nextArm M (requestCounts M ω.2 i) ω.2) := by
  have := isRightContinuous_rightCont_nullAugment (halfLineFiltration α) Q
  refine @measurable_to_countable' _ _ _ _
    (isStoppingTime_requestTime hQ hM n).measurableSpace _ fun q ↦ ?_
  refine measurableSet_of_inter_lt (isStoppingTime_requestTime hQ hM n) fun t ↦ ?_
  have hset : ((fun ω : OmegaHalfLine α ↦ (requestCounts M ω.2 i,
      nextArm M (requestCounts M ω.2 i) ω.2)) ⁻¹' {q} ∩
        {ω | requestTime M (requestCounts M ω.2 n) ω.2 < t} : Set (OmegaHalfLine α)) =ᵐ[Q]
      ({ω | requestCounts M ω.2 i = q.1 ∧ requestTime M q.1 ω.2 < t} ∩
        {ω | requestTime M q.1 ω.2 < t ∧ nextArm M q.1 ω.2 = q.2}) ∩
          {ω | requestTime M (requestCounts M ω.2 n) ω.2 < t} := by
    filter_upwards [hQ] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.ext_iff]
    refine and_congr_left fun hlt ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      have hi := (requestTime_requestCounts_mono hω hM hin).trans_lt hlt
      simp only [h1] at h2 hi
      exact ⟨⟨h1, hi⟩, hi, h2⟩
    · rintro ⟨⟨h1, -⟩, -, h2⟩
      exact ⟨h1, h1 ▸ h2⟩
  have h := ((measurableSet_requestCounts_eq hQ hM i q.1 t).inter
    (measurableSet_requestTime_lt_nextArm hQ M q.1 q.2 t)).inter
      (measurableSet_requestTime_requestCounts_lt hQ hM n t)
  rw [Filtration.nullAugment_apply] at h ⊢
  exact EventuallyMeasurableSet.congr h hset

/-- The numbers of requests after the request `n` are known at the time of this request. -/
lemma measurable_requestCounts_succ [MeasurableSpace α] [MeasurableSingletonClass α]
    (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α) {M : ℕ → ℕ} (hM : Monotone M) (n : ℕ) :
    Measurable[(isStoppingTime_requestTime hQ hM n).measurableSpace]
      fun ω ↦ requestCounts M ω.2 (n + 1) := by
  simp only [requestCounts]
  exact (measurable_of_countable fun q : (α → ℕ) × α ↦ q.1 + Pi.single q.2 1).comp
    (measurable_request_of_le (i := n) hQ hM le_rfl)

end Requests

/-- **The part of an arm read before a stopping time** `θ` is in its past: the value of `X_k` at a
time when its clock is `min(r, τ_k(θ))`. -/
lemma exists_measurable_stopped_arm {α : Type*} [Fintype α] {Q : Measure (OmegaHalfLine α)}
    (hQ : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α) {θ : OmegaHalfLine α → ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (θ ω : WithTop ℝ≥0)) (k : α) (r : ℝ≥0) :
    ∃ U : OmegaHalfLine α → ℝ, Measurable[hθ.measurableSpace] U ∧
      ∀ᵐ ω ∂Q, ∃ t, U ω = ω.1 t k ∧ ω.2 t k = min (r : ℝ) (ω.2 (θ ω) k) := by
  classical
  -- the first time at which the clock reaches the level, if it is before `θ`
  let T : OmegaHalfLine α → ℝ≥0 := fun ω ↦
    if (r : ℝ) ≤ ω.2 (θ ω) k then sInf {t | (r : ℝ) ≤ ω.2 t k} else θ ω
  have hmem : ∀ ω : OmegaHalfLine α, (r : ℝ) ≤ ω.2 (θ ω) k →
      (r : ℝ) ≤ ω.2 (sInf {t | (r : ℝ) ≤ ω.2 t k}) k := fun ω h ↦
    (isClosed_le continuous_const (by fun_prop) : IsClosed {t | (r : ℝ) ≤ ω.2 t k}).csInf_mem
      ⟨_, h⟩ (OrderBot.bddBelow _)
  have hTst : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (T ω : WithTop ℝ≥0) := fun t ↦ by
    have h := (measurable_coord_nullAugment Q t
      (measurableSet_le (f := fun _ : (α → ℝ) × (α → ℝ) ↦ (r : ℝ)) (g := fun q ↦ q.2 k)
        measurable_const (by fun_prop))).union (hθ t)
    rw [Filtration.nullAugment_apply] at h ⊢
    refine EventuallyMeasurableSet.congr h ?_
    filter_upwards [hQ] with ω hω
    change (T ω : WithTop ℝ≥0) ≤ t ↔ (r : ℝ) ≤ ω.2 t k ∨ (θ ω : WithTop ℝ≥0) ≤ t
    simp only [WithTop.coe_le_coe, T]
    split_ifs with h
    · exact ⟨fun hle ↦ .inl ((hmem ω h).trans (hω.1 k hle)), fun h' ↦ csInf_le'
        (h'.elim id fun hle ↦ h.trans (hω.1 k hle))⟩
    · exact ⟨.inr, fun h' ↦ h'.elim (fun hr ↦ (le_total (θ ω) t).elim id
        fun hle ↦ absurd (hr.trans (hω.1 k hle)) h) id⟩
  refine ⟨fun ω ↦ ω.1 (T ω) k, ((measurable_pi_apply k).comp (measurable_fst.comp
    (measurable_stopped_coord hTst))).mono (hTst.measurableSpace_mono hθ fun ω ↦
      WithTop.coe_le_coe.2 ?_) le_rfl, hQ.mono fun ω hω ↦ ⟨T ω, rfl, ?_⟩⟩
  · simp only [T]
    split_ifs with h
    exacts [csInf_le' h, le_rfl]
  · simp only [T]
    split_ifs with h
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le (a := θ ω))
        (by fun_prop : Continuous fun t ↦ ω.2 t k).continuousOn
        (show (r : ℝ) ∈ Set.Icc _ _ from ⟨by simp [hω.2.1], h⟩)
      rw [min_eq_left h]
      exact le_antisymm ((hω.1 k (csInf_le' ht.ge)).trans ht.le) (hmem ω h)
    · rw [min_eq_right (not_le.1 h).le]

end Incognita.P017
