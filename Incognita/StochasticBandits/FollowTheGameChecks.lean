/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGame
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Checks of the policies that follow a law of the anytime game

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.FollowTheGame`.

* `requestedArms_nonempty`: on a clock some arm is always requested, so the arbitrary arm of
  `nextArm` is never used; `sum_requestCounts`: before the request `n` there are `n` requests.
* `requestTime_eq_hittingAfter`, `requestCounts_eq_pullCount` (known cases): the time of the next
  request is a hitting time of Mathlib, and the numbers of requests are pull counts of LML.
* `extendedArm_eq_of_clock_eq` (known case): `Y_k(r)` is the value of `X_k` at every time `t` with
  `τ_k(t) = r`, when `r < τ_k(∞)` and `X_k` does not move while `τ_k` does not.
* `aemeasurable_requestArm`, `aemeasurable_requestHist`: under a limit policy on `[0, ∞)` the arms
  and the rewards of the requests are measurable up to a null set, so `requestKernel` is the
  conditional law of the paper and not the junk value of `condDistrib`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Filter TopologicalSpace

open scoped NNReal ENNReal Topology

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-! ### The requests on a clock -/

omit [Fintype α] in
/-- **Known case**: the time of the next request is Mathlib's hitting time of the set
`{x | ∃ k, M_{c_k} < x_k}` by the path, from the time `0`, with `⊤` sent to `0`. This holds for
every path, not only for the clocks. -/
lemma requestTime_eq_hittingAfter (M : ℕ → ℕ) (c : α → ℕ) (τ : C(ℝ≥0, α → ℝ)) :
    requestTime M c τ = (hittingAfter (fun t (τ : C(ℝ≥0, α → ℝ)) ↦ τ t)
      {x | ∃ k, (M (c k) : ℝ) < x k} 0 τ).untopD 0 := by
  classical
  unfold requestTime hittingAfter
  by_cases h : ∃ t : ℝ≥0, ∃ k, (M (c k) : ℝ) < τ t k
  · have h' : ∃ t : ℝ≥0, 0 ≤ t ∧ τ t ∈ {x : α → ℝ | ∃ k, (M (c k) : ℝ) < x k} :=
      h.imp fun t ht ↦ ⟨zero_le, ht⟩
    simp only [ite_eq_left h', WithTop.untopD_coe]
    congr 1
    ext t
    simp
  · have h' : ¬ ∃ t : ℝ≥0, 0 ≤ t ∧ τ t ∈ {x : α → ℝ | ∃ k, (M (c k) : ℝ) < x k} :=
      fun ⟨t, _, ht⟩ ↦ h ⟨t, ht⟩
    have he : {t : ℝ≥0 | ∃ k, (M (c k) : ℝ) < τ t k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ h ⟨t, ht⟩
    simp only [ite_eq_right h', he, WithTop.untopD_top]
    simp

/-- On a clock some arm exceeds its level at some time. -/
lemma exists_level_lt {τ : C(ℝ≥0, α → ℝ)} (hτ : τ ∈ halfLineAllocations α)
    (M : ℕ → ℕ) (c : α → ℕ) : {t | ∃ k, (M (c k) : ℝ) < τ t k}.Nonempty := by
  refine ⟨∑ k, (M (c k) : ℝ≥0) + 1, ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun k ↦ (M (c k) : ℝ)) (g := fun k ↦ τ (∑ k, (M (c k) : ℝ≥0) + 1) k) (by
      rw [hτ.2.2]; push_cast; linarith)
  exact ⟨k, hk⟩

/-- On a clock the arms requested are those that exceed their level at every time of a dense
sequence at which some arm does. -/
lemma mem_requestedArms_iff {τ : C(ℝ≥0, α → ℝ)} (hτ : τ ∈ halfLineAllocations α)
    (M : ℕ → ℕ) (c : α → ℕ) (k : α) :
    k ∈ requestedArms M c τ ↔ ∀ n, (∃ j, (M (c j) : ℝ) < τ (denseSeq ℝ≥0 n) j) →
      (M (c k) : ℝ) < τ (denseSeq ℝ≥0 n) k := by
  have hopen : IsOpen {t | ∃ k, (M (c k) : ℝ) < τ t k} := by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun k ↦ isOpen_lt continuous_const (by fun_prop)
  simp only [requestedArms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h n hn
    refine h _ (lt_of_le_of_ne (csInf_le' hn) fun heq ↦ ?_)
    have hpos : (0 : ℝ≥0) < denseSeq ℝ≥0 n := by
      refine pos_iff_ne_zero.2 fun h0 ↦ ?_
      obtain ⟨j, hj⟩ := hn
      rw [h0, hτ.2.1] at hj
      exact absurd hj (by simp)
    obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hn) ⟨0, hpos⟩
    obtain ⟨s, hls', hsn⟩ := exists_between hl
    exact absurd (csInf_le' (hls ⟨hls', hsn.le⟩)) (not_le.2 (by rw [requestTime] at heq; rwa [heq]))
  · intro h t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (exists_level_lt hτ M c) ht
    obtain ⟨n, hn, hnt⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open (hopen.inter isOpen_Iio)
      ⟨s, hs, hst⟩
    exact (h n hn).trans_le (hτ.1 k (le_of_lt hnt))

/-- **Some arm is requested**: on a clock, one arm exceeds its level immediately after the time of
the next request. -/
lemma requestedArms_nonempty [Nonempty α] {τ : C(ℝ≥0, α → ℝ)} (hτ : τ ∈ halfLineAllocations α)
    (M : ℕ → ℕ) (c : α → ℕ) : (requestedArms M c τ).Nonempty := by
  by_contra hne
  have h : ∀ k, ∃ t, requestTime M c τ < t ∧ τ t k ≤ M (c k) := by
    intro k
    by_contra hk
    push Not at hk
    exact hne ⟨k, by simpa [requestedArms] using hk⟩
  choose t ht hle using h
  obtain ⟨i, hi⟩ := Finite.exists_min t
  obtain ⟨s, ⟨j, hj⟩, hs⟩ := exists_lt_of_csInf_lt (exists_level_lt hτ M c) (ht i)
  exact absurd (hj.trans_le (hτ.1 j (hs.le.trans (hi j)))) (not_lt.2 (hle j))

/-- **Known case**: before the request `n` there are `n` requests. -/
lemma sum_requestCounts [LinearOrder α] [Nonempty α] (M : ℕ → ℕ) (τ : C(ℝ≥0, α → ℝ)) (n : ℕ) :
    ∑ k, requestCounts M τ n k = n := by
  induction n with
  | zero => simp [requestCounts]
  | succ n ih => simp [requestCounts, Finset.sum_add_distrib, ih]

/-- **Known case**: the numbers of requests before the request `n` are LML's pull counts of the
process of the arms requested. -/
lemma requestCounts_eq_pullCount [LinearOrder α] [Nonempty α] (M : ℕ → ℕ) (n : ℕ) (k : α)
    (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) :
    requestCounts M p.1.2 n k = pullCount (requestArm M) k n p := by
  induction n with
  | zero => simp [requestCounts]
  | succ n ih =>
    rw [pullCount_add_one, ← ih]
    simp only [requestCounts, Pi.add_apply, requestArm]
    congr 1
    by_cases h : nextArm M (requestCounts M p.1.2 n) p.1.2 = k
    · subst h; simp
    · simp [h, Ne.symm h]

/-! ### The extended arms -/

omit [Fintype α] in
/-- **Known case**: if `r < τ_k(∞)` and `X_k` has the same value at all the times at which `τ_k` has
the same value, then `Y_k(r)` is the value of `X_k` at every time `t` with `τ_k(t) = r`. -/
lemma extendedArm_eq_of_clock_eq {p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))} {k : α}
    (hmono : Monotone fun t ↦ p.1.2 t k)
    (hflat : ∀ s t, p.1.2 s k = p.1.2 t k → p.1.1 s k = p.1.1 t k)
    {r t : ℝ≥0} (ht : p.1.2 t k = r) (hr : ∃ s, (r : ℝ) < p.1.2 s k) :
    extendedArm p k r = p.1.1 t k := by
  have hclosed : IsClosed {t | (r : ℝ) ≤ p.1.2 t k} := isClosed_le continuous_const (by fun_prop)
  have hmem := hclosed.csInf_mem ⟨t, ht.ge⟩ (OrderBot.bddBelow _)
  rw [extendedArm, ite_eq_left hr]
  exact hflat _ _ (le_antisymm (hmono (csInf_le' ht.ge)) (ht.le.trans hmem))

omit [Fintype α] in
/-- The first time at which `τ_k` reaches `r` is a measurable function of the clock. -/
lemma exists_measurable_firstTime [Finite α] (k : α) (r : ℝ≥0) :
    ∃ f : C(ℝ≥0, α → ℝ) → ℝ≥0, Measurable f ∧ ∀ τ, (Monotone fun t ↦ τ t k) →
      (∃ t, (r : ℝ) < τ t k) → f τ = sInf {t | (r : ℝ) ≤ τ t k} := by
  classical
  refine ⟨fun τ ↦ (⨅ n, if (r : ℝ) ≤ τ (denseSeq ℝ≥0 n) k then (denseSeq ℝ≥0 n : ℝ≥0∞)
    else ⊤).toNNReal, ?_, fun τ hmono ⟨t, ht⟩ ↦ ?_⟩
  · refine (Measurable.iInf fun n ↦
      Measurable.ite ?_ measurable_const measurable_const).ennreal_toNNReal
    exact measurableSet_le measurable_const
      ((measurable_pi_apply k).comp (ContinuousMap.measurable_eval _))
  · set T := sInf {t | (r : ℝ) ≤ τ t k} with hT
    have hclosed : IsClosed {t | (r : ℝ) ≤ τ t k} := isClosed_le continuous_const (by fun_prop)
    have hmem : (r : ℝ) ≤ τ T k := hclosed.csInf_mem ⟨t, ht.le⟩ (OrderBot.bddBelow _)
    suffices h : (⨅ n, if (r : ℝ) ≤ τ (denseSeq ℝ≥0 n) k then (denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤) =
        T by simp [h]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (le_iInf fun n ↦ ?_)
    · obtain ⟨n, hn1, hn2⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.2 (lt_add_of_pos_right T hε))
      refine (iInf_le _ n).trans ?_
      rw [ite_eq_left (hmem.trans (hmono hn1.le))]
      exact_mod_cast hn2.le
    · split_ifs with h
      · exact_mod_cast csInf_le' h
      · exact le_top

omit [Fintype α] in
/-- The set of the paths with a coordinate that converges at infinity is measurable. -/
lemma measurableSet_exists_tendsto_path [Finite α] (k : α) :
    MeasurableSet {x : C(ℝ≥0, α → ℝ) | ∃ l, Tendsto (fun t ↦ x t k) atTop (𝓝 l)} := by
  have h : {x : C(ℝ≥0, α → ℝ) | ∃ l, Tendsto (fun t ↦ x t k) atTop (𝓝 l)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ j : ℕ, {x | (N : ℝ≥0) < denseSeq ℝ≥0 i →
        (N : ℝ≥0) < denseSeq ℝ≥0 j →
          dist (x (denseSeq ℝ≥0 i) k) (x (denseSeq ℝ≥0 j) k) ≤ 1 / (m + 1 : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩ m
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (1 / (m + 1)) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_ge N
      exact ⟨n, fun i j hi hj ↦ (hN _ (hn.trans hi.le) _ (hn.trans hj.le)).le⟩
    · intro h
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N + 1, fun s hs t ht ↦ lt_of_le_of_lt ?_ hm⟩
      by_contra hlt
      have hopen : IsOpen {q : ℝ≥0 × ℝ≥0 | (N : ℝ≥0) < q.1 ∧ (N : ℝ≥0) < q.2 ∧
          1 / (m + 1 : ℝ) < dist (x q.1 k) (x q.2 k)} :=
        (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_const (Continuous.dist (by fun_prop) (by fun_prop))))
      obtain ⟨⟨i, j⟩, hi, hj, hd⟩ := ((denseRange_denseSeq ℝ≥0).prodMap
        (denseRange_denseSeq ℝ≥0)).exists_mem_open hopen
          ⟨(s, t), (lt_add_one _).trans_le hs, (lt_add_one _).trans_le ht, not_le.1 hlt⟩
      exact absurd (hN i j hi hj) (not_le.2 hd)
  have he : ∀ t : ℝ≥0, Measurable fun x : C(ℝ≥0, α → ℝ) ↦ x t k := fun t ↦
    (measurable_pi_apply k).comp (ContinuousMap.measurable_eval t)
  rw [h]
  refine .iInter fun m ↦ .iUnion fun N ↦ .iInter fun i ↦ .iInter fun j ↦ ?_
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    (measurableSet_le ((he _).dist (he _)) measurable_const))

omit [Fintype α] in
/-- The limit at infinity of a coordinate of a path is a measurable function of the path. -/
lemma measurable_limUnder_path [Finite α] (k : α) :
    Measurable fun x : C(ℝ≥0, α → ℝ) ↦ limUnder atTop fun t ↦ x t k := by
  classical
  have h : (fun x : C(ℝ≥0, α → ℝ) ↦ limUnder atTop fun t ↦ x t k) = fun x ↦
      if x ∈ {x : C(ℝ≥0, α → ℝ) | ∃ l, Tendsto (fun t ↦ x t k) atTop (𝓝 l)}
        then limUnder atTop fun n : ℕ ↦ x n k else Classical.epsilon fun _ ↦ False := by
    ext x
    split_ifs with hx
    · obtain ⟨l, hl⟩ := hx
      have hl' : Tendsto (fun n : ℕ ↦ x (n : ℝ≥0) k) atTop (𝓝 l) :=
        hl.comp tendsto_natCast_atTop_atTop
      rw [hl.limUnder_eq, hl'.limUnder_eq]
    · have : (fun l ↦ Filter.map (fun t ↦ x t k) atTop ≤ 𝓝 l) = fun _ ↦ False :=
        funext fun l ↦ eq_false fun hl ↦ hx ⟨l, hl⟩
      rw [limUnder, lim, this]
  rw [h]
  refine Measurable.ite (measurableSet_exists_tendsto_path k) ?_ measurable_const
  have he : ∀ n : ℕ, StronglyMeasurable fun x : C(ℝ≥0, α → ℝ) ↦ x (n : ℝ≥0) k := fun n ↦
    ((measurable_pi_apply k).comp (ContinuousMap.measurable_eval (n : ℝ≥0))).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) he).measurable

/-- On the clocks, the extended arm is a measurable function of `((X, τ), β)`. -/
lemma exists_measurable_extendedArm (k : α) (r : ℝ≥0) :
    ∃ f : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → ℝ, Measurable f ∧
      ∀ p, p.1.2 ∈ halfLineAllocations α → f p = extendedArm p k r := by
  classical
  obtain ⟨T, hTm, hT⟩ := exists_measurable_firstTime (α := α) k r
  have he : ∀ t : ℝ≥0, Measurable fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦ p.1.2 t k :=
    fun t ↦ (measurable_pi_apply k).comp
      ((ContinuousMap.measurable_eval t).comp measurable_fst.snd)
  refine ⟨fun p ↦ if ∃ n, (r : ℝ) < p.1.2 (denseSeq ℝ≥0 n) k then p.1.1 (T p.1.2) k
    else limUnder atTop (fun t ↦ p.1.1 t k) +
      p.2 k (r - (⨆ n, p.1.2 (denseSeq ℝ≥0 n) k).toNNReal), ?_, fun p hp ↦ ?_⟩
  · refine Measurable.ite ?_ ?_ (((measurable_limUnder_path k).comp measurable_fst.fst).add ?_)
    · simp only [Set.ofPred_exists]
      exact .iUnion fun n ↦ measurableSet_lt measurable_const (he _)
    · exact (measurable_pi_apply k).comp ((continuous_eval (F := C(ℝ≥0, α → ℝ))).measurable.comp
        (measurable_fst.fst.prodMk (hTm.comp measurable_fst.snd)))
    · exact (continuous_eval (F := C(ℝ≥0, ℝ))).measurable.comp
        (((measurable_pi_apply k).comp measurable_snd).prodMk
          (measurable_const.sub (Measurable.iSup fun n ↦ he _).real_toNNReal))
  · have hcont : Continuous fun t ↦ p.1.2 t k := by fun_prop
    have hiff : (∃ n, (r : ℝ) < p.1.2 (denseSeq ℝ≥0 n) k) ↔ ∃ t, (r : ℝ) < p.1.2 t k :=
      ⟨fun ⟨n, hn⟩ ↦ ⟨_, hn⟩, fun ⟨t, ht⟩ ↦ (denseRange_denseSeq ℝ≥0).exists_mem_open
        (isOpen_lt continuous_const hcont) ⟨t, ht⟩⟩
    beta_reduce
    by_cases h : ∃ t, (r : ℝ) < p.1.2 t k
    · rw [extendedArm, ite_eq_left h, ite_eq_left (hiff.2 h), hT _ (hp.1 k) h]
    · have hle : ∀ t, p.1.2 t k ≤ r := fun t ↦ not_lt.1 fun ht ↦ h ⟨t, ht⟩
      have hsup : ⨆ n, p.1.2 (denseSeq ℝ≥0 n) k = ⨆ t, p.1.2 t k :=
        le_antisymm (ciSup_le fun n ↦ le_ciSup (f := fun t ↦ p.1.2 t k)
          ⟨r, by rintro _ ⟨t, rfl⟩; exact hle t⟩ _) (ciSup_le fun t ↦ not_lt.1 fun hlt ↦ by
            obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open
              (isOpen_lt continuous_const hcont) ⟨t, hlt⟩
            exact absurd (le_ciSup (f := fun n ↦ p.1.2 (denseSeq ℝ≥0 n) k)
              ⟨r, by rintro _ ⟨n, rfl⟩; exact hle _⟩ n) (not_le.2 hn))
      rw [extendedArm, ite_eq_right h, ite_eq_right (fun hn ↦ h (hiff.1 hn)), hsup]

/-! ### The requests are measurable -/

section Requests

variable [LinearOrder α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- On the clocks, the arm of the next request is a measurable function of the clock. -/
lemma exists_measurable_nextArm (M : ℕ → ℕ) (c : α → ℕ) :
    ∃ f : C(ℝ≥0, α → ℝ) → α, Measurable f ∧
      ∀ τ ∈ halfLineAllocations α, f τ = nextArm M c τ := by
  classical
  have he : ∀ (t : ℝ≥0) (k : α), Measurable fun τ : C(ℝ≥0, α → ℝ) ↦ τ t k := fun t k ↦
    (measurable_pi_apply k).comp (ContinuousMap.measurable_eval t)
  let g : (α → Prop) → α := fun P ↦
    if h : (Finset.univ.filter P).Nonempty then (Finset.univ.filter P).min' h
    else Classical.arbitrary α
  refine ⟨fun τ ↦ g fun k ↦ ∀ n, (∃ j, (M (c j) : ℝ) < τ (denseSeq ℝ≥0 n) j) →
    (M (c k) : ℝ) < τ (denseSeq ℝ≥0 n) k, ?_, fun τ hτ ↦ ?_⟩
  · refine (measurable_of_finite g).comp (Measurable.of_eval fun k ↦ measurableSet_setOfPred.1 ?_)
    simp only [Set.ofPred_forall]
    refine .iInter fun n ↦ MeasurableSet.imp ?_ (measurableSet_lt measurable_const (he _ _))
    simp only [Set.ofPred_exists]
    exact .iUnion fun j ↦ measurableSet_lt measurable_const (he _ _)
  · have h : Finset.univ.filter (fun k ↦ ∀ n, (∃ j, (M (c j) : ℝ) < τ (denseSeq ℝ≥0 n) j) →
        (M (c k) : ℝ) < τ (denseSeq ℝ≥0 n) k) = requestedArms M c τ := by
      ext k
      simp [mem_requestedArms_iff hτ]
    simp only [g, nextArm, h]

/-- On the clocks, the numbers of requests are measurable functions of the clock. -/
lemma exists_measurable_requestCounts (M : ℕ → ℕ) (n : ℕ) :
    ∃ f : C(ℝ≥0, α → ℝ) → α → ℕ, Measurable f ∧
      ∀ τ ∈ halfLineAllocations α, f τ = requestCounts M τ n := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0, measurable_const, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    choose g hg hge using exists_measurable_nextArm (α := α) M
    have hm : Measurable fun q : (α → ℕ) × C(ℝ≥0, α → ℝ) ↦ g q.1 q.2 :=
      measurable_from_prod_countable_right hg
    refine ⟨fun τ ↦ f τ + Pi.single (g (f τ) τ) 1, hf.add ?_, fun τ hτ ↦ ?_⟩
    · exact (measurable_of_countable fun a : α ↦ (Pi.single a 1 : α → ℕ)).comp
        (hm.comp (hf.prodMk measurable_id))
    · beta_reduce
      rw [requestCounts, hfe τ hτ, hge _ τ hτ]

/-- On the clocks, the arm and the reward of a request are measurable functions of
`((X, τ), β)`. -/
lemma exists_measurable_request (M : ℕ → ℕ) (n : ℕ) :
    ∃ f : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α × ℝ, Measurable f ∧
      ∀ p, p.1.2 ∈ halfLineAllocations α → f p = (requestArm M n p, requestReward M n p) := by
  obtain ⟨N, hN, hNe⟩ := exists_measurable_requestCounts (α := α) M n
  choose g hg hge using exists_measurable_nextArm (α := α) M
  choose E hE hEe using fun (q : α × ℕ) ↦ exists_measurable_extendedArm q.1 (q.2 : ℝ≥0)
  have hgm : Measurable fun q : (α → ℕ) × C(ℝ≥0, α → ℝ) ↦ g q.1 q.2 :=
    measurable_from_prod_countable_right hg
  have hEm : Measurable fun q : (α × ℕ) × (OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) ↦ E q.1 q.2 :=
    measurable_from_prod_countable_right hE
  have hN' : Measurable fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦ N p.1.2 :=
    hN.comp measurable_fst.snd
  have hA : Measurable fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦ g (N p.1.2) p.1.2 :=
    hgm.comp (hN'.prodMk measurable_fst.snd)
  have hlev : ∀ i : ℕ, Measurable fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦
      (g (N p.1.2) p.1.2, M (N p.1.2 (g (N p.1.2) p.1.2) + i)) := fun i ↦
    (measurable_of_countable fun q : (α → ℕ) × α ↦ (q.2, M (q.1 q.2 + i))).comp (hN'.prodMk hA)
  refine ⟨fun p ↦ (g (N p.1.2) p.1.2,
    E (g (N p.1.2) p.1.2, M (N p.1.2 (g (N p.1.2) p.1.2) + 1)) p -
      E (g (N p.1.2) p.1.2, M (N p.1.2 (g (N p.1.2) p.1.2) + 0)) p), ?_, fun p hp ↦ ?_⟩
  · exact hA.prodMk ((hEm.comp ((hlev 1).prodMk measurable_id)).sub
      (hEm.comp ((hlev 0).prodMk measurable_id)))
  · beta_reduce
    rw [hEe _ p hp, hEe _ p hp, hge _ _ hp, hNe _ hp]
    rfl

variable {Q : Measure (OmegaHalfLine α)}

/-- Under a limit policy on `[0, ∞)`, the arm and the reward of a request are measurable up to a
null set. -/
lemma aemeasurable_request (hQ : IsHalfLinePolicy α Q) (M : ℕ → ℕ) (n : ℕ) :
    AEMeasurable (fun p ↦ (requestArm M n p, requestReward M n p)) (gameLaw Q) := by
  obtain ⟨f, hf, hfe⟩ := exists_measurable_request (α := α) M n
  have := hQ.isProbabilityMeasure
  refine ⟨f, hf, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p hp
  exact (hfe p hp.2).symm

/-- **The arms requested are random variables** under a limit policy on `[0, ∞)`. -/
lemma aemeasurable_requestArm (hQ : IsHalfLinePolicy α Q) (M : ℕ → ℕ) (n : ℕ) :
    AEMeasurable (requestArm M n) (gameLaw Q) :=
  (aemeasurable_request hQ M n).fst

/-- **The past requests are random variables** under a limit policy on `[0, ∞)`. With
`aemeasurable_requestArm`, `requestKernel` is the conditional law of the paper and not a junk
value. -/
lemma aemeasurable_requestHist (hQ : IsHalfLinePolicy α Q) (M : ℕ → ℕ) (n : ℕ) :
    AEMeasurable (requestHist M n) (gameLaw Q) :=
  AEMeasurable.of_eval fun i ↦ aemeasurable_request hQ M i

end Requests

end Incognita.StochasticBandits.LimitGame
