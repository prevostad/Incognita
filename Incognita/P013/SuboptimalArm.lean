/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ProgrammeLSC
public import Incognita.P013.Projection
public import Incognita.P013.RoundedRun
public import Incognita.P013.WassersteinEmpirical
public import Incognita.TransferBandits.EmpiricalTransfer
public import Incognita.TransferBandits.Means
public import Incognita.TransferBandits.UnitRelations
public import LMLExplore.Bandits.ArrayModel.Basic
public import LMLExplore.SequentialLearning.FiniteActions

/-! # P013: the suboptimal arm

`suboptimal_arm_count` [INC-P013, Lemma `lem:sub-sched`(a)]: `𝓑_T ≤ 𝓑⁰_T`, the divergence
`𝒦_ε = 𝒦_inf(ν_a, μ⋆ - ε)` is in `(0, ∞)`, and `E 𝓑⁰_T ≤ δ̄_T / (𝒦_ε - ξ) + 128 / ϱ_ξ³` for `T`
large, uniformly in the source sizes.

The steps are those of the paper.
* Step 1: a pull of `a` at a round `t` with an index at least `ℓ` gives a programme of [INC-P013,
  def:constant] between the rounded empirical laws, with the sample sizes as weights, of value at
  most `δ̄_t` (`unitProgramme_le_of_le_gridIndex`). The attainment of the index is not needed: the
  index over the laws on `[0, 1]` bounds the grid index (`lawIndex_le_unitLawIndex`), and the
  programme is lower semicontinuous in the level. One round per number of pulls gives
  `highPullCount_le_card`, the inequality (eq:ss-reduction) of the paper.
* Steps 3 and 4: beyond `δ̄_T / κ` pulls, a round counted by `𝓑⁰_T` is a deviation of the raw
  empirical law in `W₁` (`gridSubCount_le`), which `w1_empirical` controls.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval Topology

namespace Incognita.P013

/-! ### The schedules -/

/-- The properties of the two schedules of [INC-P013, sec:refined] used for the suboptimal arm: the
grids are nondecreasing, positive and refined without end, and the rate is nondecreasing and tends
to infinity. -/
lemma isRoundedSchedule_properties {M : ℕ → ℕ} {δ : ℕ → ℝ} (h : IsRoundedSchedule M δ) :
    MonotoneOn M (Set.Ici 1) ∧ (∀ t, 1 ≤ t → 1 ≤ M t) ∧ Tendsto M atTop atTop ∧
      MonotoneOn δ (Set.Ici 1) ∧ Tendsto δ atTop atTop := by
  have hrate : Tendsto explorationRate atTop atTop := by
    refine ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add_atTop
      tendsto_log_log_natCast).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    rw [explorationRate, max_eq_left (by exact_mod_cast ht)]
    rfl
  rcases h with ⟨hM, rfl⟩ | ⟨ψ, hψ, hM, rfl⟩
  · exact ⟨hM.monotoneOn, hM.one_le, hM.tendsto_atTop, explorationRate_mono.monotoneOn _, hrate⟩
  refine ⟨hM.monotoneOn, hM.one_le, hM.tendsto_atTop, fun s hs t ht hst ↦ ?_, ?_⟩
  · have hMst : (M s : ℝ) ≤ M t := Nat.cast_le.2 (hM.monotoneOn hs ht hst)
    have hψ0 := hψ.nonneg _ (hM.one_le s hs)
    exact add_le_add (explorationRate_mono hst) (mul_le_mul (by linarith)
      (hψ.monotoneOn (hM.one_le s hs) (hM.one_le t ht) (hM.monotoneOn hs ht hst)) hψ0
        (by positivity))
  · refine tendsto_atTop_mono' _ ?_ hrate
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hψ.nonneg _ (hM.one_le t ht)))

/-! ### Step 1: one round -/

/-- If the index over the laws on `[0, 1]` is at least `ℓ`, the programme at the level `ℓ`, with the
sample sizes as weights, is at most `δ`. -/
lemma unitProgramme_le_of_le_unitLawIndex {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {l δ ℓ : ℝ} {n n' : ℕ} {P P' : ProbabilityMeasure ℝ}
    (h : (ℓ : EReal) ≤ unitLawIndex 𝓕 l n P n' P' δ) :
    unitProgramme 𝓕 l P P' ℓ n n' ≤ ENNReal.ofReal δ := by
  -- below `ℓ`, the programme is at most `δ`
  have hlt (b : ℝ) (hb : b < ℓ) : unitProgramme 𝓕 l P P' b n n' ≤ ENNReal.ofReal δ := by
    obtain ⟨q, hbq, hq⟩ := (lt_unitLawIndex_iff h𝓕).1 ((EReal.coe_lt_coe_iff.2 hb).trans_le h)
    refine le_trans (le_iInf₂ fun p hp ↦ iInf₂_le p ⟨hp.1, hp.2.1, ?_, hp.2.2.2⟩) hq
    exact (EReal.coe_lt_coe_iff.1 hbq).le.trans hp.2.2.1
  by_contra! hcon
  have hlsc := ((lowerSemicontinuous_unitProgramme h𝓕 l n).comp
    (g := fun μ : ℝ ↦ (P, P', (n' : ℝ), μ)) (by fun_prop)) ℓ _ hcon
  obtain ⟨b, hb, hbℓ⟩ := ((hlsc.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio ℓ))).exists
  exact (hlt b hbℓ).not_gt hb

/-- The vector on `S` of the empirical law of `x 0, …, x (n - 1)` is the empirical vector of the
counts. -/
lemma lawVec_empirical (S : Finset ℝ) (x : ℕ → ℝ) (n : ℕ) :
    lawVec S ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (x j)) =
      empVec (fun y : S ↦ ∑ j ∈ range n, if x j = (y : ℝ) then 1 else 0) n := by
  funext y
  have h (j : ℕ) : Measure.dirac (x j) {(y : ℝ)} =
      ((if x j = (y : ℝ) then 1 else 0 : ℕ) : ℝ≥0∞) := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hy : x j = (y : ℝ) <;> simp [hy]
  rw [lawVec, smul_apply, _root_.sum_apply, sum_congr rfl fun j _ ↦ h j, ← Nat.cast_sum,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, empVec, inv_mul_eq_div]

/-- The empirical law of `n ≥ 1` points of the grid is a probability law carried by the grid. -/
lemma empirical_compl_unitGrid {m n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : ∀ j, x j ∈ unitGrid m) :
    IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (x j)) ∧
      ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (x j)) (↑(unitGrid m) : Set ℝ)ᶜ = 0 := by
  refine ⟨(P000.empirical_mem_unitLaws hn fun j _ ↦ mem_Icc_of_mem_unitGrid m (hx j)).1, ?_⟩
  rw [smul_apply, _root_.sum_apply, sum_eq_zero fun j _ ↦ ?_, smul_zero]
  rw [Measure.dirac_apply' _ (unitGrid m).measurableSet.compl]
  exact Set.indicator_of_notMem (not_not.2 (hx j)) _

/-- [INC-P013, proof of Lemma `lem:sub-sched`, Step 1] If the index on the grid `S_m`, computed from
`n ≥ 1` target and `n'` source values on the grid, is at least `ℓ`, then the programme between their
empirical laws at the level `ℓ`, with the weights `n` and `n'`, is at most `δ`. -/
lemma unitProgramme_le_of_le_lawIndex {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {m : ℕ}
    {x x' : ℕ → ℝ} (hx : ∀ j, x j ∈ unitGrid m) (hx' : ∀ j, x' j ∈ unitGrid m) {n n' : ℕ}
    (hn : 1 ≤ n) {l δ ℓ : ℝ}
    (h : (ℓ : EReal) ≤ lawIndex ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) l n
      (empVec (fun y : unitGrid m ↦ ∑ j ∈ range n, if x j = (y : ℝ) then 1 else 0) n) n'
      (empVec (fun y : unitGrid m ↦ ∑ j ∈ range n', if x' j = (y : ℝ) then 1 else 0) n') δ) :
    unitProgramme 𝓕 l ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (x j))
      ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n', Measure.dirac (x' j)) ℓ n n' ≤ ENNReal.ofReal δ := by
  obtain ⟨hP, hPS⟩ := empirical_compl_unitGrid hn hx
  -- without source data, the source law does not matter: take one point of the grid
  obtain ⟨R, hR, hRS, hR1, hR2⟩ : ∃ R : Measure ℝ, IsProbabilityMeasure R ∧
      R (↑(unitGrid m) : Set ℝ)ᶜ = 0 ∧
      (∀ q, (n' : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid m ↦ ∑ j ∈ range n',
        if x' j = (y : ℝ) then 1 else 0) n') q = n' * vecKL (lawVec (unitGrid m) R) q) ∧
      ∀ Q : Measure ℝ, ENNReal.ofReal n' * klDiv ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n',
        Measure.dirac (x' j)) Q = ENNReal.ofReal n' * klDiv R Q := by
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · obtain ⟨h1, h2⟩ := empirical_compl_unitGrid le_rfl hx'
      exact ⟨_, h1, h2, fun q ↦ by simp, fun Q ↦ by simp⟩
    · obtain ⟨h1, h2⟩ := empirical_compl_unitGrid hn' hx'
      exact ⟨_, h1, h2, fun q ↦ by rw [lawVec_empirical], fun Q ↦ rfl⟩
  have hJ := unitProgramme_le_of_le_unitLawIndex h𝓕 (P := ⟨_, hP⟩) (P' := ⟨R, hR⟩) (h.trans
    (le_trans (le_of_eq ?_) (lawIndex_le_unitLawIndex (fun y hy ↦ mem_Icc_of_mem_unitGrid m hy)
      hPS hRS 𝓕 l n n' δ)))
  · simp only [unitProgramme, hR2]
    exact hJ
  · simp only [lawIndex, hR1, lawVec_empirical]

section Run

variable {α : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α] [StandardBorelSpace α]

/-- [INC-P013, proof of Lemma `lem:sub-sched`, Step 1] **One round in the stack model.** If, after
`t` rounds with `n ≥ 1` pulls of `a`, the index of `a` is at least `ℓ`, then the programme at the
level `ℓ` between the empirical laws of the first `n` values of the stack of `a` and of its source
sample, both rounded to `S_{M_t}`, is at most `δ_t`. -/
lemma unitProgramme_le_of_le_gridIndex {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ) (w : RoundingSeed α) (s : Source α)
    (alg : Algorithm Unit α ℝ) (ω : Bandits.ArrayModel.ProbSpace α ℝ) (a : α) {t : ℕ} {ℓ : ℝ}
    (hn : 1 ≤ pullCount (Bandits.ArrayModel.action alg) a t ω)
    (h : (ℓ : EReal) ≤ gridIndex 𝓕 L M δ w t
      (s, histPairs (Bandits.ArrayModel.hist alg ω t)) a) :
    unitProgramme 𝓕 (L a)
      ((pullCount (Bandits.ArrayModel.action alg) a t ω : ℝ≥0∞)⁻¹ •
        ∑ j ∈ range (pullCount (Bandits.ArrayModel.action alg) a t ω),
          Measure.dirac (roundPoint (M t) (ω.2 j a) (w.2 a j)))
      ((s.1 a : ℝ≥0∞)⁻¹ • ∑ j ∈ range (s.1 a),
        Measure.dirac (roundPoint (M t) (s.2 a j) (w.1 a j)))
      ℓ (pullCount (Bandits.ArrayModel.action alg) a t ω) (s.1 a) ≤ ENNReal.ofReal (δ t) := by
  rw [Bandits.ArrayModel.hist_eq_history, gridIndex_history] at h
  refine unitProgramme_le_of_le_lawIndex h𝓕 (fun j ↦ roundPoint_mem_unitGrid _ _ _)
    (fun j ↦ roundPoint_mem_unitGrid _ _ _) hn (h.trans_eq ?_)
  simp only [Bandits.ArrayModel.armObs_action_reward]
  congr 2
  funext y
  exact Fin.sum_univ_eq_sum_range (fun j ↦
    if roundPoint (M t) (ω.2 j a) (w.2 a j) = (y : ℝ) then 1 else 0) _

end Run

section Count

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

omit [DecidableEq α] in
/-- Along a run of a section of the rounded learner, the arm of a round `n < K` is
`(Fintype.equivFin α).symm n`, almost surely (the case of `action_ae_eq_of_lt` for the rounded
learner). -/
lemma action_ae_eq_of_lt_seededTransfer {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}
    {w : RoundingSeed α} {s : Source α} {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
    {R : ℕ → Ω → ℝ} [IsMarkovKernel ν]
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (seededTransfer 𝓕 L M δ w).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {n : ℕ} (hn : n < Fintype.card α) :
    ∀ᵐ ω ∂P, A n ω = (Fintype.equivFin α).symm ⟨n, hn⟩ := by
  refine (h.hasCondDistrib_action n).ae_mem (measurableSet_singleton _) fun x ↦ ?_
  have hx : alg.policy n x = (seededTransfer 𝓕 L M δ w).policy n (s, histPairs x.1) :=
    halg n (histPairs x.1)
  rw [hx, seededTransfer_policy, indexPolicyMeasure, dite_eq_left hn]
  exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl

open Classical in
/-- [INC-P013, proof of Lemma `lem:sub-sched`, (eq:ss-reduction)] Almost surely in the stack model,
`𝓑_T` is at most the number of `n ∈ [1, T]` for which, on some grid `m ≥ M_n`, the programme at the
level `ℓ` between the rounded empirical laws of the first `n` values of the stack of `a` and of its
source sample is at most `δ_T`: at most one round per number `n` of pulls. -/
lemma highPullCount_le_card {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : MonotoneOn M (Set.Ici 1))
    (hδ : MonotoneOn δ (Set.Ici 1)) (a : α) (ℓ : ℝ) (T : ℕ) (w : RoundingSeed α) (s : Source α)
    {alg : Algorithm Unit α ℝ} (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (seededTransfer 𝓕 L M δ w).policy n (s, x)) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      highPullCount 𝓕 L M δ w a ℓ (s, histPairs (Bandits.ArrayModel.hist alg ω T)) ≤
        #{n ∈ Icc 1 T | ∃ m ≥ M n, unitProgramme 𝓕 (L a)
          ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint m (ω.2 j a) (w.2 a j)))
          ((s.1 a : ℝ≥0∞)⁻¹ • ∑ j ∈ range (s.1 a),
            Measure.dirac (roundPoint m (s.2 a j) (w.1 a j))) ℓ n (s.1 a) ≤
              ENNReal.ofReal (δ T)} := by
  -- almost surely, `a` is pulled in the first `K` rounds
  filter_upwards [action_ae_eq_of_lt_seededTransfer halg
    (Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure alg ν) (Fintype.equivFin α a).isLt] with ω hω
  have hpull (t : ℕ) (ht : Fintype.card α ≤ t) :
      1 ≤ pullCount (Bandits.ArrayModel.action alg) a t ω := by
    have ha : Bandits.ArrayModel.action alg (Fintype.equivFin α a) ω = a := by simp [hω]
    exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_range.2 ((Fintype.equivFin α a).isLt.trans_le ht), ha⟩⟩
  -- the game read on the run: its arms, and its first `t` rounds
  have hact (t : Fin T) : (histPairs (Bandits.ArrayModel.hist alg ω T) t).1 =
      Bandits.ArrayModel.action alg t ω := by rw [Bandits.ArrayModel.hist_eq_history]; rfl
  have htake (t : Fin T) : (Fin.take t t.isLt.le (histPairs (Bandits.ArrayModel.hist alg ω T)) :
      Fin t → α × ℝ) = histPairs (Bandits.ArrayModel.hist alg ω t) := by
    rw [Bandits.ArrayModel.hist_eq_history, Bandits.ArrayModel.hist_eq_history]; rfl
  refine card_le_card_of_injOn (fun t ↦ pullCount (Bandits.ArrayModel.action alg) a t ω)
    (fun t ht ↦ ?_) (fun t ht t' ht' heq ↦ ?_)
  · obtain ⟨-, htK, -, hU⟩ := (@mem_filter _ _ (_) _ _).1 (mem_coe.1 ht)
    rw [htake] at hU
    have hn := hpull t htK
    have hnt : pullCount (Bandits.ArrayModel.action alg) a t ω ≤ t := pullCount_le _ _ _
    have ht1 : 1 ≤ (t : ℕ) := hn.trans hnt
    refine mem_filter.2 ⟨mem_Icc.2 ⟨hn, hnt.trans t.isLt.le⟩, M t, hM hn ht1 hnt, ?_⟩
    exact (unitProgramme_le_of_le_gridIndex h𝓕 L M δ w s alg ω a hn hU).trans
      (ENNReal.ofReal_le_ofReal (hδ ht1 (ht1.trans t.isLt.le) t.isLt.le))
  · -- two rounds where `a` is pulled have different numbers of previous pulls of `a`
    replace ht := (@mem_filter _ _ (_) _ _).1 (mem_coe.1 ht)
    replace ht' := (@mem_filter _ _ (_) _ _).1 (mem_coe.1 ht')
    have ha := (hact t).symm.trans ht.2.2.1
    have ha' := (hact t').symm.trans ht'.2.2.1
    exact Fin.ext (LMLExplore.injective_pullCount_action (Bandits.ArrayModel.action alg) ω
      (Prod.ext (by dsimp only; rw [ha, ha']; exact heq) (ha.trans ha'.symm)))

end Count

/-! ### Steps 3 and 4: the count `𝓑⁰_T` -/

/-- The triangle inequality for `W₁` on the laws of `[0, 1]`: Tau Ceti's `wassersteinEDist_triangle`
for `unitIpm unitW1Class`. -/
lemma unitIpm_unitW1Class_triangle {P Q R : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ᵐ x ∂R, x ∈ Set.Icc (0 : ℝ) 1) :
    unitIpm unitW1Class P R ≤ unitIpm unitW1Class P Q + unitIpm unitW1Class Q R := by
  have hm {S : Measure ℝ} [IsProbabilityMeasure S] (hS : ∀ᵐ x ∂S, x ∈ Set.Icc (0 : ℝ) 1) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (p := 1) 0 (Metric.isBounded_Icc (0 : ℝ) 1) hS
  have h1 := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hm hP)).1 (hm hQ)
  have h2 := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hm hQ)).1 (hm hR)
  rw [unitIpm_unitW1Class_eq_toReal_wassersteinEDist hP hR,
    unitIpm_unitW1Class_eq_toReal_wassersteinEDist hP hQ,
    unitIpm_unitW1Class_eq_toReal_wassersteinEDist hQ hR, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl P Q R)

open Classical in
/-- [INC-P013, proof of Lemma `lem:sub-sched`, Steps 3 and 4], pathwise. Let `𝒦_inf(r, μ) > κ` for
every law `r` within `ϱ` of `P` in `W₁`, and `M_n ≥ 2/ϱ` for every `n > δ/κ`. Then `𝓑⁰_T` is at most
`δ/κ` plus the number of `n ∈ [1, T]` for which the empirical law of the first `n` values of the
stack is at distance at least `ϱ/2` of `P`. -/
lemma gridSubCount_le {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) {μ κ ϱ δ : ℝ}
    (hκ : 0 < κ) (hϱ : 0 < ϱ) (hδ : 0 ≤ δ)
    (hK : ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r P ≤ ϱ → ENNReal.ofReal κ <
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) r μ)
    {M : ℕ → ℕ} (hM : ∀ n : ℕ, δ / κ < n → 2 / ϱ ≤ M n) (T : ℕ) (W : ℕ → I) {X : ℕ → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) :
    (gridSubCount M δ μ T W X : ℝ≥0∞) ≤ ENNReal.ofReal (δ / κ) + ∑ n ∈ Icc 1 T,
      if ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P
        then 1 else 0 := by
  set E : ℕ → Prop := fun n ↦
    ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P
  have hsub : ((Icc 1 T).filter fun n ↦ ∃ m ≥ M n, ∃ P : ProbabilityMeasure ℝ,
      (P : Measure ℝ) = (n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint m (X j) (W j)) ∧
      (n : ℝ≥0∞) * kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤ ENNReal.ofReal δ) ⊆
      Icc 1 ⌊δ / κ⌋₊ ∪ (Icc 1 T).filter E := by
    intro n hn
    obtain ⟨hnT, m, hm, r, hr, hle⟩ := mem_filter.1 hn
    have hn1 := (mem_Icc.1 hnT).1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    rcases le_or_gt (n : ℝ) (δ / κ) with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨hn1, Nat.le_floor h⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hnT, ?_⟩)
    by_contra hE
    have hE' : unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P < ϱ / 2 :=
      not_le.1 hE
    -- the rounding moves the empirical law by at most `1/m ≤ ϱ/2`
    have hmϱ : 2 / ϱ ≤ m := (hM n h).trans (Nat.cast_le.2 hm)
    have hm0 : (0 : ℝ) < m := (div_pos two_pos hϱ).trans_le hmϱ
    have h1m : 1 / (m : ℝ) ≤ ϱ / 2 := by
      rw [one_div_le hm0 (half_pos hϱ), one_div_div]
      exact hmϱ
    have hround := w1_empirical.{0}.1 X (fun j ↦ (W j : ℝ)) hX (fun j ↦ (W j).property) m n
      (Nat.cast_pos.1 hm0) hn1
    obtain ⟨he, heS⟩ := P000.empirical_mem_unitLaws hn1 fun j _ ↦ hX j
    obtain ⟨hr', hrS⟩ := P000.empirical_mem_unitLaws (y := fun j ↦ roundPoint m (X j) (W j)) hn1
      fun j _ ↦ mem_Icc_of_mem_unitGrid m (roundPoint_mem_unitGrid m _ _)
    have hrP : unitIpm unitW1Class r P ≤ ϱ := by
      rw [hr]
      have := unitIpm_unitW1Class_triangle hrS heS (mem_unitIntervalLaws_iff.1 hP)
      linarith
    refine hle.not_gt ?_
    calc ENNReal.ofReal δ ≤ n * ENNReal.ofReal κ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le]
          exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hκ).1 h).le
      _ < _ := ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)
          (hK r (mem_unitIntervalLaws_iff.2 (by rw [hr]; exact hrS)) hrP)
  calc (gridSubCount M δ μ T W X : ℝ≥0∞)
      ≤ ((⌊δ / κ⌋₊ + #((Icc 1 T).filter E) : ℕ) : ℝ≥0∞) := by
        refine Nat.cast_le.2 ((card_le_card hsub).trans ((card_union_le _ _).trans_eq ?_))
        rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := by
        rw [Nat.cast_add, card_filter, Nat.cast_sum]
        refine add_le_add ?_ (sum_le_sum fun n _ ↦ by split_ifs <;> simp)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

/-- [INC-P013, Lemma `lem:sub-sched`(a)] The rounds `t ≥ K` at which the suboptimal arm `a` is
pulled with an index at least `μ⋆ - ε` are at most `𝓑⁰_T`, whose expectation is at most
`δ̄_T / (𝒦_ε - ξ) + 128 / ϱ_ξ³` for `T` large, uniformly in the source sizes. `K ≥ 2`, `L > 0`, the
laws `ν'`, the margin of the optimal arm, `ε ≤ 1` and `μ_a < μ⋆` (it follows from `ε < μ⋆ - μ_a`)
are not used (`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem suboptimal_arm_count {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (_hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (_hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ) {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hεa : ε < bestMean ν - (ν a)[id])
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a) {Kε : ℝ≥0∞}
    (hKε : Kε = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν - ε)) :
    (∀ (T : ℕ) (w : RoundingSeed α) (s : Source α) (alg : Algorithm Unit α ℝ),
      (∀ n (x : Fin n → α × ℝ),
        alg.policy n (pairsHist x, ()) = (seededTransfer 𝓕 L M δ w).policy n (s, x)) →
      ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
        highPullCount 𝓕 L M δ w a (bestMean ν - ε)
            (s, histPairs (Bandits.ArrayModel.hist alg ω T)) ≤
          gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) fun j ↦ ω.2 j a) ∧
    0 < Kε ∧ Kε < ∞ ∧
    ∀ ξ : ℝ, 0 < ξ → ENNReal.ofReal ξ < Kε → ∃ ϱ ∈ Set.Ioc (0 : ℝ) 1, ∃ T₁ : ℕ, ∀ T ≥ T₁,
      ∫⁻ w, ∫⁻ ω, (gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) (fun j ↦ ω.2 j a) : ℝ≥0∞)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ∂(seedMeasure α) ≤
      ENNReal.ofReal (δ T) / (Kε - ENNReal.ofReal ξ) + ENNReal.ofReal (128 / ϱ ^ 3) := by
  classical
  obtain ⟨hMmono, hM1, hMtop, hδmono, hδtop⟩ := isRoundedSchedule_properties hM
  have hPmem : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (by rw [hP]; exact hν.2 a)
  have hμ1 : bestMean ν ≤ 1 := hi ▸ (mean_mem_Icc hν i).2
  have := hν.1
  have hpos : 0 < Kε := by
    rw [hKε]
    exact kInfUpper_unitIntervalLaws_pos hPmem (by rw [hP]; linarith) (by linarith [hε.1])
  have htop : Kε < ∞ := by
    rw [hKε]
    exact kInfUpper_unitIntervalLaws_lt_top hPmem (by linarith [hε.1])
  refine ⟨fun T w s alg halg ↦ ?_, hpos, htop, fun ξ hξ hξK ↦ ?_⟩
  · -- drop the source term and the constraint on `d`
    filter_upwards [highPullCount_le_card (ν := ν) h𝓕 hMmono hδmono a (bestMean ν - ε) T w s halg]
      with ω hω
    refine hω.trans (card_le_card fun n hn ↦ ?_)
    obtain ⟨hnT, m, hm, hle⟩ := mem_filter.1 hn
    have hP' := (empirical_compl_unitGrid (mem_Icc.1 hnT).1 (m := m)
      (x := fun j ↦ roundPoint m (ω.2 j a) (w.2 a j)) fun j ↦ roundPoint_mem_unitGrid _ _ _).1
    refine mem_filter.2 ⟨hnT, m, hm, ⟨_, hP'⟩, rfl, le_trans ?_ hle⟩
    have h := unitProgramme_add_le 𝓕 (L a) ⟨_, hP'⟩ ((s.1 a : ℝ≥0∞)⁻¹ • ∑ j ∈ range (s.1 a),
      Measure.dirac (roundPoint m (s.2 a j) (w.1 a j))) (bestMean ν - ε) (s.1 a) le_rfl
        (Nat.cast_nonneg (α := ℝ) n)
    rw [sub_zero, ENNReal.ofReal_natCast] at h
    exact le_add_self.trans h
  -- the radius `ϱ_ξ`
  have hξtop : Kε - ENNReal.ofReal ξ ≠ ∞ := (tsub_le_self.trans_lt htop).ne
  set κ := (Kε - ENNReal.ofReal ξ).toReal with hκ_def
  have hκ : 0 < κ := ENNReal.toReal_pos (tsub_pos_of_lt hξK).ne' hξtop
  have hκK : ENNReal.ofReal κ = Kε - ENNReal.ofReal ξ := ENNReal.ofReal_toReal hξtop
  have hκlt : ENNReal.ofReal κ < Kε := hκK ▸
    ENNReal.sub_lt_self htop.ne hpos.ne' (ENNReal.ofReal_pos.2 hξ).ne'
  obtain ⟨ϱ₀, hϱ₀, hK⟩ := (programme_lsc h𝓕 one_pos zero_le_one rfl).2.2.2.2 P hPmem
    (bestMean ν - ε) _ (hκlt.trans_eq hKε)
  set ϱ := min ϱ₀ 1 with hϱ_def
  have hϱ : 0 < ϱ := lt_min hϱ₀ one_pos
  -- the threshold `T₁`
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hMtop |>.eventually_ge_atTop (2 / ϱ))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hδtop.eventually_ge_atTop (max 0 (n₀ * κ)))
  refine ⟨ϱ, ⟨hϱ, min_le_right _ _⟩, T₁, fun T hT ↦ ?_⟩
  have hδ0 : 0 ≤ δ T := (le_max_left _ _).trans (hT₁ T hT)
  have hMn (n : ℕ) (hn : δ T / κ < n) : 2 / ϱ ≤ M n := by
    refine hn₀ n (Nat.cast_le (α := ℝ).1 (le_trans ?_ hn.le))
    exact (le_div_iff₀ hκ).2 ((le_max_right _ _).trans (hT₁ T hT))
  -- the deviations of the raw empirical laws, for the stack of `a`
  set E : ℕ → Set (Bandits.ArrayModel.ProbSpace α ℝ) := fun n ↦ {ω | ϱ / 2 ≤ unitIpm unitW1Class
    ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (ω.2 j a)) P} with hE_def
  have hXm (j : ℕ) : Measurable fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦ ω.2 j a := by fun_prop
  have hlaw (j : ℕ) : (Bandits.ArrayModel.arrayMeasure ν).map (fun ω ↦ ω.2 j a) = P := by
    rw [hP]; exact Bandits.ArrayModel.map_snd_apply_arrayMeasure j a
  have hind : iIndepFun (fun (j : ℕ) (ω : Bandits.ArrayModel.ProbSpace α ℝ) ↦ ω.2 j a)
      (Bandits.ArrayModel.arrayMeasure ν) :=
    (Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp (g := fun j : ℕ ↦ (j, a))
      fun _ _ h ↦ (Prod.mk.inj h).1
  have hdev := (w1_empirical.2 hPmem hXm hlaw hind (ϱ / 2)
    ⟨half_pos hϱ, by linarith [min_le_right ϱ₀ 1]⟩).2
  have hIcc : ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ j, ω.2 j a ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j ↦ ae_of_ae_map (hXm j).aemeasurable (by
      rw [hlaw j]; exact mem_unitIntervalLaws_iff.1 hPmem)
  -- the expectation, for a fixed seed
  have hinner (w : RoundingSeed α) :
      ∫⁻ ω, (gridSubCount M (δ T) (bestMean ν - ε) T (w.2 a) (fun j ↦ ω.2 j a) : ℝ≥0∞)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      ENNReal.ofReal (δ T / κ) + ENNReal.ofReal (128 / ϱ ^ 3) := by
    -- measurable hulls of the deviation events
    set F : ℕ → Set (Bandits.ArrayModel.ProbSpace α ℝ) := fun n ↦
      toMeasurable (Bandits.ArrayModel.arrayMeasure ν) (E n)
    have hF (n : ℕ) : MeasurableSet (F n) := measurableSet_toMeasurable _ _
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (δ T / κ) + ∑ n ∈ Icc 1 T, (F n).indicator 1 ω)
          ∂(Bandits.ArrayModel.arrayMeasure ν) := by
          refine lintegral_mono_ae (hIcc.mono fun ω hω ↦ ?_)
          refine (gridSubCount_le hPmem hκ hϱ hδ0 (fun r hr hle ↦ hK r hr _
            (hle.trans (min_le_left _ _)) (by simpa using hϱ₀.le)) hMn T (w.2 a) hω).trans ?_
          refine add_le_add le_rfl (sum_le_sum fun n _ ↦ ?_)
          split_ifs with h
          · rw [Set.indicator_of_mem (subset_toMeasurable _ _ (show ω ∈ E n from h)), Pi.one_apply]
          · exact bot_le
      _ = ENNReal.ofReal (δ T / κ) +
          ∑ n ∈ Icc 1 T, Bandits.ArrayModel.arrayMeasure ν (E n) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun n _ ↦ measurable_one.indicator (hF n)]
          refine congrArg _ (sum_congr rfl fun n _ ↦ ?_)
          rw [lintegral_indicator_one (hF n), measure_toMeasurable]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          have hshift : ∑ n ∈ Icc 1 T, Bandits.ArrayModel.arrayMeasure ν (E n) =
              ∑ n ∈ range T, Bandits.ArrayModel.arrayMeasure ν (E (n + 1)) := by
            rw [range_eq_Ico, sum_Ico_add' (fun n ↦ Bandits.ArrayModel.arrayMeasure ν (E n)) 0 T 1]
            rfl
          rw [hshift]
          refine (_root_.sum_le_tsum (range T)).trans (hdev.trans_eq ?_)
          congr 1
          field_simp
          norm_num
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_div_of_pos hκ, hκK]

end Incognita.P013
