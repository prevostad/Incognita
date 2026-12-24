/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Decomposition
public import Incognita.P013.OptimalArm
public import Incognita.P013.OptimalArmSchedule
public import Incognita.P013.SuboptimalArmConstant

/-! # P013: the decomposition of the pulls of the rounded learner

[INC-P013, proofs of Theorems `thm:refined` and `thm:fast`, first step]. For a suboptimal arm `a`
and an optimal arm `i⋆` with a margin, `E N_a(T) ≤ 1 + E 𝒜_T + E 𝓑_T`
(`lintegral_onlineCount_roundedTransfer_le`): given the seed, the learner pulls each arm once, then
an arm of maximal index. As `E 𝒜_T = o(log T)` for the two schedules, `E N_a(T) / log T` is at most
`E 𝓑_T / log T` plus a sequence that tends to `0` (`exists_pulls_div_log_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Filter
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}

/-- The count `𝒜_T` is a measurable function of the seed and of the game. -/
lemma measurable_lowIndexCount (i : α) (m : ℝ) (T : ℕ) :
    Measurable fun p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) ↦
      (lowIndexCount 𝓕 L M δ p.1 i m p.2 : ℝ≥0∞) := by
  classical
  simp_rw [lowIndexCount, card_filter, Nat.cast_sum]
  exact Finset.measurable_sum _ fun t _ ↦ (measurable_from_top (f := Nat.cast)).comp
    (Measurable.ite ((MeasurableSet.const _).inter (measurableSet_gridIndex_lt t.isLt.le i _))
      measurable_const measurable_const)

variable [Nonempty α]

/-- Along a run of a section of the rounded learner, at a round `n ≥ K` the arm pulled has a maximal
index, almost surely (the case of `index_le_index_action` for the rounded learner). -/
lemma gridIndex_le_gridIndex_action {w : RoundingSeed α} {s : Source α} {alg : Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (seededTransfer 𝓕 L M δ w).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {n : ℕ} (hn : Fintype.card α ≤ n) :
    ∀ᵐ ω ∂P, ∀ k, gridIndex 𝓕 L M δ w n (s, histPairs (history O A R n ω)) k ≤
      gridIndex 𝓕 L M δ w n (s, histPairs (history O A R n ω)) (A n ω) := by
  -- the pairs (counts, arm) where the arm maximises the index; a countable space
  let 𝓖 : Set (unitGrid (M n) → ℝ) := (fun f (y : unitGrid (M n)) ↦ f y) '' 𝓕
  let C : Set (((α → ℕ) × (α → unitGrid (M n) → ℕ) × (α → ℕ) × (α → unitGrid (M n) → ℕ)) × α) :=
    {q | ∀ j, rateIndex 𝓖 L (δ n) q.1 j ≤ rateIndex 𝓖 L (δ n) q.1 q.2}
  let f : (Hist Unit α ℝ n × Unit) × α →
      ((α → ℕ) × (α → unitGrid (M n) → ℕ) × (α → ℕ) × (α → unitGrid (M n) → ℕ)) × α :=
    fun p ↦ (gridStat (M n) n w (s, histPairs p.1.1), p.2)
  have hf : Measurable f :=
    ((measurable_gridStat (M n) n).comp (measurable_const.prodMk (measurable_const.prodMk
      ((measurable_histPairs n).comp measurable_fst.fst)))).prodMk measurable_snd
  have hT : MeasurableSet (f ⁻¹' C) := (Set.to_countable C).measurableSet.preimage hf
  have hcd := h.hasCondDistrib_action n
  have h_ae : ∀ᵐ p ∂((P.map fun ω ↦ (history O A R n ω, O n ω)) ⊗ₘ alg.policy n),
      p ∈ f ⁻¹' C := by
    refine Measure.ae_compProd_of_ae_ae hT (.of_forall fun x ↦ ?_)
    have hx : alg.policy n x = (seededTransfer 𝓕 L M δ w).policy n (s, histPairs x.1) :=
      halg n (histPairs x.1)
    rw [hx, seededTransfer_policy, indexPolicyMeasure, dite_eq_right hn.not_gt, ae_iff]
    refine (uniformOn_inter_self (Set.toFinite _)).symm.trans ?_
    convert uniformOn_empty (s := {k | ∀ j, gridIndex 𝓕 L M δ w n (s, histPairs x.1) j ≤
      gridIndex 𝓕 L M δ w n (s, histPairs x.1) k})
    exact Set.eq_empty_of_forall_notMem fun k hk ↦ hk.2 hk.1
  rw [← hcd.map_eq] at h_ae
  filter_upwards [ae_of_ae_map hcd.aemeasurable h_ae] with ω hω
  exact hω

/-- [INC-P013, proof of Theorem `thm:refined`] The decomposition for a fixed seed and fixed source
data: `N_a(T) ≤ 1 + 𝒜_T + 𝓑_T`, in expectation. -/
lemma lintegral_onlineKernel_onlineCount_le {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (w : RoundingSeed α) (s : Source α) (a i : α) (m : ℝ) (T : ℕ) :
    ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel (seededTransfer 𝓕 L M δ w) ν T s) ≤
      ∫⁻ h, (1 + (lowIndexCount 𝓕 L M δ w i m (s, h) : ℝ≥0∞) +
        (highPullCount 𝓕 L M δ w a m (s, h) : ℝ≥0∞))
          ∂(onlineKernel (seededTransfer 𝓕 L M δ w) ν T s) := by
  classical
  obtain ⟨alg, halg⟩ := exists_algorithm_section (seededTransfer 𝓕 L M δ w) s
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hQ : Measurable fun ω : ℕ → Round Unit α ℝ ↦ histPairs (IT.hist T ω) :=
    (measurable_histPairs T).comp (IT.measurable_hist T)
  have hsec : Measurable fun h : Fin T → α × ℝ ↦ (w, (s, h)) := by fun_prop
  have hlow := (measurable_lowIndexCount (𝓕 := 𝓕) (L := L) (M := M) (δ := δ) i m T).comp hsec
  simp only [Function.comp_def] at hlow
  have hsum : Measurable fun h : Fin T → α × ℝ ↦ 1 + (lowIndexCount 𝓕 L M δ w i m (s, h) : ℝ≥0∞) +
      (highPullCount 𝓕 L M δ w a m (s, h) : ℝ≥0∞) := (hlow.const_add 1).add
    ((measurable_highPullCount 𝓕 L M δ w a m T).comp measurable_prodMk_left)
  have hon : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount a h : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_onlineCount a)
  rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T, lintegral_map hon hQ,
    lintegral_map hsum hQ]
  have h0 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ t : Fin T,
      ∀ ht : (t : ℕ) < Fintype.card α, IT.action t ω = (Fintype.equivFin α).symm ⟨t, ht⟩ :=
    ae_all_iff.2 fun t ↦ by
      by_cases ht : (t : ℕ) < Fintype.card α
      · filter_upwards [action_ae_eq_of_lt_seededTransfer halg hseq ht] with ω hω _
        exact hω
      · exact .of_forall fun _ ht' ↦ absurd ht' ht
  have h1 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ t : Fin T,
      Fintype.card α ≤ t → ∀ k, gridIndex 𝓕 L M δ w t (s, histPairs (IT.hist t ω)) k ≤
        gridIndex 𝓕 L M δ w t (s, histPairs (IT.hist t ω)) (IT.action t ω) :=
    ae_all_iff.2 fun t ↦ by
      by_cases ht : Fintype.card α ≤ t
      · filter_upwards [gridIndex_le_gridIndex_action halg hseq ht] with ω hω _
        exact hω
      · exact .of_forall fun _ ht' ↦ absurd ht' ht
  refine lintegral_mono_ae ?_
  filter_upwards [h0, h1] with ω hω0 hω1
  have h := P002.card_le_one_add_card_add_card (A := fun t : Fin T ↦ IT.action t ω)
    (I := fun t ↦ gridIndex 𝓕 L M δ w t (s, histPairs (IT.hist t ω))) hω0 hω1 a i (m : EReal)
  have h' : onlineCount a (histPairs (IT.hist T ω)) ≤
      1 + lowIndexCount 𝓕 L M δ w i m (s, histPairs (IT.hist T ω)) +
        highPullCount 𝓕 L M δ w a m (s, histPairs (IT.hist T ω)) := by
    unfold onlineCount lowIndexCount highPullCount
    convert h <;> rfl
  exact_mod_cast h'

/-- [INC-P013, proof of Theorem `thm:refined`] The decomposition for the rounded learner:
`E N_a(T) ≤ 1 + E 𝒜_T + E 𝓑_T`, for all arms `a`, `i` and every level `m`. -/
lemma lintegral_onlineCount_roundedTransfer_le {ν ν' : Kernel α ℝ} [IsMarkovKernel ν]
    [IsMarkovKernel ν'] {N : SourceSpace α → α → ℕ} (hN : Measurable N) (a i : α) (m : ℝ) (T : ℕ) :
    ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν (roundedTransfer 𝓕 L M δ) T) ≤
      1 + (∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞)
          ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α)) +
        ∫⁻ w, ∫⁻ x, (highPullCount 𝓕 L M δ w a m x : ℝ≥0∞)
          ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) := by
  have hon : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ≥0∞) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  have hlow := measurable_lowIndexCount (𝓕 := 𝓕) (L := L) (M := M) (δ := δ) i m T
  have hloww (w : RoundingSeed α) : Measurable fun x : Source α × (Fin T → α × ℝ) ↦
      (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞) := by
    have h := hlow.comp (measurable_prodMk_left (x := w))
    simpa only [Function.comp_def] using h
  have hhighw (w : RoundingSeed α) := measurable_highPullCount 𝓕 L M δ w a m T
  -- the expectation of `𝒜_T` given the seed is measurable
  have hmeas : Measurable fun w ↦ ∫⁻ x, (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞)
      ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) := by
    simp_rw [fun w ↦ lintegral_gameMeasure_eq hN ν' ν (seededTransfer 𝓕 L M δ w) T (hloww w)]
    have hq : Measurable fun q : RoundingSeed α × SourceSpace α ↦ (q.1, sourceData N q.2) :=
      measurable_fst.prodMk ((measurable_sourceData hN).comp measurable_snd)
    have h := (measurable_lintegral_onlineKernel (measurable_seededTransfer 𝓕 L M δ) ν T hlow).comp
      hq
    simp only [Function.comp_def] at h
    exact h.lintegral_prod_right'
  rw [lintegral_gameMeasure_roundedTransfer 𝓕 L M δ ν' ν N T hon]
  calc _ ≤ ∫⁻ w, (1 + (∫⁻ x, (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞)
          ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T)) +
        ∫⁻ x, (highPullCount 𝓕 L M δ w a m x : ℝ≥0∞)
          ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T)) ∂(seedMeasure α) := by
        refine lintegral_mono fun w ↦ ?_
        have hsum : Measurable fun x : Source α × (Fin T → α × ℝ) ↦
            1 + (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞) + (highPullCount 𝓕 L M δ w a m x : ℝ≥0∞) :=
          ((hloww w).const_add 1).add (hhighw w)
        calc _ ≤ ∫⁻ x, (1 + (lowIndexCount 𝓕 L M δ w i m x : ℝ≥0∞) +
              (highPullCount 𝓕 L M δ w a m x : ℝ≥0∞))
                ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) := by
              rw [lintegral_gameMeasure_eq hN ν' ν _ T hon,
                lintegral_gameMeasure_eq hN ν' ν _ T hsum]
              exact lintegral_mono fun ω ↦
                lintegral_onlineKernel_onlineCount_le w (sourceData N ω) a i m T
          _ = _ := by
              rw [lintegral_add_left ((hloww w).const_add 1), lintegral_add_left measurable_const,
                lintegral_const, measure_univ, mul_one]
    _ = _ := by
        rw [lintegral_add_left (hmeas.const_add 1), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]

/-- [INC-P013, Lemmas `lem:opt-sched` and `lem:opt-fast`] For the two schedules,
`E 𝒜_T = o(log T)`. -/
lemma tendsto_lowIndexCount_div_log (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    {i : α} (hi : (ν i)[id] = bestMean ν) (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    (hM : IsRoundedSchedule M δ) {N' : ℕ → SourceSpace α → α → ℕ} (hN' : ∀ T, Measurable (N' T))
    {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hεa : ε < bestMean ν - (ν a)[id]) :
    Tendsto (fun T : ℕ ↦ (∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M δ w i (bestMean ν - ε) x : ℝ≥0∞)
      ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α)) /
        ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  rcases hM with ⟨hM, rfl⟩ | ⟨ψ, hψ, hM, rfl⟩
  · exact (optimal_arm_schedule hK h𝓕 hL hν hν' hi hid hM hN' ha hε hεa rfl rfl (fun _ ↦ rfl)
      fun _ ↦ rfl).2
  obtain ⟨hC, -, hA⟩ := optimal_arm_bonus hK h𝓕 hL hν hν' hi hid hψ hM.monotoneOn hM.one_le hε rfl
    rfl rfl rfl
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun T : ℕ ↦ (1 + Real.log (Real.log T)) / Real.log T) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hlog).add
      P002.tendsto_log_log_div_log
  have h1 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (.inr hC.ne)
  rw [ENNReal.ofReal_zero, mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_gt_atTop 0] with T hT hΛ
  rw [ENNReal.ofReal_div_of_pos hΛ, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (hA T hT _ (hN' T)) _

/-- [INC-P013, proof of Theorems `thm:refined` and `thm:fast`] `E N_a(T) / log T` is at most
`E 𝓑_T / log T` plus a sequence that tends to `0`. -/
lemma exists_pulls_div_log_le (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    {i : α} (hi : (ν i)[id] = bestMean ν) (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    (hM : IsRoundedSchedule M δ) {N' : ℕ → SourceSpace α → α → ℕ} (hN' : ∀ T, Measurable (N' T))
    {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hεa : ε < bestMean ν - (ν a)[id]) :
    ∃ u : ℕ → ℝ≥0∞, Tendsto u atTop (𝓝 0) ∧ ∀ T : ℕ,
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T) ≤
      u T + (∫⁻ w, ∫⁻ x, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α)) /
          ENNReal.ofReal (Real.log T) := by
  have := hν.1
  have := hν'.1
  have hone : Tendsto (fun T : ℕ ↦ 1 / ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (a := 1) (ENNReal.tendsto_ofReal_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (.inr ENNReal.one_ne_top)
  have hlow := hone.add
    (tendsto_lowIndexCount_div_log hK h𝓕 hL hν hν' hi hid hM hN' ha hε hεa)
  rw [add_zero] at hlow
  refine ⟨_, hlow, fun T ↦ ?_⟩
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (lintegral_onlineCount_roundedTransfer_le (hN' T) a i _ T) _

end Incognita.P013
