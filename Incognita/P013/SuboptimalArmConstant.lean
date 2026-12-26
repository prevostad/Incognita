/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.UpperBound
public import Incognita.P013.ConstantMargin
public import Incognita.P013.OptimalArmRound

/-! # P013: the suboptimal arm and the constant `D_a`

`suboptimal_arm_constant` [INC-P013, Lemma `lem:sub-sched`(b)]: for `μ⋆ < 1` and `ε` small,
`E 𝓑_T ≤ E[D_a(N'_a(T) / log T)] log T + 2γ log T + o(log T)`, for all random source sizes.

The proof is shorter than that of the paper. Given the source, the count of `highPullCount_le_card`
is at most `(D_a(c) + 2γ) log T` plus the deviations of the empirical laws of the arm
(`card_programme_le`), with `c = N'_a(T) / log T` when the source empirical laws of more than
`c₁ log T / 2` values are all near `ν'_a`, and with `c = 0` otherwise. The second event has a
probability that tends to `0` (`exists_source_deviation_sets`), and `D_a(0) < ∞`. Part (a) of the
lemma, and the independence of the source and of the game, are not needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval Topology

namespace Incognita.P013

open Classical in
/-- A variable at most `B` plus the number of empirical laws of an i.i.d. sequence at distance at
least `ϱ / 2` of their law has an expectation at most `B + 128 / ϱ³`. -/
lemma lintegral_le_add_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, Q.map (X j) = P)
    (hind : iIndepFun X Q) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) (T : ℕ) {B : ℝ≥0∞} {f : Ω → ℝ≥0∞}
    (hf : ∀ᵐ ω ∂Q, f ω ≤ B + ∑ n ∈ Icc 1 T, if ϱ / 2 ≤ unitIpm unitW1Class
      ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j ω)) P then 1 else 0) :
    ∫⁻ ω, f ω ∂Q ≤ B + ENNReal.ofReal (128 / ϱ ^ 3) := by
  set E : ℕ → Set Ω := fun n ↦ {ω | ϱ / 2 ≤ unitIpm unitW1Class
    ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j ω)) P}
  have hdev := (w1_empirical.2 hP hX hlaw hind (ϱ / 2)
    ⟨half_pos hϱ.1, by linarith [hϱ.1, hϱ.2]⟩).2
  have hF (n : ℕ) : MeasurableSet (toMeasurable Q (E n)) := measurableSet_toMeasurable _ _
  calc _ ≤ ∫⁻ ω, (B + ∑ n ∈ Icc 1 T, (toMeasurable Q (E n)).indicator 1 ω) ∂Q := by
        refine lintegral_mono_ae (hf.mono fun ω hω ↦ hω.trans ?_)
        refine add_le_add le_rfl (sum_le_sum fun n _ ↦ ?_)
        split_ifs with h
        · rw [Set.indicator_of_mem (subset_toMeasurable _ _ (show ω ∈ E n from h)), Pi.one_apply]
        · exact bot_le
    _ = B + ∑ n ∈ Icc 1 T, Q (E n) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun n _ ↦ measurable_one.indicator (hF n)]
        refine congrArg _ (sum_congr rfl fun n _ ↦ ?_)
        rw [lintegral_indicator_one (hF n), measure_toMeasurable]
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have hshift : ∑ n ∈ Icc 1 T, Q (E n) = ∑ n ∈ range T, Q (E (n + 1)) := by
          rw [range_eq_Ico, sum_Ico_add' (fun n ↦ Q (E n)) 0 T 1]
          rfl
        rw [hshift]
        refine (_root_.sum_le_tsum (range T)).trans (hdev.trans_eq ?_)
        congr 1
        field_simp
        norm_num

/-- For the two schedules of [INC-P013, sec:refined], the rate is `(1 + o(1)) log T`. -/
lemma tendsto_rate_div_log {M : ℕ → ℕ} {δ : ℕ → ℝ} (h : IsRoundedSchedule M δ) :
    Tendsto (fun T : ℕ ↦ δ T / Real.log T) atTop (𝓝 1) := by
  rcases h with ⟨-, rfl⟩ | ⟨ψ, hψ, hM, rfl⟩
  · exact P002.tendsto_explorationRate_div_log
  have h0 : Tendsto (fun T : ℕ ↦ ((M T : ℝ) + 1) * ψ (M T) / Real.log T) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun T : ℕ ↦ 2 * ((M T : ℝ) * ψ (M T) / Real.log T)) ?_ ?_
      (by simpa using hM.tendsto_div.const_mul 2)
    · filter_upwards [eventually_ge_atTop 1] with T hT
      exact div_nonneg (mul_nonneg (by positivity) (hψ.nonneg _ (hM.one_le T hT)))
        (Real.log_natCast_nonneg T)
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have h1 : (1 : ℝ) ≤ M T := by exact_mod_cast hM.one_le T hT
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg T)
      nlinarith [hψ.nonneg _ (hM.one_le T hT)]
  simpa [bonusRate, add_div] using P002.tendsto_explorationRate_div_log.add h0

section Game

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}

/-- For a fixed seed, the count `𝓑_T` is a measurable function of the game. -/
lemma measurable_highPullCount (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (a : α) (m : ℝ) (T : ℕ) :
    Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (highPullCount 𝓕 L M δ w a m x : ℝ≥0∞) := by
  classical
  simp_rw [highPullCount, card_filter, Nat.cast_sum]
  refine Finset.measurable_sum _ fun t _ ↦ (measurable_from_top (f := Nat.cast)).comp
    (Measurable.ite ?_ measurable_const measurable_const)
  have h1 : MeasurableSet {x : Source α × (Fin T → α × ℝ) | (x.2 t).1 = a} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h2 := measurable_prodMk_left (x := w) (measurableSet_gridIndex_lt (𝓕 := 𝓕) (L := L) (M := M)
    (δ := δ) t.isLt.le a (m : EReal)).compl
  simp only [Set.compl_ofPred, not_lt] at h2
  exact (MeasurableSet.const _).inter (h1.inter h2)

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The expectation of a function of the game, source by source. -/
lemma lintegral_gameMeasure_eq {N : SourceSpace α → α → ℕ} (hN : Measurable N) (ν' ν : Kernel α ℝ)
    [IsMarkovKernel ν'] [IsMarkovKernel ν] (π : TransferAlgorithm α) (T : ℕ)
    {f : Source α × (Fin T → α × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gameMeasure ν' N ν π T) =
      ∫⁻ ω, ∫⁻ h, f (sourceData N ω, h) ∂(onlineKernel π ν T (sourceData N ω))
        ∂(sourceMeasure ν') := by
  rw [gameMeasure, Measure.lintegral_compProd hf, sourceLaw,
    lintegral_map hf.lintegral_kernel_prod_right' (measurable_sourceData hN)]

variable [Nonempty α]

omit [Fintype α] in
/-- The online law of a learner at the source data `s` is the law of the history of a section of the
learner in LML's array model. -/
lemma lintegral_onlineKernel_eq_arrayMeasure [Finite α] [DecidableEq α] {π : TransferAlgorithm α}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {s : Source α} {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) = π.policy n (s, x)) (T : ℕ)
    {f : (Fin T → α × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂(onlineKernel π ν T s) = ∫⁻ ω, f (histPairs (Bandits.ArrayModel.hist alg ω T))
      ∂(Bandits.ArrayModel.arrayMeasure ν) := by
  have hker : onlineKernel π ν T s = (Bandits.ArrayModel.arrayMeasure ν).map
      fun ω ↦ histPairs (Bandits.ArrayModel.hist alg ω T) := by
    simp_rw [Bandits.ArrayModel.hist_eq_history]
    exact (onlineKernel_apply_congr ν (fun n x ↦ (halg n x).symm) T).trans
      (onlineKernel_ofAlgorithm_apply (Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure alg ν) T s)
  rw [hker]
  exact lintegral_map hf
    ((measurable_histPairs T).comp (Bandits.ArrayModel.measurable_hist alg T))

open Classical in
/-- The expectation of `𝓑_T` given the source data `s`: a pathwise bound of the count of
`highPullCount_le_card` by `B` plus the deviations of the empirical laws of the arm gives
`E 𝓑_T ≤ B + 128 / ϱ³`. -/
lemma lintegral_onlineKernel_highPullCount_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hM : MonotoneOn M (Set.Ici 1)) (hδ : MonotoneOn δ (Set.Ici 1)) {a : α}
    {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hPν : (P : Measure ℝ) = ν a)
    (w : RoundingSeed α) (s : Source α) (T : ℕ) {m ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) {B : ℝ≥0∞}
    (hB : ∀ X : ℕ → ℝ, (∀ j, X j ∈ Set.Icc (0 : ℝ) 1) →
      (#{n ∈ Icc 1 T | ∃ k ≥ M n, unitProgramme 𝓕 (L a)
        ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint k (X j) (w.2 a j)))
        ((s.1 a : ℝ≥0∞)⁻¹ • ∑ j ∈ range (s.1 a), Measure.dirac (roundPoint k (s.2 a j) (w.1 a j)))
          m n (s.1 a) ≤ ENNReal.ofReal (δ T)} : ℝ≥0∞) ≤ B + ∑ n ∈ Icc 1 T,
        if ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P
          then 1 else 0) :
    ∫⁻ h, (highPullCount 𝓕 L M δ w a m (s, h) : ℝ≥0∞)
        ∂(onlineKernel (seededTransfer 𝓕 L M δ w) ν T s) ≤ B + ENNReal.ofReal (128 / ϱ ^ 3) := by
  obtain ⟨alg, halg⟩ := exists_algorithm_section (seededTransfer 𝓕 L M δ w) s
  rw [lintegral_onlineKernel_eq_arrayMeasure halg T (f := fun h ↦
    (highPullCount 𝓕 L M δ w a m (s, h) : ℝ≥0∞)) ((measurable_highPullCount 𝓕 L M δ w a m T).comp
      measurable_prodMk_left)]
  set Pr := Bandits.ArrayModel.arrayMeasure ν
  have hXm (j : ℕ) : Measurable fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦ ω.2 j a := by fun_prop
  have hlaw (j : ℕ) : Pr.map (fun ω ↦ ω.2 j a) = P := by
    rw [hPν]; exact Bandits.ArrayModel.map_snd_apply_arrayMeasure j a
  have hind : iIndepFun (fun (j : ℕ) (ω : Bandits.ArrayModel.ProbSpace α ℝ) ↦ ω.2 j a) Pr :=
    (Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp (g := fun j : ℕ ↦ (j, a))
      fun _ _ h ↦ (Prod.mk.inj h).1
  have hIcc : ∀ᵐ ω ∂Pr, ∀ j, ω.2 j a ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j ↦ ae_of_ae_map (hXm j).aemeasurable (by
      rw [hlaw j]; exact mem_unitIntervalLaws_iff.1 hP)
  refine lintegral_le_add_deviation hP hXm hlaw hind hϱ T ?_
  filter_upwards [hIcc, highPullCount_le_card (ν := ν) h𝓕 hM hδ a m T w s halg] with ω hω hle
  exact (Nat.cast_le.2 hle).trans (hB _ hω)

omit [Fintype α] [MeasurableSingletonClass α] [Nonempty α] in
/-- Outside a measurable event `B i` whose probability tends to `0`, all the source empirical laws
of the arm `a` of more than `i` values are within `ϱ` of `ν'_a`. -/
lemma exists_source_deviation_sets {ν' : Kernel α ℝ} [IsMarkovKernel ν'] {a : α}
    {P' : ProbabilityMeasure ℝ} (hP' : P' ∈ unitIntervalLaws) (hPν' : (P' : Measure ℝ) = ν' a)
    {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ B : ℕ → Set (SourceSpace α), (∀ i, MeasurableSet (B i)) ∧
      Tendsto (fun i ↦ sourceMeasure ν' (B i)) atTop (𝓝 0) ∧ ∀ i, ∀ ω ∉ B i, ∀ n, i < n →
        unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (ω.2 a j)) P' < ϱ := by
  set E : ℕ → Set (SourceSpace α) := fun n ↦ {ω | ϱ ≤ unitIpm unitW1Class
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ range (n + 1), Measure.dirac (ω.2 a j)) P'}
  have hsum : ∑' n, sourceMeasure ν' (E n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (w1_empirical.2 hP' (X := fun j (ω : SourceSpace α) ↦ ω.2 a j) (fun j ↦ by fun_prop)
      (fun j ↦ (map_eval_sourceMeasure ν' a j).trans hPν'.symm)
      (iIndepFun_stack_sourceMeasure ν' a) ϱ hϱ).2
  refine ⟨fun i ↦ ⋃ k, toMeasurable (sourceMeasure ν') (E (k + i)),
    fun i ↦ .iUnion fun k ↦ measurableSet_toMeasurable _ _, ?_, fun i ω hω n hin ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ hsum) (fun _ ↦ bot_le) fun i ↦ ?_
    refine (measure_iUnion_le _).trans_eq ?_
    simp_rw [measure_toMeasurable]
  · by_contra! h
    refine hω (Set.mem_iUnion.2 ⟨n - 1 - i, subset_toMeasurable _ _ ?_⟩)
    have hn : n - 1 - i + i + 1 = n := by omega
    simp only [E, Set.mem_ofPred_eq, hn]
    exact h

end Game

/-- [INC-P013, Lemma `lem:sub-sched`(b)] If `μ⋆ < 1`, for `ε` small enough and all random source
sizes, `E 𝓑_T ≤ E[D_a(N'_a(T) / log T)] log T + 2 γ log T + o(log T)`. `K ≥ 2` and the margin of the
optimal arm (`_hi`, `_hid`) are not used (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem suboptimal_arm_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (_hi : (ν i)[id] = bestMean ν)
    (_hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (hM : IsRoundedSchedule M δ) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hμ : bestMean ν < 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (min 1 (bestMean ν - (ν a)[id])), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ N' : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (N' T)) → ∀ κ : ℝ, 0 < κ →
      ∀ᶠ T : ℕ in atTop,
        ∫⁻ w, ∫⁻ x, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) x : ℝ≥0∞)
          ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) ≤
        (∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν')) * ENNReal.ofReal (Real.log T) +
        ENNReal.ofReal ((2 * γ + κ) * Real.log T) := by
  classical
  have := hν.1
  have := hν'.1
  obtain ⟨hMmono, -, hMtop, hδmono, -⟩ := isRoundedSchedule_properties hM
  set P : ProbabilityMeasure ℝ := ⟨ν a, inferInstance⟩ with hPdef
  set P' : ProbabilityMeasure ℝ := ⟨ν' a, inferInstance⟩ with hP'def
  have hP : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hν.2 a)
  have hP' : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hν'.2 a)
  set D : ℝ → ℝ := unitArmConstant 𝓕 L ν ν' a with hDdef
  have hD0 (c : ℝ) : 0 ≤ D c := Real.sInf_nonneg fun y hy ↦ hy.1.le
  obtain ⟨c₁, hc₁, ℓ, hℓ, ϱ, hϱ, hJ⟩ := exists_uniform_margin h𝓕 (hL a) hP hP' ha hμ hγ
  have hg : 0 < min 1 (bestMean ν - (ν a)[id]) := lt_min one_pos (sub_pos.2 ha)
  have hm0 : 0 < min ϱ (min 1 (bestMean ν - (ν a)[id])) := lt_min hϱ.1 hg
  refine ⟨min ϱ (min 1 (bestMean ν - (ν a)[id])) / 2, ⟨half_pos hm0,
    (half_lt_self hm0).trans_le (min_le_right _ _)⟩, fun ε hε N' hN' κ hκ ↦ ?_⟩
  have hεϱ : |bestMean ν - ε - bestMean ν| ≤ ϱ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε.1]
    linarith [hε.2, min_le_left ϱ (min 1 (bestMean ν - (ν a)[id]))]
  obtain ⟨B, hBm, hBlim, hBdev⟩ := exists_source_deviation_sets (ν' := ν') hP' rfl
    (ϱ := ϱ / 2) ⟨half_pos hϱ.1, by linarith [hϱ.1, hϱ.2]⟩
  -- the conditions on the horizon
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hMtop |>.eventually_ge_atTop (2 / ϱ))
  have hsmall : ∀ᶠ T : ℕ in atTop, sourceMeasure ν' (B ⌊c₁ * Real.log T / 2⌋₊) *
      ENNReal.ofReal (D 0) < ENNReal.ofReal (κ / 2) := by
    have h : Tendsto (fun T : ℕ ↦ sourceMeasure ν' (B ⌊c₁ * Real.log T / 2⌋₊) *
        ENNReal.ofReal (D 0)) atTop (𝓝 (0 * ENNReal.ofReal (D 0))) :=
      ENNReal.Tendsto.mul_const (hBlim.comp (tendsto_nat_floor_atTop.comp
        ((hlog.const_mul_atTop hc₁).atTop_div_const two_pos))) (.inr ENNReal.ofReal_ne_top)
    rw [zero_mul] at h
    exact h.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hκ))
  filter_upwards [hlog.eventually_gt_atTop 0, (tendsto_rate_div_log hM).eventually_lt_const hℓ,
    hlog.eventually_ge_atTop (n₀ / (2 * γ)), hlog.eventually_ge_atTop (128 / ϱ ^ 3 / (κ / 2)),
    hsmall] with T hΛ hδT hn₀T hϱT hBT
  set Λ := Real.log T with hΛdef
  set b := ⌊c₁ * Λ / 2⌋₊ with hb
  have hδΛ : δ T ≤ ℓ * Λ := ((div_lt_iff₀ hΛ).1 hδT).le
  have hMn (n : ℕ) (hn : 2 * γ * Λ < n) : 2 / ϱ ≤ M n := by
    refine hn₀ n (Nat.cast_le (α := ℝ).1 (le_trans ?_ hn.le))
    rwa [div_le_iff₀' (by positivity)] at hn₀T
  have hIcc : ∀ᵐ ω ∂(sourceMeasure ν'), ∀ j, ω.2 a j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j ↦ ae_of_ae_map (f := fun ω : SourceSpace α ↦ ω.2 a j)
      (by fun_prop : Measurable _).aemeasurable (by
        rw [map_eval_sourceMeasure ν' a j]; exact hν'.2 a)
  have hDm : Measurable fun ω ↦ ENNReal.ofReal (D ((N' T ω a : ℝ) / Λ)) :=
    (measurable_from_top (f := fun n : ℕ ↦ ENNReal.ofReal (D ((n : ℝ) / Λ)))).comp
      ((measurable_pi_apply a).comp (hN' T))
  -- the expectation, for a fixed seed
  have hinner (w : RoundingSeed α) :
      ∫⁻ x, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M δ w) T) ≤
      (∫⁻ ω, ENNReal.ofReal (D ((N' T ω a : ℝ) / Λ)) ∂(sourceMeasure ν')) * ENNReal.ofReal Λ +
        ENNReal.ofReal ((2 * γ + κ) * Λ) := by
    rw [lintegral_gameMeasure_eq (hN' T) ν' ν _ T
      (measurable_highPullCount 𝓕 L M δ w a (bestMean ν - ε) T)]
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (D ((N' T ω a : ℝ) / Λ)) * ENNReal.ofReal Λ +
          ((B b).indicator (fun _ ↦ ENNReal.ofReal (D 0) * ENNReal.ofReal Λ) ω +
            (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3)))) ∂(sourceMeasure ν') := by
          refine lintegral_mono_ae (hIcc.mono fun ω hω ↦ ?_)
          have hX' (j : ℕ) : (sourceData (N' T) ω).2 a j ∈ Set.Icc (0 : ℝ) 1 := by
            simp only [sourceData]
            split_ifs
            exacts [hω j, ⟨le_rfl, zero_le_one⟩]
          -- the bound with the ratio `c`
          have key (c : ℝ) (hc : 0 ≤ c) (hcn : c * Λ ≤ N' T ω a)
              (hsrc : c < c₁ ∨ 1 ≤ N' T ω a ∧ unitIpm unitW1Class ((N' T ω a : ℝ≥0∞)⁻¹ •
                ∑ j ∈ range (N' T ω a), Measure.dirac ((sourceData (N' T) ω).2 a j)) P' < ϱ / 2) :
              ∫⁻ h, (highPullCount 𝓕 L M δ w a (bestMean ν - ε) (sourceData (N' T) ω, h) : ℝ≥0∞)
                ∂(onlineKernel (seededTransfer 𝓕 L M δ w) ν T (sourceData (N' T) ω)) ≤
              ENNReal.ofReal (D c) * ENNReal.ofReal Λ +
                (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3)) := by
            refine (lintegral_onlineKernel_highPullCount_le h𝓕 hMmono hδmono hP rfl w _ T hϱ
              fun X hX ↦ card_programme_le hP hP' (x := D c + 2 * γ) (x₀ := 2 * γ) hϱ.1 hΛ
                (by linarith [hD0 c]) (by linarith [hD0 c]) (fun r hr hrP r' hr' ↦
                  hJ r hr hrP r' c hc hr' _ hεϱ) hδΛ hMn T (w.2 a) (w.1 a) hX hX' hcn
                    hsrc).trans_eq ?_
            rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hD0 c) hΛ.le) (by positivity),
              ENNReal.ofReal_mul (hD0 c), add_assoc]
          by_cases hωB : ω ∈ B b
          · -- on the bad event, forget the source
            rw [Set.indicator_of_mem hωB]
            exact (key 0 le_rfl (by simp) (.inl hc₁)).trans le_add_self
          · rw [Set.indicator_of_notMem hωB, zero_add]
            refine key _ (by positivity) (div_mul_cancel₀ _ hΛ.ne').le ?_
            refine (lt_or_ge _ _).imp_right fun hcc ↦ ?_
            have hbn : b < N' T ω a := by
              refine Nat.cast_lt (α := ℝ).1 ((Nat.floor_le (by positivity)).trans_lt ?_)
              have h1 := (le_div_iff₀ hΛ).1 hcc
              have h2 := mul_pos hc₁ hΛ
              linarith
            refine ⟨by omega, ?_⟩
            have heq : ∑ j ∈ range (N' T ω a), Measure.dirac ((sourceData (N' T) ω).2 a j) =
                ∑ j ∈ range (N' T ω a), Measure.dirac (ω.2 a j) :=
              sum_congr rfl fun j hj ↦ by simp [sourceData, mem_range.1 hj]
            rw [heq]
            exact hBdev b ω hωB _ hbn
      _ = (∫⁻ ω, ENNReal.ofReal (D ((N' T ω a : ℝ) / Λ)) ∂(sourceMeasure ν')) *
            ENNReal.ofReal Λ + (sourceMeasure ν' (B b) * ENNReal.ofReal (D 0) * ENNReal.ofReal Λ +
              (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3))) := by
          rw [lintegral_add_left (hDm.mul_const _), lintegral_mul_const _ hDm,
            lintegral_add_left (measurable_const.indicator (hBm b)),
            lintegral_indicator_const (hBm b), lintegral_const, measure_univ, mul_one]
          ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc _ ≤ ENNReal.ofReal (κ / 2) * ENNReal.ofReal Λ +
                (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (κ / 2 * Λ)) := by
                gcongr
                rwa [div_le_iff₀' (half_pos hκ)] at hϱT
            _ = _ := by
                rw [← ENNReal.ofReal_mul (half_pos hκ).le, ← ENNReal.ofReal_add (by positivity)
                  (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1
                ring
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end Incognita.P013
