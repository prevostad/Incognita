/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P013.EmptyIndex
public import Incognita.P013.HatFunctions
public import Incognita.P013.OptimalArmRound
public import Incognita.P013.SuboptimalArm

/-! # P013, prop:grid-barrier: one round on a fine grid

Steps 1 to 3 of the proof of [INC-P013, Proposition `prop:grid-barrier`], at one round `t` and for
fixed source data. On the grid `S_m`:

* a law with a density at most `B` gives a mass at most `B / m` to a point of the grid after
  rounding (`roundLaw_singleton_le`), so the support of `n'` rounded source values has mass at most
  `n' B / m` (`roundLaw_real_image_le`, Step 1);
* by Hoeffding's inequality, the rounded rewards rarely put more than the mass `ϑ` on this support
  (`lintegral_streamMeasure_indicator_le`, Step 2);
* when they do not, `lem:almost-empty` makes the index `-∞` (`lawIndex_empVec_eq_bot`, Step 3).

Hence the index of an arm with more than `m₀` pulls is not `-∞` with a small probability
(`lintegral_onlineKernel_gridIndex_ne_bot_le`). In Step 1 the uniform variable of the rounding is
fixed: the points rounded to a given point of the grid are in an interval of length `1 / m`, which
replaces the integral of the hat function. In Step 2 the seed of the target is integrated for a
fixed source, and the bound is for one round instead of the event `𝒢_T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P013

/-! ### Step 1: the mass of the source support -/

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Step 1] For a fixed uniform `w`, the points
of `[0, 1]` rounded to a point of the grid `S_m` have Lebesgue measure at most `1 / m`. -/
lemma volume_roundPoint_eq_le {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) {y : ℝ}
    (hy : y ∈ unitGrid m) :
    volume ({x | roundPoint m x w = y} ∩ Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  have hfl (i : ℕ) : ⌊(m : ℝ) * ((i : ℝ) / m)⌋₊ = i := by
    rw [mul_div_cancel₀ _ hm'.ne', Nat.floor_natCast]
  have hsub : {x | roundPoint m x w = (i : ℝ) / m} ∩ Set.Icc (0 : ℝ) 1 ⊆
      Set.Icc (((i : ℝ) - 1 + w) / m) (((i : ℝ) + w) / m) := by
    rintro x ⟨hx, hx01⟩
    replace hx : roundPoint m x w = (i : ℝ) / m := hx
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hm'.le) hx01.1
        rw [Nat.cast_zero]
        linarith [hw.2]
      · by_contra! hlt
        have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
        have h := (roundPoint_le_iff hm hx01 hw (s := ((i - 1 : ℕ) : ℝ) / m) (by positivity)).2
          (by rw [hfl, h1]; exact hlt.le)
        rw [hx, div_le_div_iff_of_pos_right hm', h1] at h
        linarith
    · have h := (roundPoint_le_iff hm hx01 hw (s := (i : ℝ) / m) (by positivity)).1
        hx.le
      rwa [hfl] at h
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

variable {B : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P] {f : ℝ → ℝ≥0∞}

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Step 1] The rounding of a law of `[0, 1]`
with a density at most `B` gives a mass at most `B / m` to each point of the grid `S_m`. -/
lemma roundLaw_singleton_le (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hB : 0 ≤ B)
    (hfB : ∀ x, f x ≤ ENNReal.ofReal B) (hPf : P = volume.withDensity f) {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : y ∈ unitGrid m) : roundLaw m P {y} ≤ ENNReal.ofReal (B / m) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hE := (measurable_roundPoint m) (measurableSet_singleton y)
  rw [roundLaw, Measure.map_apply (measurable_roundPoint m) (measurableSet_singleton y),
    Measure.prod_apply_symm hE]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (B / m)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_Ico_uniform] with w hw
  have hEw : MeasurableSet {x | roundPoint m x w = y} := measurable_prodMk_right hE
  calc P {x | roundPoint m x w = y}
  _ = P ({x | roundPoint m x w = y} ∩ Set.Icc (0 : ℝ) 1) :=
    (measure_inter_conull (ae_iff.1 hP)).symm
  _ ≤ ENNReal.ofReal B * volume ({x | roundPoint m x w = y} ∩ Set.Icc (0 : ℝ) 1) := by
    rw [hPf, withDensity_apply _ (hEw.inter measurableSet_Icc), ← setLIntegral_const]
    exact lintegral_mono fun x ↦ hfB x
  _ ≤ ENNReal.ofReal B * ENNReal.ofReal (1 / m) := by
    gcongr
    exact volume_roundPoint_eq_le hm hw hy
  _ = ENNReal.ofReal (B / m) := by rw [← ENNReal.ofReal_mul hB, mul_one_div]

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, (eq:gb-mass)] The support of `n'` values of
the grid `S_m` has mass at most `n' B / m` for the rounded law. -/
lemma roundLaw_real_image_le (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hB : 0 ≤ B)
    (hfB : ∀ x, f x ≤ ENNReal.ofReal B) (hPf : P = volume.withDensity f) {m : ℕ} (hm : 1 ≤ m)
    {x' : ℕ → ℝ} (hx' : ∀ j, x' j ∈ unitGrid m) (n' : ℕ) :
    (roundLaw m P).real ↑((range n').image x') ≤ n' * (B / m) := by
  have := isProbabilityMeasure_roundLaw m P
  rw [← sum_measureReal_singleton]
  refine (sum_le_card_nsmul _ _ (B / m) fun y hy ↦ ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (roundLaw_singleton_le hP hB hfB hPf hm (hx' j))
  · rw [nsmul_eq_mul]
    gcongr
    exact card_image_le.trans_eq (card_range n')

/-! ### Step 3: the index is empty -/

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Step 3] If the `n` target values on the
grid `S_m` put a mass at most `ϑ` on the support of the `n'` source values, and the budget is small,
the index on the grid is `-∞`. -/
lemma lawIndex_empVec_eq_bot {m n n' : ℕ} {x : Fin n → ℝ} {x' : ℕ → ℝ}
    (hx : ∀ j, x j ∈ unitGrid m) (hx' : ∀ j, x' j ∈ unitGrid m) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    {l δ ϑ : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1)
    (hmass : ∑ j, (↑((range n').image x') : Set ℝ).indicator 1 (x j) ≤ n * ϑ)
    (hsmall : ϑ + √(δ / (2 * n)) + δ / n' < 1 - l) :
    lawIndex ((fun f (y : unitGrid m) ↦ f y) '' unitTvClass) l n
      (empVec (fun y : unitGrid m ↦ ∑ j, if x j = (y : ℝ) then 1 else 0) n) n'
      (empVec (fun y : unitGrid m ↦ ∑ j ∈ range n', if x' j = (y : ℝ) then 1 else 0) n') δ = ⊥ := by
  have hfreq (y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {A : Set ℝ} (hA : MeasurableSet A) :
      ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (y j)).real A =
        (∑ j ∈ range n, A.indicator 1 (y j)) / n := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := TauCeti.Probability.empiricalMeasure_apply_toReal (x := y) (n := n) hA
    rwa [TauCeti.Probability.empiricalMeasure_toMeasure, ← smul_sum, inv_mul_eq_div] at h
  set A' : Finset ℝ := (range n').image x'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0' : (0 : ℝ) < n' := Nat.cast_pos.2 hn'
  -- the target values as a sequence
  set z : ℕ → ℝ := fun j ↦ if h : j < n then x ⟨j, h⟩ else x' 0 with hz_def
  have hz (j : ℕ) : z j ∈ unitGrid m := by
    simp only [hz_def]
    split_ifs
    exacts [hx _, hx' 0]
  have hzx (j : Fin n) : z j = x j := by simp [hz_def]
  simp only [← hzx] at hmass ⊢
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (A' : Set ℝ).indicator (1 : ℝ → ℝ) (z j)) n] at hmass
  simp_rw [fun y : unitGrid m ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ if z j = (y : ℝ) then 1 else 0) n]
  obtain ⟨hP, hPS⟩ := empirical_compl_unitGrid hn hz
  obtain ⟨hP', hPS'⟩ := empirical_compl_unitGrid hn' hx'
  rw [← lawVec_empirical, ← lawVec_empirical, ← le_bot_iff]
  have hS := fun y ↦ mem_Icc_of_mem_unitGrid m (y := y)
  refine (lawIndex_le_unitLawIndex hS hPS hPS' unitTvClass l n n' δ).trans_eq ?_
  rw [unitLawIndex, sSup_eq_bot]
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, -⟩
  refine absurd ⟨p.1, h1, p.2, h2, h4, h3⟩ (almost_empty_index (Ph := ⟨_, hP⟩) (Ph' := ⟨_, hP'⟩)
    (mem_unitIntervalLaws_of_compl_eq_zero hS hPS) (mem_unitIntervalLaws_of_compl_eq_zero hS hPS')
    A'.measurableSet (fun y hy ↦ ?_) hϑ hn hn' hδ hl ?_ ?_ hsmall)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hS _ (hx' j)
  · refine (hfreq x' hn' A'.measurableSet).trans ?_
    rw [sum_congr rfl fun j hj ↦ Set.indicator_of_mem
      (Finset.mem_coe.2 (Finset.mem_image_of_mem x' hj)) _]
    simp [hn0'.ne']
  · refine (hfreq z hn A'.measurableSet).trans_le ?_
    rwa [div_le_iff₀' hn0]

/-! ### Step 2: the deviation of the overlap -/

section Round

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Step 2] Hoeffding's inequality for the
number of the first `n` rounded rewards of `k` in a set of mass at most `ϑ - ρ`, over the seed of
the target and the rewards. -/
lemma lintegral_streamMeasure_indicator_le (k : α) (m n : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    {ϑ ρ : ℝ} (hρ : 0 ≤ ρ) (hmass : (roundLaw m (ν k)).real A ≤ ϑ - ρ) :
    ∫⁻ W, Bandits.streamMeasure ν {x | (n : ℝ) * ϑ <
        ∑ j : Fin n, A.indicator 1 (roundPoint m (x j k) (W k j))}
      ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ≤
    ENNReal.ofReal (Real.exp (-(2 * ρ ^ 2 * n))) := by
  set U := Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hXm (j : ℕ) : Measurable fun x : ℕ → α → ℝ ↦ x j k := by fun_prop
  have hRm (j : ℕ) : Measurable fun z : (α → ℕ → I) × (ℕ → α → ℝ) ↦
      roundPoint m (z.2 j k) (z.1 k j) := measurable_roundPoint_comp m (by fun_prop) (by fun_prop)
  have hAm : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hA
  have hind := (iIndepFun_roundPoint_stack m k hXm
    (Bandits.iIndepFun_eval_streamMeasure'' ν k)).comp (fun _ ↦ A.indicator (1 : ℝ → ℝ))
      fun _ ↦ hAm
  have hmean (j : ℕ) : ∫ z, (A.indicator (1 : ℝ → ℝ) ∘ fun z : (α → ℕ → I) × (ℕ → α → ℝ) ↦
      roundPoint m (z.2 j k) (z.1 k j)) z ∂(U.prod (Bandits.streamMeasure ν)) =
        (roundLaw m (ν k)).real A := by
    rw [← map_roundPoint_stack m k hXm
      (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j k).map_eq) j,
      ← integral_indicator_one hA, integral_map (hRm j).aemeasurable hAm.aestronglyMeasurable]
    rfl
  have hH := measureReal_add_le_sum_range_le hind (fun j ↦ (hAm.comp (hRm j)).aemeasurable)
    (fun j ↦ ae_of_all _ fun z ↦ by
      by_cases h : roundPoint m (z.2 j k) (z.1 k j) ∈ A <;> simp [h]) hmean n
      (y := n * ρ) (by positivity)
  have hset : MeasurableSet {z : (α → ℕ → I) × (ℕ → α → ℝ) | (n : ℝ) * ϑ <
      ∑ j : Fin n, A.indicator (1 : ℝ → ℝ) (roundPoint m (z.2 j k) (z.1 k j))} :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ ↦ hAm.comp (hRm j))
  refine (Measure.prod_apply hset).symm.trans_le ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun z hz ↦ ?_).trans (hH.trans_eq ?_))
  · rw [Set.mem_ofPred_eq, Fin.sum_univ_eq_sum_range
      (fun j ↦ A.indicator (1 : ℝ → ℝ) (roundPoint m (z.2 j k) (z.1 k j)))] at hz
    refine le_trans ?_ hz.le
    rw [← mul_add]
    gcongr
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · congr 1
      field_simp

variable [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}

omit [IsMarkovKernel ν] in
/-- The event of prop:grid-barrier at the round `t`, on the seed and on the game: the arm `k` has
more than `m₀` pulls and its index is not `-∞`. -/
lemma measurableSet_gridIndex_ne_bot [Finite α] (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ)
    (δ : ℕ → ℝ) (m₀ t : ℕ) (k : α) :
    MeasurableSet {p : RoundingSeed α × (Source α × (Fin t → α × ℝ)) |
      m₀ < onlineCount k p.2.2 ∧ gridIndex 𝓕 L M δ p.1 t p.2 k ≠ ⊥} :=
  (measurableSet_lt measurable_const ((measurable_onlineCount k).comp measurable_snd.snd)).inter
    ((Set.to_countable {z | rateIndex ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) L (δ t) z k
      ≠ ⊥}).measurableSet.preimage (measurable_gridStat (M t) t))

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Steps 2 and 3] **One round, given the
source.** Suppose that the support of the rounded source values of `k` has mass at most `ϑ - ρ` for
the rounded law of `k`, and that the budget is small for more than `m₀` pulls. Then, over the seed
of the target and the game, the arm `k` has more than `m₀` pulls and an index other than `-∞` at the
round `t` with probability at most `(t + 1) e^{-2 ρ² m₀}`. -/
lemma lintegral_onlineKernel_gridIndex_ne_bot_le [Fintype α] [Nonempty α] (W' : α → ℕ → I)
    (s : Source α) {t m₀ : ℕ} {k : α} (hn' : 1 ≤ s.1 k) {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ t) {ϑ ρ : ℝ} (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) (hρ : 0 ≤ ρ)
    (hmass : (roundLaw (M t) (ν k)).real
      ↑((range (s.1 k)).image fun j ↦ roundPoint (M t) (s.2 k j) (W' k j)) ≤ ϑ - ρ)
    (hsmall : ∀ n : ℕ, m₀ < n → ϑ + √(δ t / (2 * n)) + δ t / s.1 k < 1 - l) :
    ∫⁻ W, onlineKernel (seededTransfer unitTvClass (fun _ ↦ l) M δ (W', W)) ν t s
        {h | m₀ < onlineCount k h ∧
          gridIndex unitTvClass (fun _ ↦ l) M δ (W', W) t (s, h) k ≠ ⊥}
      ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ≤
    (t + 1 : ℕ) * ENNReal.ofReal (Real.exp (-(2 * ρ ^ 2 * m₀))) := by
  classical
  set U := Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  set A : Set ℝ := ↑((range (s.1 k)).image fun j ↦ roundPoint (M t) (s.2 k j) (W' k j)) with hA_def
  have hA : MeasurableSet A := Finset.measurableSet _
  -- the deviation event on `n` observations
  set D : (α → ℕ → I) → (n : ℕ) → (Fin n → ℝ) → Prop := fun W n x ↦ m₀ < n ∧
    (n : ℝ) * ϑ < ∑ j : Fin n, A.indicator 1 (roundPoint (M t) (x j) (W k j)) with hD
  have hpt (W : α → ℕ → I) : onlineKernel (seededTransfer unitTvClass (fun _ ↦ l) M δ (W', W)) ν t s
      {h | m₀ < onlineCount k h ∧ gridIndex unitTvClass (fun _ ↦ l) M δ (W', W) t (s, h) k ≠ ⊥} ≤
        ∑ n ∈ range (t + 1), Bandits.streamMeasure ν {x | D W n fun j ↦ x j k} := by
    obtain ⟨alg, halg⟩ := exists_algorithm_section (seededTransfer unitTvClass (fun _ ↦ l) M δ
      (W', W)) s
    have hB := (measurableSet_gridIndex_ne_bot unitTvClass (fun _ : α ↦ l) M δ m₀ t k).preimage
      (f := fun h : Fin t → α × ℝ ↦ ((W', W), (s, h))) (by fun_prop)
    rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg t]
    refine (Measure.map_apply ((measurable_histPairs t).comp (IT.measurable_hist t)) hB).trans_le ?_
    calc _ ≤ (trajMeasure alg (Environment.bandit ν)) {ω | ∃ t' < t + 1,
          D W (pullCount IT.action k t' ω) (LMLExplore.armObs IT.action IT.feedback k t' ω)} := by
          refine measure_mono fun ω hω ↦ ⟨t, lt_add_one t, ?_⟩
          obtain ⟨h1, h2⟩ := hω
          have hc := onlineCount_histPairs_history (O := IT.obs) (A := IT.action) (R := IT.feedback)
            k t ω
          replace h1 : m₀ < pullCount IT.action k t ω := lt_of_lt_of_eq h1 hc
          refine ⟨h1, ?_⟩
          by_contra! hle
          refine h2 ((gridIndex_history (O := IT.obs) (A := IT.action) (R := IT.feedback)
            unitTvClass (fun _ ↦ l) M δ (W', W) s t k ω).trans ?_)
          exact lawIndex_empVec_eq_bot (fun _ ↦ roundPoint_mem_unitGrid _ _ _)
            (fun _ ↦ roundPoint_mem_unitGrid _ _ _) (by omega) hn' hl hδ hϑ hle (hsmall _ h1)
      _ ≤ Bandits.streamMeasure ν {x | ∃ n < t + 1, D W n fun j ↦ x j k} :=
        LMLExplore.measure_exists_lt_pullCount_armObs_le
          (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)) k (t + 1) (D W)
      _ ≤ _ := by
        refine le_trans (measure_mono fun x hx ↦ ?_) (measure_biUnion_finset_le _ _)
        obtain ⟨n, hn, hx⟩ := hx
        exact Set.mem_biUnion (mem_range.2 hn) hx
  have hterm (n : ℕ) : Measurable fun W ↦ Bandits.streamMeasure ν {x | D W n fun j ↦ x j k} := by
    have hsum : Measurable fun z : (α → ℕ → I) × (ℕ → α → ℝ) ↦
        ∑ j : Fin n, A.indicator (1 : ℝ → ℝ) (roundPoint (M t) (z.2 j k) (z.1 k j)) :=
      Finset.measurable_sum _ fun j _ ↦ (measurable_one.indicator hA).comp
        (measurable_roundPoint_comp (M t) (by fun_prop) (by fun_prop))
    have h : MeasurableSet {z : (α → ℕ → I) × (ℕ → α → ℝ) | D z.1 n fun j ↦ z.2 j k} :=
      (MeasurableSet.const (m₀ < n)).inter (measurableSet_lt measurable_const hsum)
    exact measurable_measure_prodMk_left h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun n _ ↦ hterm n]
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (Real.exp (-(2 * ρ ^ 2 * m₀)))) fun n _ ↦ ?_).trans
    (by rw [card_range, nsmul_eq_mul])
  by_cases hn : m₀ < n
  · simp only [hD, hn, true_and]
    refine (lintegral_streamMeasure_indicator_le k (M t) n hA hρ hmass).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    gcongr
  · simp [hD, hn]

end Round

end Incognita.P013
