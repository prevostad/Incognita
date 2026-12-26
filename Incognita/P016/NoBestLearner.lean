/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.WassersteinEmpirical
public import Incognita.P016.CappedExplore
public import Incognita.P016.CeilingFormula
public import Incognita.P016.LearnerRate
public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.UnitStacks

/-! # P016, cor:nobest: no learner is optimal for all sizes

Proof of `Incognita.Statements.P016.no_best_learner` [INC-P016, Corollary `cor:nobest`]. As in the
paper, the size of the source `a` is `⌊g(T) log T⌋`, with `g` the rate of [INC-P016, Proposition
`prop:scale`] for the learner `π`, and the bound on `π` is that proposition. The other sources have
size `0` here; the paper gives all of them the size of `a`.

The statement asks only that a learner `π'` exists. The paper takes Capped-Transfer; here it is the
learner of `Incognita.P016.exists_cappedExplore`, whose cap is the estimated ceiling of
Capped-Transfer (`sourceCeiling`) for an arm with at least `⌊g(T) log T⌋` source values, and `2` for
the others. An arm with few source values is explored; a large source is trusted up to the bonus
`3ϱ_T → 0`, which hides the error `ϱ_T` of the estimated ceiling of `a`.

* `measure_le_abs_sourceCeiling_sub_le`: the estimated ceiling is close to the ceiling.
* `isConsistentOnAllSizes_of_index`: the learner is consistent for all deterministic sizes.
* `no_best_learner`: the corollary.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning LMLExplore.Identification
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

section Ceiling

variable {α : Type*} [Finite α] [MeasurableSpace α] {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {ν' : Kernel α ℝ}

/-- With deterministic sizes `n`, the estimated ceiling of an arm with `n_k ≥ 1` source values is at
distance at least `ϱ` from its ceiling with probability at most `2 (⌈2/ϱ⌉ - 1) e^{-n_k ϱ²/2}`: the
ceiling is `1`-Lipschitz in `W₁` [INC-P016, Lemma `lem:ceiling`], and [INC-P013, Lemma
`lem:w1-emp`]. -/
lemma measure_le_abs_sourceCeiling_sub_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) {k : α} (hL : 0 ≤ L k)
    (hν' : ν' ∈ unitBandits α) {n : α → ℕ} (hn : 1 ≤ n k) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    sourceMeasure ν' {ω | ϱ ≤ |sourceCeiling 𝓕 L (sourceData (constSize n) ω) k -
        unitCeiling 𝓕 (L k) (ν' k)|} ≤
      ENNReal.ofReal (2 * ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) *
        Real.exp (-(2 * (n k : ℝ) * (ϱ / 2) ^ 2))) := by
  have : Countable α := Finite.to_countable
  have hν'1 : IsMarkovKernel ν' := hν'.1
  obtain ⟨P', hP'⟩ : ∃ P' : ProbabilityMeasure ℝ, (P' : Measure ℝ) = ν' k :=
    ⟨⟨ν' k, inferInstance⟩, rfl⟩
  have hP'm : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' ▸ hν'.2 k)
  refine le_trans (measure_mono_ae ?_) (P013.measure_le_unitIpm_empirical_le hP'm
    (X := fun j (ω : SourceSpace α) ↦ ω.2 k j) (fun j ↦ by fun_prop)
    (fun j ↦ by rw [hP']; exact map_eval_sourceMeasure ν' k j) (iIndepFun_stack_sourceMeasure ν' k)
    hϱ hn)
  filter_upwards [ae_mem_unitSourceSpace hν'.2] with ω hω h
  refine le_trans h ?_
  -- the source data keep the values of the stack below `n k`
  have hcard : (Finset.range (n k)).card ≠ 0 := by simpa using Nat.one_le_iff_ne_zero.1 hn
  have hE : LMLExplore.empiricalLaw (Finset.range (sourceCount k (sourceData (constSize n) ω)))
      (fun _ ↦ ()) ((sourceData (constSize n) ω).2 k) () =
        ((n k : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n k), Measure.dirac (ω.2 k j) := by
    change LMLExplore.empiricalLaw (Finset.range (n k)) (fun _ ↦ ())
      (fun j ↦ if j < n k then ω.2 k j else 0) () = _
    rw [LMLExplore.empiricalLaw_eq_smul_sum (by simpa using hcard)]
    simp only [Finset.filter_true, Finset.card_range]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.1 hj)]
  have hs : ∀ j, (sourceData (constSize n) ω).2 k j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    change (if j < n k then ω.2 k j else 0) ∈ Set.Icc (0 : ℝ) 1
    split_ifs
    exacts [hω k j, ⟨le_rfl, zero_le_one⟩]
  have hprob : IsProbabilityMeasure
      (((n k : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n k), Measure.dirac (ω.2 k j)) := by
    rw [← hE]
    exact LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by
      simpa [sourceCount, sourceData, constSize] using hcard)
  have hEm : (⟨_, hprob⟩ : ProbabilityMeasure ℝ) ∈ unitIntervalLaws := by
    refine mem_unitIntervalLaws_iff.2 (mem_ae_iff.2 ?_)
    change (((n k : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n k), Measure.dirac (ω.2 k j))
      (Set.Icc (0 : ℝ) 1)ᶜ = 0
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hω k _]
  rw [sourceCeiling_eq 𝓕 L hs, hE, ← hP']
  exact ceiling_formula.2.2 𝓕 h𝓕 ⟨_, hprob⟩ P' hEm hP'm (L k) hL

/-- The previous bound for sizes and errors at a horizon `T` with `2/ϱ ≤ T` and
`n_k ϱ² ≥ 6 log T`. -/
lemma mul_measure_le_abs_sourceCeiling_sub_le_one (h𝓕 : 𝓕 ∈ unitDistanceClasses) {k : α}
    (hL : 0 ≤ L k) (hν' : ν' ∈ unitBandits α) {n : α → ℕ} (hn : 1 ≤ n k) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {T : ℕ} (hT : 2 ≤ T) (h1 : 2 / ϱ ≤ T) (h2 : 6 * Real.log T ≤ n k * ϱ ^ 2) :
    T * sourceMeasure ν' {ω | ϱ ≤ |sourceCeiling 𝓕 L (sourceData (constSize n) ω) k -
        unitCeiling 𝓕 (L k) (ν' k)|} ≤ 1 := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  refine (mul_le_mul_right (measure_le_abs_sourceCeiling_sub_le h𝓕 hL hν' hn hϱ) _).trans ?_
  have hk : ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) ≤ T := by
    refine le_trans ?_ h1
    have := Nat.ceil_lt_add_one (a := 2 / ϱ) (by positivity)
    rcases Nat.eq_zero_or_pos ⌈2 / ϱ⌉₊ with h0 | h0
    · simp only [h0, zero_tsub, Nat.cast_zero]
      positivity
    · rw [Nat.cast_sub h0, Nat.cast_one]
      linarith
  have he : Real.exp (-(2 * (n k : ℝ) * (ϱ / 2) ^ 2)) ≤ 1 / (T : ℝ) ^ 3 := by
    rw [one_div, ← Real.exp_log (pow_pos hT0 3), ← Real.exp_neg, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hT0.le, ENNReal.ofReal_le_one]
  calc (T : ℝ) * (2 * ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) * Real.exp (-(2 * (n k : ℝ) * (ϱ / 2) ^ 2)))
      ≤ T * (2 * T * (1 / (T : ℝ) ^ 3)) := by gcongr
    _ = 2 / T := by field_simp
    _ ≤ 1 := (div_le_one hT0).2 hT2

end Ceiling

section Learner

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {N j : ℕ → ℕ} {π : ℕ → TransferAlgorithm α}
  {f : ℕ → Source α → (n : ℕ) → (Fin n → α × ℝ) → α}

/-- For the ceiling caps of sources of at least `N(T)` values, `N(T) ≥ j(T)⁴ log T / 2`, the
exploration length `⌈(log T)²⌉ + 1` and the bonus `3/j(T) → 0`, the learner of
`exists_cappedExplore` is consistent on `Θ` for all deterministic sizes. -/
lemma isConsistentOnAllSizes_of_index (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : ∀ k, 0 < L k)
    (hj : Tendsto j atTop atTop)
    (hN : ∀ᶠ T : ℕ in atTop, (j T : ℝ) ^ 4 * Real.log T / 2 ≤ N T)
    (hfm : ∀ T s n, Measurable (f T s n))
    (hπ : ∀ T s n h, (π T).policy n (s, h) = Measure.dirac (f T s n h))
    (hf : ∀ (T : ℕ) s n h k, (if onlineCount k h < ⌈Real.log T ^ 2⌉₊ + 1 then
        (if N T ≤ sourceCount k s then sourceCeiling 𝓕 L s k else 2)
      else empMean' n (pairsHist h) k + 3 / j T) ≤
      if onlineCount (f T s n h) h < ⌈Real.log T ^ 2⌉₊ + 1 then
        (if N T ≤ sourceCount (f T s n h) s then sourceCeiling 𝓕 L s (f T s n h) else 2)
      else empMean' n (pairsHist h) (f T s n h) + 3 / j T) :
    IsConsistentOnAllSizes (unitClosedDriftClass 𝓕 L) fun T ↦ (π T).toPriorData := by
  intro n ν ν' hνν' k hk c hc
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  have : Nonempty α := ⟨k⟩
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  set η := (bestMean ν - (ν k)[id]) / 4 with hη_def
  have hη : 0 < η := by linarith
  have hμ1 : bestMean ν ≤ 1 := P008.bestMean_le_one hνν'.1
  -- the ceiling of the optimal arm is at least `μ⋆`
  have hceil : bestMean ν ≤ unitCeiling 𝓕 (L i) (ν' i) := by
    rw [← hi]
    exact le_unitCeiling (P := ⟨ν' i, inferInstance⟩) (Q := ⟨ν i, inferInstance⟩)
      (mem_unitIntervalLaws_iff.2 (hνν'.1.2 i)) (hνν'.2.2 i)
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hjr : Tendsto (fun T ↦ (j T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hTr : Tendsto (fun T : ℕ ↦ (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgame : ∀ T, IsProbabilityMeasure
      (sourceGame ν' (fun T ↦ constSize (n T)) ν (fun T ↦ (π T).toPriorData) T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  refine tendsto_integral_onlineCount_div_rpow
    (Q := fun T ↦ sourceGame ν' (fun T ↦ constSize (n T)) ν (fun T ↦ (π T).toPriorData) T)
    (C := 5) ?_ (by norm_num) hc
  filter_upwards [hN, eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hjr.eventually_ge_atTop 1, hjr.eventually_ge_atTop (12 / η ^ 2),
    hjr.eventually_gt_atTop (3 / (2 * η)), hTr.eventually_ge_atTop (2 / η),
    eventually_mul_ofReal_exp_div_le_one hη] with T hNT hT hl1 hj1 hjη hjτ hT1 hdev
  have hη2 : 0 < η ^ 2 := by positivity
  have hj0 : (0 : ℝ) < j T := by linarith
  have hτ : 3 / (j T : ℝ) < 2 * η := by
    rw [div_lt_iff₀ (by positivity)] at hjτ
    rw [div_lt_iff₀ hj0]
    linarith
  rw [sourceGame, priorGame_toPriorData]
  refine (lintegral_onlineCount_le_of_mean (i := i) (v := bestMean ν - η) hνν'.1 (hfm T) (hπ T)
    (hf T) (N := constSize (n T)) measurable_const T (Nat.le_add_left 1 _) hη
    (by rw [hi]; linarith [div_pos three_pos hj0]) (by linarith)).trans ?_
  -- the cap of the optimal arm
  have hcap : T * sourceMeasure ν' {ω | (if N T ≤ sourceCount i (sourceData (constSize (n T)) ω)
      then sourceCeiling 𝓕 L (sourceData (constSize (n T)) ω) i else 2) < bestMean ν - η} ≤ 1 := by
    by_cases hNi : N T ≤ n T i
    · have hj4 : (j T : ℝ) ≤ (j T : ℝ) ^ 4 := le_self_pow₀ hj1 (by norm_num)
      have h12 : 12 ≤ (j T : ℝ) ^ 4 * η ^ 2 := by
        rw [div_le_iff₀ hη2] at hjη
        nlinarith
      have hni : (j T : ℝ) ^ 4 * Real.log T / 2 ≤ n T i := hNT.trans (by exact_mod_cast hNi)
      refine le_trans ?_ (mul_measure_le_abs_sourceCeiling_sub_le_one h𝓕 (hL i).le hνν'.2.1
        (n := n T) (k := i) ?_ hη hT hT1 ?_)
      · refine mul_le_mul_right (measure_mono fun ω h ↦ ?_) _
        change (if N T ≤ n T i then _ else _) < _ at h
        rw [ite_eq_left hNi] at h
        change η ≤ |_|
        rw [le_abs]
        right
        linarith
      · have : (0 : ℝ) < n T i := lt_of_lt_of_le (by positivity) hni
        exact_mod_cast this
      · calc 6 * Real.log T = 12 * (Real.log T / 2) := by ring
          _ ≤ (j T : ℝ) ^ 4 * η ^ 2 * (Real.log T / 2) := by gcongr
          _ = (j T : ℝ) ^ 4 * Real.log T / 2 * η ^ 2 := by ring
          _ ≤ _ := by gcongr
    · rw [show {ω : SourceSpace α | _} = ∅ from Set.eq_empty_of_forall_notMem fun ω h ↦ by
        change (if N T ≤ n T i then _ else _) < _ at h
        rw [ite_eq_right hNi] at h
        linarith]
      simp
  exact add_mul_add_le_ofReal_log_sq hcap hdev

end Learner

/-- [INC-P016, Corollary `cor:nobest`] At a critical arm, for every learner `π` consistent for all
deterministic sizes there are another one `π'` and deterministic sizes for which `π` pulls the arm
at least `(1/𝒦^∞_a - o(1)) log T` times, with `1/𝒦^∞_a > 0`, and `π'` a bounded number of times. -/
theorem no_best_learner {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν) (hcrit : IsCriticalArm 𝓕 L ν ν' a)
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hπ : IsConsistentOnAllSizes I π) :
    ∃ (π' : ℕ → PriorDataAlgorithm (Source α) α) (n : ℕ → α → ℕ), IsConsistentOnAllSizes I π' ∧
      (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ≤ liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop ∧
      0 < (unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν))⁻¹ ∧
      (⨆ T : ℕ, ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π' T)) < ∞ := by
  classical
  have : Nonempty α := ⟨a⟩
  have hIΘ : I ⊆ unitClosedDriftClass 𝓕 L := by
    rcases hI with rfl | rfl
    exacts [subset_rfl, unitDriftClass_subset_unitClosedDriftClass]
  obtain ⟨hν, hν', -⟩ := hIΘ hνν'
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  obtain ⟨g, -, hg1, hgt, hg⟩ := learner_rate hK h𝓕 hL hI hνν' ha hπ
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- a slower rate `j`, with `j⁴ ≤ g` and `j⁴ ≤ log T`
  obtain ⟨j, -, hj, hjp⟩ := exists_monotone_tendsto_eventually fun i : ℕ ↦
    (hgt.eventually_ge_atTop ((i : ℝ) ^ 4)).and (hlog.eventually_ge_atTop ((i : ℝ) ^ 4))
  have hjr : Tendsto (fun T ↦ (j T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ T, N T = ⌊g T * Real.log T⌋₊ := ⟨_, fun _ ↦ rfl⟩
  have hNle : ∀ᶠ T : ℕ in atTop, (j T : ℝ) ^ 4 * Real.log T / 2 ≤ N T := by
    filter_upwards [hjp, hlog.eventually_ge_atTop 2] with T h1 h2
    have h3 := Nat.lt_floor_add_one (g T * Real.log T)
    rw [← hN] at h3
    nlinarith [hg1 T, h1.1, mul_le_mul_of_nonneg_right h1.1 (by linarith : 0 ≤ Real.log T)]
  -- the learner `π'`
  have hcapm : ∀ T k, Measurable fun s : Source α ↦
      if N T ≤ sourceCount k s then sourceCeiling 𝓕 L s k else 2 := fun T k ↦
    Measurable.ite (measurableSet_le measurable_const
      (show Measurable fun s : Source α ↦ s.1 k by fun_prop)) (measurable_sourceCeiling h𝓕 L k)
      measurable_const
  choose π' f hfm hπ' hf using fun T : ℕ ↦
    exists_cappedExplore (hcapm T) (⌈Real.log T ^ 2⌉₊ + 1) (3 / (j T : ℝ))
  have hcons := isConsistentOnAllSizes_of_index h𝓕 hL hj hNle hfm hπ' hf
  obtain ⟨n, hn⟩ : ∃ n : ℕ → α → ℕ, ∀ T k, n T k = if k = a then N T else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hgame : ∀ T, IsProbabilityMeasure
      (sourceGame ν' (fun T ↦ constSize (n T)) ν (fun T ↦ (π' T).toPriorData) T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  refine ⟨fun T ↦ (π' T).toPriorData, n, fun n ν ν' h ↦ hcons n ν ν' (hIΘ h),
    (hg n fun T _ ↦ ?_).2, ENNReal.inv_pos.2 hcrit.2.2.ne,
    iSup_lintegral_onlineCount_lt_top (C := 2) (by simp) ?_⟩
  · rw [hn, ite_eq_left rfl, hN]
    exact Nat.floor_le (mul_nonneg (by linarith [hg1 T]) (Real.log_natCast_nonneg T))
  -- the arm `a` is pulled a bounded number of times
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  have hia : i ≠ a := fun h ↦ ha.ne (h ▸ hi)
  have hμ1 : bestMean ν ≤ 1 := P008.bestMean_le_one hν
  filter_upwards [hNle, hjp, eventually_ge_atTop 2, hjr.eventually_ge_atTop 4]
    with T hNT hjT hT hj4
  have hj0 : (0 : ℝ) < j T := by linarith
  have hlT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hj2 : 16 ≤ (j T : ℝ) ^ 2 := by nlinarith
  have hj42 : 16 * (j T : ℝ) ^ 2 ≤ (j T : ℝ) ^ 4 := by nlinarith
  have hjj : (j T : ℝ) ≤ (j T : ℝ) ^ 2 := by nlinarith
  have hl := hjT.2
  have hl0 : 0 < Real.log T := by nlinarith
  have hN1 : 1 ≤ N T := by
    have : (0 : ℝ) < N T := lt_of_lt_of_le (by positivity) hNT
    exact_mod_cast this
  have hϱ : (0 : ℝ) < 1 / j T := by positivity
  have hϱ4 : 1 / (j T : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hj4
  have h3 : 3 / (j T : ℝ) = 3 * (1 / j T) := by ring
  rw [sourceGame, priorGame_toPriorData]
  refine (lintegral_onlineCount_le_of_cap (i := i) (v := bestMean ν + 2 * (1 / j T)) hν (hfm T)
    (hπ' T) (hf T) (N := constSize (n T)) measurable_const T (Nat.le_add_left 1 _) hϱ
    (by rw [hi, h3]; linarith)).trans ?_
  have hA : sourceMeasure ν' {ω | (if N T ≤ sourceCount i (sourceData (constSize (n T)) ω)
      then sourceCeiling 𝓕 L (sourceData (constSize (n T)) ω) i else 2) <
        bestMean ν + 2 * (1 / j T)} = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_empty (μ := sourceMeasure ν')]
    refine measure_mono fun ω h ↦ ?_
    change (if N T ≤ n T i then _ else _) < _ at h
    rw [hn, ite_eq_right hia, ite_eq_right (by omega)] at h
    linarith
  have hB : T * sourceMeasure ν' {ω | bestMean ν + 2 * (1 / j T) ≤
      (if N T ≤ sourceCount a (sourceData (constSize (n T)) ω)
      then sourceCeiling 𝓕 L (sourceData (constSize (n T)) ω) a else 2)} ≤ 1 := by
    have hna : n T a = N T := by rw [hn, ite_eq_left rfl]
    refine le_trans ?_ (mul_measure_le_abs_sourceCeiling_sub_le_one h𝓕 (hL a).le hν' (n := n T)
      (k := a) (by rwa [hna]) hϱ hT ?_ ?_)
    · refine mul_le_mul_right (measure_mono fun ω h ↦ ?_) _
      change _ ≤ (if N T ≤ n T a then _ else _) at h
      rw [ite_eq_left hna.ge] at h
      rw [hcrit.1]
      change 1 / (j T : ℝ) ≤ |_|
      rw [le_abs]
      left
      linarith
    · rw [div_div_eq_mul_div, div_one]
      nlinarith
    · rw [hna]
      calc 6 * Real.log T ≤ (j T : ℝ) ^ 2 * Real.log T / 2 := by nlinarith
        _ = (j T : ℝ) ^ 4 * Real.log T / 2 * (1 / j T) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
  have hdev := mul_ofReal_exp_div_le_one hT (η := 1 / j T)
    (m := ((⌈Real.log T ^ 2⌉₊ + 1 : ℕ) : ℝ)) (by
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (by
      have h1 := Nat.le_ceil (Real.log T ^ 2)
      push_cast
      have h2 : 2 * (j T : ℝ) ^ 2 ≤ Real.log T := by nlinarith
      calc 4 * Real.log T = 2 * (1 / (j T : ℝ)) ^ 2 * (2 * (j T : ℝ) ^ 2 * Real.log T) := by
            field_simp
            norm_num
        _ ≤ 2 * (1 / (j T : ℝ)) ^ 2 * (Real.log T * Real.log T) := by gcongr
        _ ≤ _ := by gcongr; nlinarith)
  rw [hA, zero_add, mul_add]
  calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add hB hdev
    _ = 2 := by norm_num

end Incognita.P016
