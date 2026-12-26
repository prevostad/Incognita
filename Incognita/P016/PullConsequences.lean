/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.P004.UpperBound
public import Incognita.P008.Alternative
public import Incognita.P013.SuboptimalArmConstant
public import Incognita.P016.CeilingFormula
public import Incognita.P016.SuboptimalCount

/-! # P016: what a pull tells

`pull_consequences` [INC-P016, Lemma `lem:cap-opt`]: on typical samples, some optimal arm is not
dropped; a suboptimal arm pulled while no optimal index is low has a high index and few pulls; and
if a suboptimal arm with a ceiling at most `μ⋆` and a large source is pulled, then every optimal arm
has few pulls.

The proof is that of the paper. The statement at one round, with explicit conditions on the schedule
and on the gaps, is `ae_forall_pull_consequences`: it is also what [INC-P016, Proposition
`prop:price`(ii)] uses. Its ingredients:

* `ae_kept_action`: after the first `K` rounds, the arm pulled is not dropped and has the
  largest index among the arms that are not dropped;
* `lowerConfidence_mem_Ioo` (eq:cap-ci): `μ_k - 2 w_k(t) < μ̂_k(t) - w_k(t) < μ_k`;
* `abs_sourceCeiling_sub_lt`: the estimated ceiling of a large source is precise up to `r_t`;
* `le_mean_add_of_unitProgramme_le`: a high index bounds the number of pulls (Pinsker's inequality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Bandits.ArrayModel
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

section Rule

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [Nonempty α] in
/-- For a fixed seed, the index `U_k(t)` is a measurable function of the data. -/
lemma measurable_cappedIndex [Finite α] (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (S : CappedSchedule)
    (w : RoundingSeed α) (n : ℕ) (k : α) :
    Measurable fun x : Source α × (Fin n → α × ℝ) ↦ cappedIndex 𝓕 L S w n x k := by
  have h : Measurable fun p : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) p.1 n p.2 k :=
    (measurable_of_countable fun z ↦ rateIndex ((fun f (y : unitGrid (S.grid n)) ↦ f y) '' 𝓕)
      (fun k ↦ L k + S.width n) (cappedRate S.bonus S.grid n) z k).comp
        (measurable_gridStat (S.grid n) n)
  have h' := h.comp (measurable_prodMk_left (x := w))
  simpa only [Function.comp_def, cappedIndex] using h'

/-- For a fixed seed, the event that the arm `p.2` is not dropped and has the largest index among
the arms that are not dropped is measurable. -/
lemma measurableSet_kept_argmax {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    (S : CappedSchedule) (w : RoundingSeed α) (n : ℕ) :
    MeasurableSet {p : (Source α × (Fin n → α × ℝ)) × α |
      ¬ IsDropped 𝓕 L S.rate S.margin p.1 p.2 ∧ ∀ j, ¬ IsDropped 𝓕 L S.rate S.margin p.1 j →
        cappedIndex 𝓕 L S w n p.1 j ≤ cappedIndex 𝓕 L S w n p.1 p.2} := by
  have key {X : Type _} [MeasurableSpace X] (D : X → α → Prop) (U : X → α → EReal)
      (hD : ∀ k, MeasurableSet {x | D x k}) (hU : ∀ k, Measurable fun x ↦ U x k) :
      MeasurableSet {p : X × α | ¬ D p.1 p.2 ∧ ∀ j, ¬ D p.1 j → U p.1 j ≤ U p.1 p.2} := by
    refine measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun k ↦ ?_)
    exact (measurableSet_setOfPred.1 (hD k)).not.and (.forall fun j ↦
      (measurableSet_setOfPred.1 (hD j)).not.imp
        (measurableSet_setOfPred.1 (measurableSet_le (hU j) (hU k))))
  exact key _ _ (measurableSet_isDropped h𝓕 L S.rate S.margin n) (measurable_cappedIndex 𝓕 L S w n)

/-- Along a run of a section of Capped-Transfer, almost surely, the arm pulled at a round `n ≥ K` is
not dropped, and its index is the largest among the arms that are not dropped (the case of
`Incognita.P013.gridIndex_le_gridIndex_action` for Capped-Transfer). -/
lemma ae_kept_action {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {L : α → ℝ} {S : CappedSchedule} {w : RoundingSeed α} {s : Source α} {alg : Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (seededCapped h𝓕 L S w).policy n (s, x))
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {n : ℕ} (hn : Fintype.card α ≤ n) :
    ∀ᵐ ω ∂P, ¬ IsDropped 𝓕 L S.rate S.margin (s, histPairs (history O A R n ω)) (A n ω) ∧
      ∀ j, ¬ IsDropped 𝓕 L S.rate S.margin (s, histPairs (history O A R n ω)) j →
        cappedIndex 𝓕 L S w n (s, histPairs (history O A R n ω)) j ≤
          cappedIndex 𝓕 L S w n (s, histPairs (history O A R n ω)) (A n ω) := by
  let f : (Hist Unit α ℝ n × Unit) × α → (Source α × (Fin n → α × ℝ)) × α :=
    fun p ↦ ((s, histPairs p.1.1), p.2)
  have hf : Measurable f := (measurable_const.prodMk
    ((measurable_histPairs n).comp measurable_fst.fst)).prodMk measurable_snd
  have hT := (measurableSet_kept_argmax h𝓕 L S w n).preimage hf
  have hcd := h.hasCondDistrib_action n
  have h_ae : ∀ᵐ p ∂((P.map fun ω ↦ (history O A R n ω, O n ω)) ⊗ₘ alg.policy n),
      p ∈ f ⁻¹' {p | ¬ IsDropped 𝓕 L S.rate S.margin p.1 p.2 ∧
        ∀ j, ¬ IsDropped 𝓕 L S.rate S.margin p.1 j →
          cappedIndex 𝓕 L S w n p.1 j ≤ cappedIndex 𝓕 L S w n p.1 p.2} := by
    refine Measure.ae_compProd_of_ae_ae hT (.of_forall fun x ↦ ?_)
    have hx : alg.policy n x = (seededCapped h𝓕 L S w).policy n (s, histPairs x.1) :=
      halg n (histPairs x.1)
    rw [hx, seededCapped_policy_cappedIndex, keptPolicyMeasure, dite_eq_right hn.not_gt, ae_iff]
    refine (uniformOn_inter_self (Set.toFinite _)).symm.trans ?_
    convert uniformOn_empty (s := {k | k ∉ {k | IsDropped 𝓕 L S.rate S.margin
      (s, histPairs x.1) k} ∧ ∀ j, j ∉ {k | IsDropped 𝓕 L S.rate S.margin (s, histPairs x.1) k} →
        cappedIndex 𝓕 L S w n (s, histPairs x.1) j ≤ cappedIndex 𝓕 L S w n (s, histPairs x.1) k})
    exact Set.eq_empty_of_forall_notMem fun k hk ↦ hk.2 hk.1
  rw [← hcd.map_eq] at h_ae
  filter_upwards [ae_of_ae_map hcd.aemeasurable h_ae] with ω hω
  exact hω

end Rule

section Typical

variable {α : Type*} [MeasurableSpace α]

/-- [INC-P016, proof of Lemma `lem:cap-opt`, eq:cap-ci] On typical target samples, the lower
confidence bound of a pulled arm `k` is in `(μ_k - 2 w_k(t), μ_k)`. -/
lemma lowerConfidence_mem_Ioo [DecidableEq α] {ν : Kernel α ℝ} {t : ℕ} (ht : 3 ≤ t) {X : ℕ → α → ℝ}
    (hX : TypicalTarget ν t X) {h : Fin t → α × ℝ} {k : α} (hk : 1 ≤ onlineCount k h)
    (hmean : empMean' t (pairsHist h) k =
      (∑ j ∈ range (onlineCount k h), X j k) / onlineCount k h) :
    lowerConfidence h k ∈
      Set.Ioo ((ν k)[id] - 2 * √(2 * Real.log t / onlineCount k h)) (ν k)[id] := by
  have h1 := abs_lt.1 (hX k _ hk (P002.onlineCount_le k h))
  have h2 : lowerConfidence h k = empMean' t (pairsHist h) k -
      √(2 * Real.log t / onlineCount k h) := by
    rw [lowerConfidence, max_eq_left (by exact_mod_cast ht)]
    congr
  rw [h2, hmean]
  constructor <;> linarith [h1.1, h1.2]

/-- [INC-P016, proof of Lemma `lem:cap-opt`] On typical samples, the estimated ceiling of an arm
with at least `g(t) log t` source values is within `r_t = √(8 / g(t))` of its ceiling. -/
lemma abs_sourceCeiling_sub_lt {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    {g : ℕ → ℝ} {ν ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) {t : ℕ} {X : ℕ → α → ℝ}
    {ω' : SourceSpace α} (hω' : ω' ∈ unitSourceSpace α) (h : TypicalSamples g ν ν' t X ω'.2)
    {N : SourceSpace α → α → ℕ} {k : α} (hL : 0 ≤ L k) (h0 : 0 < g t * Real.log t)
    (hk : g t * Real.log t ≤ N ω' k) :
    |sourceCeiling 𝓕 L (sourceData N ω') k - unitCeiling 𝓕 (L k) (ν' k)| < √(8 / g t) := by
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hn : 1 ≤ N ω' k := by exact_mod_cast h0.trans_le hk
  have hs (j : ℕ) : (sourceData N ω').2 k j ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [sourceData]
    split_ifs
    exacts [hω' k j, ⟨le_rfl, zero_le_one⟩]
  obtain ⟨hP, hPI⟩ := P000.empirical_mem_unitLaws hn fun j _ ↦ hω' k j
  have hlaw : LMLExplore.empiricalLaw (range (N ω' k)) (fun _ ↦ ()) ((sourceData N ω').2 k) () =
      (N ω' k : ℝ≥0∞)⁻¹ • ∑ j ∈ range (N ω' k), Measure.dirac (ω'.2 k j) := by
    rw [LMLExplore.empiricalLaw_eq_smul_sum (by simpa using (by omega : N ω' k ≠ 0))]
    simp only [filter_true, card_range]
    congr 1
    exact sum_congr rfl fun j hj ↦ by simp [sourceData, mem_range.1 hj]
  rw [sourceCeiling_eq 𝓕 L hs, sourceCount_sourceData, hlaw]
  exact (ceiling_formula.2.2 𝓕 h𝓕 ⟨_, hP⟩ ⟨ν' k, inferInstance⟩ (mem_unitIntervalLaws_iff.2 hPI)
    (mem_unitIntervalLaws_iff.2 (hν'.2 k)) (L k) hL).trans_lt (h.2 k _ hk)

end Typical

/-- [INC-P016, proof of Lemma `lem:cap-opt`(b)] The mean of the rounded sample: if some pair of laws
has a target mean at least `ℓ` and a cost at most `2 Λ`, then `ℓ` is at most the raw mean of the
sample, plus `1/m` for the rounding, plus `√(Λ/n)` (Pinsker's inequality). -/
lemma le_mean_add_of_unitProgramme_le {𝓕 : Set (ℝ → ℝ)} {l ℓ c Λ δ : ℝ} {P' : Measure ℝ}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {X : ℕ → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    (W : ℕ → unitInterval) (hℓ : ℓ ≤ 1) (hΛ : 0 ≤ Λ) (hδ : δ ≤ 2 * Λ)
    (h : unitProgramme 𝓕 l ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint m (X j) (W j)))
      P' ℓ n c ≤ ENNReal.ofReal δ) :
    ℓ ≤ (∑ j ∈ range n, X j) / n + 1 / m + √(Λ / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hP, hPI⟩ := P000.empirical_mem_unitLaws (y := fun j ↦ roundPoint m (X j) (W j)) hn
    fun j _ ↦ mem_Icc_of_mem_unitGrid m (roundPoint_mem_unitGrid m _ _)
  set P : ProbabilityMeasure ℝ := ⟨_, hP⟩
  have hPmem : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 hPI
  set p : ℝ := (P : Measure ℝ)[id] with hp
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := integral_id_mem_Icc_of_ae_mem_Icc hPI
  -- the rounding moves the mean by at most `1/m`
  have hround : p ≤ (∑ j ∈ range n, X j) / n + 1 / m := by
    have h1 : p = (n : ℝ)⁻¹ * ∑ j ∈ range n, roundPoint m (X j) (W j) :=
      P000.integral_empirical n _ id
    have h2 : ∑ j ∈ range n, roundPoint m (X j) (W j) ≤ ∑ j ∈ range n, (X j + 1 / m) :=
      sum_le_sum fun j _ ↦ by
        linarith [(abs_le.1 (P013.abs_roundPoint_sub_le_of_mem_Icc hm (hX j) (W j).property)).2]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
    rw [h1, inv_mul_eq_div, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
    linarith
  rcases le_total ℓ p with hle | hle
  · linarith [Real.sqrt_nonneg (Λ / n)]
  -- drop the source term, then Pinsker's inequality
  have h1 := (le_add_self.trans (P013.unitProgramme_add_le 𝓕 l P P' ℓ c le_rfl hn0.le)).trans h
  rw [sub_zero, ENNReal.ofReal_natCast] at h1
  have h2 := (LMLExplore.ofReal_two_mul_sq_le_klBer hp01 ⟨hp01.1.trans hle, hℓ⟩).trans
    ((klBer_le_kInfUpper_of_subset_unitIntervalLaws subset_rfl hPmem hle).trans
      (P013.le_ofReal_div_of_natCast_mul_le hn h1))
  have h3 : 2 * (p - ℓ) ^ 2 ≤ 2 * (Λ / n) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← mul_div_assoc]
    gcongr
  have h4 : ℓ - p ≤ √(Λ / n) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- [INC-P016, proof of Lemma `lem:cap-opt`(b)] The numerical step: `(7/8) Δ ≤ (√2 + 1) √(Λ/n)`
gives `n ≤ 8 Λ / Δ²`. -/
lemma le_eight_mul_div_sq {Δ Λ n : ℝ} (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hn : 0 < n)
    (h : 7 / 8 * Δ ≤ √(2 * Λ / n) + √(Λ / n)) : n ≤ 8 * Λ / Δ ^ 2 := by
  have hs := Real.sqrt_nonneg (Λ / n)
  have h2 : √(2 * Λ / n) ≤ 1415 / 1000 * √(Λ / n) := by
    rw [mul_div_assoc, Real.sqrt_mul zero_le_two]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : Δ ^ 2 ≤ 8 * (Λ / n) := by
    rw [← Real.sq_sqrt (div_nonneg hΛ hn.le)]
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc n * Δ ^ 2 ≤ n * (8 * (Λ / n)) := by gcongr
    _ = 8 * Λ := by field_simp

section Round

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P016, Lemma `lem:cap-opt`] at one round `t`, under explicit conditions on the schedule and
on the gaps: `r_t ≤ τ_t / 2`, `δ⁺_t ≤ 2 log t`, and `2 τ_t < Δ_k`, `σ_t + 1/M_t ≤ Δ_k / 8` for every
suboptimal arm `k`. -/
lemma ae_forall_pull_consequences {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) (S : CappedSchedule) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) (N : SourceSpace α → α → ℕ) {ω' : SourceSpace α}
    (hω' : ω' ∈ unitSourceSpace α) (w : RoundingSeed α) {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
      (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) :
    ∀ᵐ ω ∂(arrayMeasure ν), ∀ t : ℕ, 3 ≤ t → Fintype.card α ≤ t →
      √(8 / S.rate t) ≤ S.margin t / 2 → cappedRate S.bonus S.grid t ≤ 2 * Real.log t →
      (∀ k, (ν k)[id] < bestMean ν → 2 * S.margin t < bestMean ν - (ν k)[id] ∧
        S.width t + 1 / S.grid t ≤ (bestMean ν - (ν k)[id]) / 8) →
      TypicalSamples S.rate ν ν' t ω.2 ω'.2 →
        let x : Source α × (Fin t → α × ℝ) := (sourceData N ω', histPairs (hist alg ω t))
        (∃ i, (ν i)[id] = bestMean ν ∧ ¬ IsDropped 𝓕 L S.rate S.margin x i) ∧
        (¬ HasLowOptimalIndex 𝓕 L S ν w t x →
          ∀ k, action alg t ω = k → (ν k)[id] < bestMean ν →
            ((bestMean ν - S.width t : ℝ) : EReal) ≤ cappedIndex 𝓕 L S w t x k ∧
            (onlineCount k x.2 : ℝ) ≤ 8 * Real.log t / (bestMean ν - (ν k)[id]) ^ 2) ∧
        ∀ a, (ν a)[id] < bestMean ν → action alg t ω = a →
          unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν → S.rate t * Real.log t ≤ N ω' a →
          ∀ i, (ν i)[id] = bestMean ν →
            (onlineCount i x.2 : ℝ) ≤ 32 * Real.log t / S.margin t ^ 2 := by
  obtain ⟨hν, hν', hd⟩ := hνν'
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hIcc : ∀ᵐ ω ∂(arrayMeasure ν), ∀ k j, ω.2 j k ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ae_of_ae_map
      (by fun_prop : Measurable fun ω : ProbSpace α ℝ ↦ ω.2 j k).aemeasurable (by
        rw [map_snd_apply_arrayMeasure j k]; exact hν.2 k)
  have hkept : ∀ᵐ ω ∂(arrayMeasure ν), ∀ t, Fintype.card α ≤ t →
      ¬ IsDropped 𝓕 L S.rate S.margin (sourceData N ω', histPairs (hist alg ω t))
          (action alg t ω) ∧
        ∀ j, ¬ IsDropped 𝓕 L S.rate S.margin (sourceData N ω', histPairs (hist alg ω t)) j →
          cappedIndex 𝓕 L S w t (sourceData N ω', histPairs (hist alg ω t)) j ≤
            cappedIndex 𝓕 L S w t (sourceData N ω', histPairs (hist alg ω t)) (action alg t ω) := by
    refine ae_all_iff.2 fun t ↦ ?_
    by_cases ht : Fintype.card α ≤ t
    · filter_upwards [ae_kept_action h𝓕 halg (isAlgEnvSeq_arrayMeasure alg ν) ht] with ω hω _
      rw [hist_eq_history]
      exact hω
    · exact .of_forall fun _ h ↦ absurd h ht
  filter_upwards [hIcc, hkept, ae_forall_one_le_pullCount (ν := ν) h𝓕 halg]
    with ω hX hkept hpull t ht3 htK hr hδ hgap htyp x
  have hcount (k : α) : onlineCount k x.2 = pullCount (action alg) k t ω := by
    simp only [x, hist_eq_history]
    exact onlineCount_histPairs_history k t ω
  have h1 (k : α) : 1 ≤ onlineCount k x.2 := (hpull k t htK).trans_eq (hcount k).symm
  have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hglog : 0 < S.rate t * Real.log t := mul_pos (by linarith [S.one_le_rate t]) hlog
  have hτ : 0 < S.margin t := S.margin_pos t (by omega)
  have hci (k : α) := lowerConfidence_mem_Ioo ht3 htyp.1 (h := x.2) (h1 k) (by
    rw [hcount]; exact P004.empMean'_hist_eq alg ω k t)
  have hceil (k : α) (hk : S.rate t * Real.log t ≤ N ω' k) := abs_lt.1
    ((abs_sourceCeiling_sub_lt h𝓕 hν' hω' htyp (hL k).le hglog hk).trans_le hr)
  have hlead (k : α) : lowerConfidence x.2 k ≤ lowerConfidence x.2 (leader x.2) :=
    BatchedBandits.firstArgmax_spec _ _ k
  have hdrop (k : α) : IsDropped 𝓕 L S.rate S.margin x k ↔ k ≠ leader x.2 ∧
      S.rate t * Real.log t ≤ N ω' k ∧
        sourceCeiling 𝓕 L (sourceData N ω') k - S.margin t ≤ lowerConfidence x.2 (leader x.2) := by
    rw [IsDropped, max_eq_left h3]
    rfl
  -- Part (a)
  have ha : ∃ i, (ν i)[id] = bestMean ν ∧ ¬ IsDropped 𝓕 L S.rate S.margin x i := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    by_cases hdi : IsDropped 𝓕 L S.rate S.margin x i
    swap
    · exact ⟨i, hi, hdi⟩
    refine ⟨leader x.2, ?_, not_isDropped_leader 𝓕 L S.rate S.margin x⟩
    by_contra hne
    have hlt : (ν (leader x.2))[id] < bestMean ν :=
      lt_of_le_of_ne (P008.integral_id_le_bestMean ν _) hne
    obtain ⟨-, hNi, hle⟩ := (hdrop i).1 hdi
    have hb : bestMean ν ≤ unitCeiling 𝓕 (L i) (ν' i) := by
      rw [bestMean, ← hi]
      exact le_unitCeiling (P := ⟨ν' i, inferInstance⟩) (Q := ⟨ν i, inferInstance⟩)
        (mem_unitIntervalLaws_iff.2 (hν.2 i)) (hd i)
    linarith [(hceil i hNi).1, (hci (leader x.2)).2, (hgap _ hlt).1]
  refine ⟨ha, ?_, ?_⟩
  · -- Part (b)
    rintro hlow k rfl hk
    obtain ⟨i, hi, hdi⟩ := ha
    have hU : ((bestMean ν - S.width t : ℝ) : EReal) ≤ cappedIndex 𝓕 L S w t x (action alg t ω) :=
      (not_lt.1 fun h ↦ hlow ⟨i, hi, h⟩).trans ((hkept t htK).2 i hdi)
    refine ⟨hU, ?_⟩
    set k := action alg t ω
    have hn := hpull k t htK
    have hprog := P013.unitProgramme_le_of_le_gridIndex h𝓕 (fun k ↦ L k + S.width t) S.grid
      (cappedRate S.bonus S.grid) w (sourceData N ω') alg ω k hn hU
    have hσ := S.width_pos t (by omega)
    have h2 := le_mean_add_of_unitProgramme_le (S.isFastGridSchedule.one_le t (by omega)) hn
      (hX k) (w.2 k) (by linarith [P008.bestMean_le_one hν]) hlog.le hδ hprog
    have h4 := (abs_lt.1 (htyp.1 k _ hn (pullCount_le _ _ _))).2
    rw [hcount]
    exact le_eight_mul_div_sq (sub_pos.2 hk) hlog.le (Nat.cast_pos.2 hn)
      (by linarith [(hgap k hk).2])
  · -- Part (c)
    rintro a haμ rfl hb hNa i hi
    set a := action alg t ω
    have h2 : bestMean ν - 2 * √(2 * Real.log t / onlineCount i x.2) <
        bestMean ν - S.margin t / 2 := by
      have h4 := (hci i).1.trans_le (hlead i)
      rw [hi] at h4
      by_cases hal : a = leader x.2
      · rw [← hal] at h4
        linarith [(hci a).2, (hgap a haμ).1]
      · have h5 := (hkept t htK).1
        rw [hdrop] at h5
        push Not at h5
        linarith [h5 hal hNa, (hceil a hNa).2]
    have hn0 : (0 : ℝ) < onlineCount i x.2 := Nat.cast_pos.2 (h1 i)
    have h4 : (S.margin t / 4) ^ 2 ≤ 2 * Real.log t / onlineCount i x.2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log t / onlineCount i x.2)]
      gcongr
      linarith
    rw [le_div_iff₀ hn0] at h4
    rw [le_div_iff₀ (by positivity)]
    linarith

end Round

/-- The rate `δ⁺_t` of a schedule is `(1 + o(1)) log t`. -/
lemma tendsto_cappedRate_div_log (S : CappedSchedule) :
    Filter.Tendsto (fun t : ℕ ↦ cappedRate S.bonus S.grid t / Real.log t) Filter.atTop
      (nhds 1) := by
  have h := (P013.tendsto_rate_div_log
    (.inr ⟨S.bonus, S.isBonus, S.isFastGridSchedule, rfl⟩)).add P002.tendsto_log_log_div_log
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with t ht
  rw [cappedRate_eq_bonusRate_add, max_eq_left (by exact_mod_cast ht), add_div]

/-- [INC-P016, proof of Lemma `lem:cap-opt`] The conditions of `ae_forall_pull_consequences` that
depend on the schedule only hold from some round on: `r_t ≤ τ_t / 2` and `δ⁺_t ≤ 2 log t`. -/
lemma eventually_schedule_conditions (S : CappedSchedule) :
    ∀ᶠ t : ℕ in Filter.atTop, √(8 / S.rate t) ≤ S.margin t / 2 ∧
      cappedRate S.bonus S.grid t ≤ 2 * Real.log t := by
  filter_upwards [S.tendsto_sqrt_rate_mul_margin.eventually_ge_atTop (2 * √8),
    (tendsto_cappedRate_div_log S).eventually_lt_const one_lt_two,
    Filter.eventually_ge_atTop 2] with t h1 h2 ht
  have hg : 0 < √(S.rate t) := Real.sqrt_pos.2 (by linarith [S.one_le_rate t])
  refine ⟨?_, ((div_lt_iff₀ (Real.log_pos (by exact_mod_cast ht))).1 h2).le⟩
  rw [Real.sqrt_div (by norm_num), div_le_iff₀ hg]
  linarith

/-- [INC-P016, Lemma `lem:cap-opt`] From some round on, uniformly in the horizon and in the source
sizes, when the samples are typical: (a) some optimal arm is not dropped; (b) a suboptimal arm
pulled while no optimal index is low has a high index and few pulls; (c) if the suboptimal arm `a`
has a ceiling at most `μ⋆` and a large source and is pulled, then every optimal arm has few pulls.
`K ≥ 2` and the measurability of the sizes are not used (`nolint unusedArguments`: the signature is
fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem pull_consequences {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    ∃ t₀ : ℕ, max (Fintype.card α) 3 ≤ t₀ ∧
      ∀ N : SourceSpace α → α → ℕ, Measurable N → ∀ ω' ∈ unitSourceSpace α,
      ∀ (w : RoundingSeed α) (alg : Algorithm Unit α ℝ),
      (∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
        (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) →
      ∀ᵐ ω ∂(arrayMeasure ν), ∀ t : ℕ, t₀ ≤ t → TypicalSamples S.rate ν ν' t ω.2 ω'.2 →
        let x : Source α × (Fin t → α × ℝ) := (sourceData N ω', histPairs (hist alg ω t))
        (∃ i, (ν i)[id] = bestMean ν ∧ ¬ IsDropped 𝓕 L S.rate S.margin x i) ∧
        (¬ HasLowOptimalIndex 𝓕 L S ν w t x →
          ∀ k, action alg t ω = k → (ν k)[id] < bestMean ν →
            ((bestMean ν - S.width t : ℝ) : EReal) ≤ cappedIndex 𝓕 L S w t x k ∧
            (onlineCount k x.2 : ℝ) ≤ 8 * Real.log t / (bestMean ν - (ν k)[id]) ^ 2) ∧
        (action alg t ω = a → unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν →
          S.rate t * Real.log t ≤ N ω' a →
          ∀ i, (ν i)[id] = bestMean ν →
            (onlineCount i x.2 : ℝ) ≤ 32 * Real.log t / S.margin t ^ 2) := by
  -- the conditions on the gaps, for the finitely many suboptimal arms
  have hgap : ∀ᶠ t : ℕ in Filter.atTop, ∀ k, (ν k)[id] < bestMean ν →
      2 * S.margin t < bestMean ν - (ν k)[id] ∧
        S.width t + 1 / S.grid t ≤ (bestMean ν - (ν k)[id]) / 8 := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    by_cases hk : (ν k)[id] < bestMean ν
    swap
    · exact .of_forall fun _ h ↦ absurd h hk
    have h1 := S.tendsto_margin.const_mul 2
    have h2 := S.tendsto_width.add (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp S.isFastGridSchedule.tendsto_atTop))
    rw [mul_zero] at h1
    rw [add_zero] at h2
    filter_upwards [h1.eventually_lt_const (sub_pos.2 hk),
      h2.eventually_lt_const (div_pos (sub_pos.2 hk) (by norm_num : (0 : ℝ) < 8))] with t h3 h4 _
    exact ⟨h3, h4.le⟩
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.1 (hgap.and (eventually_schedule_conditions S))
  refine ⟨max (max (Fintype.card α) 3) t₁, le_max_left _ _, fun N _ ω' hω' w alg halg ↦ ?_⟩
  filter_upwards [ae_forall_pull_consequences h𝓕 hL S hνν' N hω' w halg] with ω hω t ht htyp
  obtain ⟨hg, hr, hδ⟩ := ht₁ t ((le_max_right _ _).trans ht)
  have htm := (le_max_left _ _).trans ht
  obtain ⟨h1, h2, h3⟩ := hω t ((le_max_right _ _).trans htm) ((le_max_left _ _).trans htm) hr hδ hg
    htyp
  exact ⟨h1, h2, h3 a ha⟩

end Incognita.P016
