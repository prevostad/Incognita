/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P016.SourceGameStack
public import Incognita.P008.Alternative
public import Incognita.P016.ExchangeRate
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, prop:exchange: the exchange rate for source samples (draft)

Complete, without `sorry`: it waits here only for the size limit of a pull request, and the next
proof pull request moves it to `Incognita/P016/`.

Proof of `Incognita.Statements.P016.exchange_rate_source` [INC-P016, Proposition `prop:exchange`],
following the paper. All the events live on one probability space, the stack model
`priorStackMeasure (sourceMeasure ν') Λ ν` whose prior data are the whole source space
(`Λ`: a sequence of uniform variables); the source data of any sizes are functions of it.

* `measure_exchange_le_of_isSizeRule` (Step 1): the bound for one size rule and one horizon, from
  `exchange_rate_prior_data` and `priorLogRatio_sourceData_ae_eq`.
* `tendsto_rpow_mul_lintegral_sub_onlineCount` (Step 2): for a consistent learner,
  `T^{-c} Ẽ[T - N_a(T)] → 0` when `a` is the only optimal arm.
* `exchange_rate_source`: case (A), then case (B) by a union bound over the sizes `n` with
  `1 + max_j n_j ≤ T^γ`. Here `γ > 0` is a fixed small number, where the paper takes `γ_T → 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open Incognita.TransferBandits Incognita.P016

open scoped ENNReal Topology

namespace Incognita.Exploration.P016

section OneSizeRule

variable {α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype ι] [MeasurableSpace ι]

/-- **One size rule, one horizon** [INC-P016, proof of Proposition `prop:exchange`, Step 1]: outside
the exceptional events of the source stacks (`G'`) and of the stack of `a` (`G`), the event
`κ N_a(T) + ∑_j κ'_j N'_j(T) ≤ (1 - δ) log T` has probability at most
`2 T^{-δ/4} Ẽ[T - N_a(T)]`. -/
lemma measure_exchange_le_of_isSizeRule (hK : 2 ≤ Fintype.card α) {ν νt : Kernel α ℝ}
    {ν' νt' : Kernel ι ℝ} (hν : ν ∈ unitBandits α) (hνt : νt ∈ unitBandits α)
    [IsMarkovKernel ν'] [IsMarkovKernel νt'] {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞)
    (hκ' : ∀ j, klDiv (ν' j) (νt' j) < ∞) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G' : Set (SourceSpace ι)} {G : Set (α → ℕ → ℝ)} {T : ℕ} (hT : 2 ≤ T)
    (hlog : Real.log T ≤ (klDiv (ν a) (νt a)).toReal * T / 2)
    (hG' : ∀ ω ∈ G', ∀ j, ∀ s : ℕ, (s : ℝ) ≤ ((klDiv (ν' j) (νt' j)).toReal⁻¹ + 1) * Real.log T →
      ∑ i ∈ Finset.range s, llr (ν' j) (νt' j) (ω.2 j i) ≤
        (klDiv (ν' j) (νt' j)).toReal * s + δ / (2 * (Fintype.card ι + 1)) * Real.log T)
    (hG : ∀ X ∈ G, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ Real.log T / (klDiv (ν a) (νt a)).toReal →
      ∑ i ∈ Finset.range s, llr (ν a) (νt a) (X a i) ≤
        (klDiv (ν a) (νt a)).toReal * s + δ / 2 / 2 * Real.log T)
    {N : SourceSpace ι → ι → ℕ} (hN : IsSizeRule N)
    {f : (n : ℕ) → Source ι × (ℕ → unitInterval) × (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) :
    priorStackMeasure (sourceMeasure ν')
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν
        {x | (klDiv (ν a) (νt a)).toReal *
              onlineCount a (priorStackHist f T (sourceData N x.1, x.2)) +
            ∑ j, (klDiv (ν' j) (νt' j)).toReal * N x.1 j ≤ (1 - δ) * Real.log T ∧
          x.1 ∈ G' ∧ x.2.2 ∈ G} ≤
      ENNReal.ofReal (2 * (T : ℝ) ^ (-(δ / 4))) *
        ∫⁻ x, ((T - onlineCount a (priorStackHist f T x) : ℕ) : ℝ≥0∞)
          ∂(priorStackMeasure (sourceLaw νt' N)
            (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) νt) := by
  have := hν.1
  have hδ0 := hδ.1
  have hac : ∀ j, ν' j ≪ νt' j := fun j ↦ (klDiv_ne_top_iff.1 (hκ' j).ne).1
  have hlogT : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hgen := (exchange_rate_prior_data hK (P := sourceLaw ν' N) (P' := sourceLaw νt' N)
    (Q := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) hν hνt hoff hκ0 hκ rfl
    (δ := δ / 2) ⟨by linarith, by linarith [hδ.2]⟩ fun _ ↦ rfl).2 f hf T hT hlog
  rw [show δ / 2 / 2 = δ / 4 by ring] at hgen hG
  refine le_trans ?_ hgen
  rw [priorStackMeasure_sourceLaw ν' hN.measurable]
  refine le_trans ?_ (Measure.le_map_apply
    ((measurable_sourceData hN.measurable).prodMap measurable_id).aemeasurable _)
  -- almost surely, `λ` is the sum of the log-likelihood ratios, which vanish if `κ'_j = 0`
  have hzero : ∀ᵐ ω ∂(sourceMeasure ν'), ∀ j, (klDiv (ν' j) (νt' j)).toReal = 0 →
      ∀ i, llr (ν' j) (νt' j) (ω.2 j i) = 0 := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : (klDiv (ν' j) (νt' j)).toReal = 0
    · have heq : ν' j = νt' j := klDiv_eq_zero_iff.1
        (((ENNReal.toReal_eq_zero_iff _).1 hj).resolve_right (hκ' j).ne)
      have h : ∀ i, ∀ᵐ ω ∂(sourceMeasure ν'), llr (ν' j) (νt' j) (ω.2 j i) = 0 := fun i ↦ by
        rw [← heq]
        exact (MeasurePreserving.mk (f := fun ω : SourceSpace ι ↦ ω.2 j i) (by fun_prop)
          (map_eval_sourceMeasure ν' j i)).quasiMeasurePreserving.ae (llr_self (ν' j))
      filter_upwards [ae_all_iff.2 h] with ω hω _ using hω
    · exact ae_of_all _ fun _ h ↦ absurd h hj
  have hfst : QuasiMeasurePreserving Prod.fst (priorStackMeasure (sourceMeasure ν')
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν) (sourceMeasure ν') :=
    Measure.quasiMeasurePreserving_fst
  refine measure_mono_ae ?_
  filter_upwards [hfst.ae hzero, hfst.ae (priorLogRatio_sourceData_ae_eq hac hN)]
    with x hx0 hxl hx
  obtain ⟨hE, hxG', hxG⟩ := hx
  refine ⟨?_, fun s h1 hs ↦ hG _ hxG s h1 hs⟩
  change max (priorLogRatio (sourceLaw ν' N) (sourceLaw νt' N) (sourceData N x.1)) 0 +
    (((klDiv (ν a) (νt a)).toReal * onlineCount a (priorStackHist f T (sourceData N x.1, x.2)) :
      ℝ) : EReal) ≤ (((1 - δ / 2) * Real.log T : ℝ) : EReal)
  rw [hxl, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hnn : ∀ j, 0 ≤ (klDiv (ν' j) (νt' j)).toReal * N x.1 j := fun j ↦ by positivity
  have hsum0 : 0 ≤ ∑ j, (klDiv (ν' j) (νt' j)).toReal * N x.1 j :=
    Finset.sum_nonneg fun j _ ↦ hnn j
  have hna : 0 ≤ (klDiv (ν a) (νt a)).toReal *
      onlineCount a (priorStackHist f T (sourceData N x.1, x.2)) := by positivity
  have hδl : 0 ≤ δ * Real.log T := by positivity
  have hcard : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hη : 0 ≤ δ / (2 * (Fintype.card ι + 1)) * Real.log T := by positivity
  -- one stack
  have hstack : ∀ j, ∑ i ∈ Finset.range (N x.1 j), llr (ν' j) (νt' j) (x.1.2 j i) ≤
      (klDiv (ν' j) (νt' j)).toReal * N x.1 j +
        δ / (2 * (Fintype.card ι + 1)) * Real.log T := by
    intro j
    rcases eq_or_ne (klDiv (ν' j) (νt' j)).toReal 0 with h0 | h0
    · rw [Finset.sum_eq_zero fun i _ ↦ hx0 j h0 i]
      linarith [hnn j]
    · have hpos : 0 < (klDiv (ν' j) (νt' j)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      refine hG' _ hxG' j _ ?_
      have hj := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j)
      have h1 : (klDiv (ν' j) (νt' j)).toReal * N x.1 j ≤ Real.log T := by linarith
      calc (N x.1 j : ℝ) ≤ (klDiv (ν' j) (νt' j)).toReal⁻¹ * Real.log T := by
            rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
            exact h1
        _ ≤ _ := by rw [add_mul, one_mul]; linarith
  have htot : ∑ j, ∑ i ∈ Finset.range (N x.1 j), llr (ν' j) (νt' j) (x.1.2 j i) ≤
      ∑ j, (klDiv (ν' j) (νt' j)).toReal * N x.1 j + δ / 2 * Real.log T := by
    refine (Finset.sum_le_sum fun j _ ↦ hstack j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card ι : ℝ) * (δ / (2 * (Fintype.card ι + 1)) * Real.log T) ≤
        δ / 2 * Real.log T := by
      calc (Fintype.card ι : ℝ) * (δ / (2 * (Fintype.card ι + 1)) * Real.log T)
          ≤ (Fintype.card ι + 1) * (δ / (2 * (Fintype.card ι + 1)) * Real.log T) := by
            gcongr
            linarith
        _ = δ / 2 * Real.log T := by field_simp
    linarith
  have hmax : max (∑ j, ∑ i ∈ Finset.range (N x.1 j), llr (ν' j) (νt' j) (x.1.2 j i)) 0 ≤
      ∑ j, (klDiv (ν' j) (νt' j)).toReal * N x.1 j + δ / 2 * Real.log T :=
    max_le htot (by linarith)
  linarith

end OneSizeRule

/-- **Consistency under the alternative** [INC-P016, proof of Proposition `prop:exchange`, Step 2]:
if every arm `k ≠ a` is suboptimal for `ν̃` and the learner is consistent, then
`T^{-c} Ẽ[T - N_a(T)] = T^{-c} ∑_{k ≠ a} Ẽ[N_k(T)] → 0` for every `c > 0`. -/
lemma tendsto_rpow_mul_lintegral_sub_onlineCount {α ι : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace ι] {I : Set (Kernel α ℝ × Kernel ι ℝ)}
    {ρ : ℕ → SourceSpace ι → ι → ℕ} {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : IsConsistentUnder I ρ π) {νt : Kernel α ℝ} {νt' : Kernel ι ℝ} [IsMarkovKernel νt]
    [IsMarkovKernel νt'] (hνt : (νt, νt') ∈ I) {a : α}
    (hsub : ∀ k, k ≠ a → (νt k)[id] < bestMean νt) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ ENNReal.ofReal ((T : ℝ) ^ (-c)) *
      ∫⁻ p, ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞) ∂(sourceGame νt' ρ νt π T)) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite α
  have hcm : ∀ (T : ℕ) k, Measurable fun p : Source ι × (Fin T → α × ℝ) ↦ onlineCount k p.2 :=
    fun T k ↦ (measurable_onlineCount k).comp measurable_snd
  have hk : ∀ k ∈ Finset.univ.erase a, Tendsto (fun T : ℕ ↦ ENNReal.ofReal ((T : ℝ) ^ (-c)) *
      ∫⁻ p, (onlineCount k p.2 : ℝ≥0∞) ∂(sourceGame νt' ρ νt π T)) atTop (𝓝 0) := by
    intro k hk
    have h := ENNReal.tendsto_ofReal (hπ νt νt' hνt k (hsub k (Finset.ne_of_mem_erase hk)) c hc)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun T ↦ ?_
    have : IsProbabilityMeasure (sourceGame νt' ρ νt π T) := by
      unfold sourceGame
      infer_instance
    have hint : Integrable (fun p : Source ι × (Fin T → α × ℝ) ↦ (onlineCount k p.2 : ℝ))
        (sourceGame νt' ρ νt π T) :=
      (integrable_const (T : ℝ)).mono' (measurable_from_top.comp (hcm T k)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_natCast]
          exact_mod_cast P002.onlineCount_le k p.2)
    rw [div_eq_inv_mul, ← Real.rpow_neg (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    simp
  have hsum := tendsto_finsetSum _ hk
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun T ↦ ?_
  have hcast : ∀ k ∈ Finset.univ.erase a, Measurable fun p : Source ι × (Fin T → α × ℝ) ↦
      (onlineCount k p.2 : ℝ≥0∞) := fun k _ ↦ measurable_from_top.comp (hcm T k)
  rw [← Finset.mul_sum, ← lintegral_finsetSum _ hcast]
  congr 1
  refine lintegral_congr fun p ↦ ?_
  have h := P002.sum_onlineCount p.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [← Nat.cast_sum]
  congr 1
  omega

/-- The exceptional events of the source stacks have a probability that tends to `0`
[INC-P016, proof of Proposition `prop:exchange`, `ℙ(G'_T) → 1`]. -/
lemma tendsto_measure_exists_lt_sum_llr_source {ι : Type*} [Finite ι] [MeasurableSpace ι]
    {ν' νt' : Kernel ι ℝ} [IsMarkovKernel ν']
    [IsMarkovKernel νt'] (hκ' : ∀ j, klDiv (ν' j) (νt' j) < ∞) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ sourceMeasure ν' {ω | ∃ j, ∃ s : ℕ,
      (s : ℝ) ≤ ((klDiv (ν' j) (νt' j)).toReal⁻¹ + 1) * Real.log T ∧
        (klDiv (ν' j) (νt' j)).toReal * s + η * Real.log T <
          ∑ i ∈ Finset.range s, llr (ν' j) (νt' j) (ω.2 j i)}) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  have h : ∀ j ∈ (Finset.univ : Finset ι), Tendsto (fun T : ℕ ↦ sourceMeasure ν' {ω | ∃ s : ℕ,
      (s : ℝ) ≤ ((klDiv (ν' j) (νt' j)).toReal⁻¹ + 1) * Real.log T ∧
        (klDiv (ν' j) (νt' j)).toReal * s + η * Real.log T <
          ∑ i ∈ Finset.range s, llr (ν' j) (νt' j) (ω.2 j i)}) atTop (𝓝 0) := fun j _ ↦
    tendsto_measure_exists_lt_sum_llr_of_measurePreserving (hκ' j)
      (X := fun ω : SourceSpace ι ↦ ω.2 j)
      ((measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k) j).comp
        measurePreserving_snd) (by positivity) hη
  have hsum := tendsto_finsetSum _ h
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun T ↦ ?_
  rw [Set.ofPred_exists]
  exact measure_iUnion_fintype_le _ _

/-- [INC-P016, Proposition `prop:exchange`] With probability tending to `1`, the pulls of `a` and
the source samples, weighted by their divergences to an alternative of the class where `a` is
optimal, add up to more than `(1 - δ) log T`. -/
theorem exchange_rate_source {α ι : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hK : 2 ≤ Fintype.card α) {I : Set (Kernel α ℝ × Kernel ι ℝ)}
    (hI : I ⊆ unitBandits α ×ˢ unitBandits ι) {ν : Kernel α ℝ} {ν' : Kernel ι ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) {νt : Kernel α ℝ} {νt' : Kernel ι ℝ} (hνt : (νt, νt') ∈ I)
    (hoff : ∀ k, k ≠ a → νt k = ν k) (hat : bestMean ν < (νt a)[id])
    (hκ : klDiv (ν a) (νt a) < ∞) (hκ' : ∀ j, klDiv (ν' j) (νt' j) < ∞) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
            ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T})
      atTop (𝓝 0) := by
  classical
  have hδ0 := hδ.1
  have hν := (hI hνν').1
  have hν1 := hν.1
  have hν'1 : IsMarkovKernel ν' := (hI hνν').2.1
  have hνt0 := (hI hνt).1
  have hνt1 := hνt0.1
  have hνt'1 : IsMarkovKernel νt' := (hI hνt).2.1
  have hne : Nonempty α := ⟨a⟩
  have hκ0 : 0 < klDiv (ν a) (νt a) := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [klDiv_eq_zero_iff.1 h] at ha
    exact lt_asymm ha hat
  have hκpos : 0 < (klDiv (ν a) (νt a)).toReal := ENNReal.toReal_pos hκ0.ne' hκ.ne
  -- under the alternative, `a` is the only optimal arm
  have hsub : ∀ k, k ≠ a → (νt k)[id] < bestMean νt := fun k hk ↦ by
    rw [hoff k hk]
    exact ((P008.integral_id_le_bestMean ν k).trans_lt hat).trans_le
      (P008.integral_id_le_bestMean νt a)
  -- the choice functions of the learners, and the space of all the variables
  choose f hfm hf using fun T ↦ exists_priorGame_eq_map_priorStackHist (π T)
  obtain ⟨M, hM⟩ : ∃ M : Measure (SourceSpace ι × (ℕ → unitInterval) × (α → ℕ → ℝ)),
      M = priorStackMeasure (sourceMeasure ν')
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν := ⟨_, rfl⟩
  have hMP : IsProbabilityMeasure M := hM ▸ inferInstance
  have hfst : M.map Prod.fst = sourceMeasure ν' := by
    rw [hM, priorStackMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  -- the event at the horizon `T` for the sizes `N`
  obtain ⟨E, hE⟩ : ∃ E : ℕ → (SourceSpace ι → ι → ℕ) →
      Set (SourceSpace ι × (ℕ → unitInterval) × (α → ℕ → ℝ)),
      E = fun T N ↦ {x | (klDiv (ν a) (νt a)).toReal *
              onlineCount a (priorStackHist (f T) T (sourceData N x.1, x.2)) +
            ∑ j, (klDiv (ν' j) (νt' j)).toReal * N x.1 j ≤ (1 - δ) * Real.log T} := ⟨_, rfl⟩
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ by
    rcases hρπ with h | h
    exacts [(h.1 T).measurable, h.1 T]
  have hgame : ∀ T, sourceGame ν' ρ ν π T
      {x | (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
        ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T} =
      M (E T (ρ T)) := by
    intro T
    have hφ : Measurable fun x : Source ι × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦
        (x.1, priorStackHist (f T) T x) :=
      measurable_fst.prodMk (measurable_priorStackHist (hfm T) T)
    have hψ : Measurable (Prod.map (sourceData (ρ T)) id :
        SourceSpace ι × (ℕ → unitInterval) × (α → ℕ → ℝ) → _) :=
      (measurable_sourceData (hρm T)).prodMap measurable_id
    have hset : MeasurableSet {x : Source ι × (Fin T → α × ℝ) |
        (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
          ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T} := by
      refine measurableSet_le ((measurable_const.mul (measurable_from_top.comp
        ((measurable_onlineCount a).comp measurable_snd))).add
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
          (measurable_from_top.comp ((measurable_pi_apply j).comp measurable_fst.fst))))
        measurable_const
    rw [sourceGame, hf, Measure.map_apply hφ hset, priorStackMeasure_sourceLaw ν' (hρm T),
      Measure.map_apply hψ (hφ hset), hM, hE]
    rfl
  simp only [hgame]
  -- the exceptional events `B' T` of the source stacks and `B T` of the stack of `a`
  have hη : 0 < δ / (2 * ((Fintype.card ι : ℝ) + 1)) := by positivity
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → Set (SourceSpace ι), B' = fun T : ℕ ↦ {ω | ∃ j, ∃ s : ℕ,
      (s : ℝ) ≤ ((klDiv (ν' j) (νt' j)).toReal⁻¹ + 1) * Real.log T ∧
        (klDiv (ν' j) (νt' j)).toReal * s + δ / (2 * (Fintype.card ι + 1)) * Real.log T <
          ∑ i ∈ Finset.range s, llr (ν' j) (νt' j) (ω.2 j i)} := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set (α → ℕ → ℝ), B = fun T : ℕ ↦ {X | ∃ s : ℕ,
      (s : ℝ) ≤ (klDiv (ν a) (νt a)).toReal⁻¹ * Real.log T ∧
        (klDiv (ν a) (νt a)).toReal * s + δ / 2 / 2 * Real.log T <
          ∑ i ∈ Finset.range s, llr (ν a) (νt a) (X a i)} := ⟨_, rfl⟩
  have hB'lim : Tendsto (fun T ↦ M (Prod.fst ⁻¹' B' T)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_exists_lt_sum_llr_source hκ' hη) (fun _ ↦ zero_le) fun T ↦ ?_
    simp only [hB', ← hfst]
    exact Measure.le_map_apply measurable_fst.aemeasurable _
  have hBlim : Tendsto (fun T ↦ M ((fun x ↦ x.2.2) ⁻¹' B T)) atTop (𝓝 0) := by
    rw [hB, hM]
    exact tendsto_measure_exists_lt_sum_llr_of_measurePreserving hκ
      (measurePreserving_stack_priorStackMeasure (sourceMeasure ν') _ ν a) (by positivity)
      (by positivity)
  -- Step 1, for any size rule
  have hstep : ∀ᶠ T : ℕ in atTop, ∀ N : SourceSpace ι → ι → ℕ, IsSizeRule N →
      M {x | x ∈ E T N ∧ x.1 ∈ (B' T)ᶜ ∧ x.2.2 ∈ (B T)ᶜ} ≤
        ENNReal.ofReal (2 * (T : ℝ) ^ (-(δ / 4))) *
          ∫⁻ p, ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞) ∂(priorGame (sourceLaw νt' N) νt (π T) T) := by
    have hloglin : ∀ᶠ T : ℕ in atTop,
        Real.log T ≤ (klDiv (ν a) (νt a)).toReal * T / 2 := by
      have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
        (half_pos hκpos)
      filter_upwards [h] with T hT
      simp only [Function.comp_apply, id, Real.norm_natCast] at hT
      linarith [le_of_abs_le hT]
    filter_upwards [hloglin, eventually_ge_atTop 2] with T hlog hT N hN
    have h := measure_exchange_le_of_isSizeRule hK hν hνt0 hoff hκ0 hκ hκ' hδ (G' := (B' T)ᶜ)
      (G := (B T)ᶜ) hT hlog
      (fun ω hω j s hs ↦ not_lt.1 fun hlt ↦ hω (by rw [hB']; exact ⟨j, s, hs, hlt⟩))
      (fun X hX s _ hs ↦ not_lt.1 fun hlt ↦ hX (by
        rw [hB]; exact ⟨s, by rwa [inv_mul_eq_div], hlt⟩)) hN (hfm T)
    have hmeas : Measurable fun p : Source ι × (Fin T → α × ℝ) ↦
        ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞) :=
      (measurable_from_top (f := fun n : ℕ ↦ ((T - n : ℕ) : ℝ≥0∞))).comp
        ((measurable_onlineCount a).comp measurable_snd)
    rw [hf T, lintegral_map hmeas
      (measurable_fst.prodMk (measurable_priorStackHist (hfm T) T)), hM, hE]
    exact h
  -- it is enough to bound the probability outside the exceptional events
  suffices hmain : Tendsto (fun T ↦ M {x | x ∈ E T (ρ T) ∧ x.1 ∈ (B' T)ᶜ ∧ x.2.2 ∈ (B T)ᶜ})
      atTop (𝓝 0) by
    have h := (hmain.add hB'lim).add hBlim
    simp only [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun T ↦ ?_
    refine (measure_mono fun x hx ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    by_cases h1 : x.1 ∈ B' T
    · exact Or.inl (Or.inr h1)
    by_cases h2 : x.2.2 ∈ B T
    exacts [Or.inr h2, Or.inl (Or.inl ⟨hx, h1, h2⟩)]
  rcases hρπ with ⟨hρ, hcons⟩ | ⟨-, hcons, hsmall⟩
  · -- case (A)
    have h := ENNReal.Tendsto.const_mul (a := 2)
      (tendsto_rpow_mul_lintegral_sub_onlineCount hcons hνt hsub (c := δ / 4) (by positivity))
      (Or.inr (by simp))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hstep] with T hT
    refine (hT _ (hρ T)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
    rfl
  · -- case (B): the sizes `n` with `n_j < ⌊T^γ⌋`
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = δ / (8 * (Fintype.card ι + 1)) := ⟨_, rfl⟩
    have hγ0 : 0 < γ := hγ ▸ by positivity
    obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (ι → ℕ),
        S = fun T : ℕ ↦ Fintype.piFinset fun _ ↦ Finset.range ⌊(T : ℝ) ^ γ⌋₊ := ⟨_, rfl⟩
    have hmax : ∀ T : ℕ, ∃ n : ι → ℕ, ∀ m ∈ S T,
        ∫⁻ p, ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞)
            ∂(priorGame (sourceLaw νt' (constSize m)) νt (π T) T) ≤
          ∫⁻ p, ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞)
            ∂(priorGame (sourceLaw νt' (constSize n)) νt (π T) T) := fun T ↦ by
      rcases (S T).eq_empty_or_nonempty with h | h
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨n, -, hn⟩ := (S T).exists_max_image (fun m ↦ ∫⁻ p,
          ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞)
            ∂(priorGame (sourceLaw νt' (constSize m)) νt (π T) T)) h
        exact ⟨n, hn⟩
    choose n hn using hmax
    -- the sizes are in `S T` with probability tending to `1`
    have hout : Tendsto (fun T ↦ M (Prod.fst ⁻¹' {ω | ρ T ω ∉ S T})) atTop (𝓝 0) := by
      have h := tendstoInMeasure_iff_norm.1 hsmall γ hγ0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_ge_atTop 2] with T hT
      have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
      rw [← hfst]
      refine (Measure.le_map_apply measurable_fst.aemeasurable _).trans
        (measure_mono fun ω hω ↦ ?_)
      by_contra hlt
      refine hω ?_
      rw [hS]
      refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 ?_
      have hj : ρ T ω j ≤ Finset.univ.sup (ρ T ω) := Finset.le_sup (Finset.mem_univ j)
      have hl : ‖Real.log (1 + (Finset.univ.sup (ρ T ω) : ℕ)) / Real.log T - 0‖ < γ :=
        not_le.1 hlt
      rw [sub_zero, Real.norm_eq_abs] at hl
      have hl' := (div_lt_iff₀ (Real.log_pos hT1)).1 ((le_abs_self _).trans_lt hl)
      have h1 : (0 : ℝ) < 1 + (Finset.univ.sup (ρ T ω) : ℕ) := by positivity
      rw [← Real.log_rpow (by linarith), Real.log_lt_log_iff h1 (by positivity)] at hl'
      refine Nat.lt_of_succ_le (Nat.le_floor ?_)
      have hj' : (ρ T ω j : ℝ) ≤ (Finset.univ.sup (ρ T ω) : ℕ) := by exact_mod_cast hj
      push_cast
      linarith
    -- the union bound
    have hunion : ∀ᶠ T : ℕ in atTop,
        M {x | x ∈ E T (ρ T) ∧ x.1 ∈ (B' T)ᶜ ∧ x.2.2 ∈ (B T)ᶜ} ≤
          2 * (ENNReal.ofReal ((T : ℝ) ^ (-(δ / 8))) *
            ∫⁻ p, ((T - onlineCount a p.2 : ℕ) : ℝ≥0∞)
              ∂(sourceGame νt' (fun T ↦ constSize (n T)) νt π T)) +
          M (Prod.fst ⁻¹' {ω | ρ T ω ∉ S T}) := by
      filter_upwards [hstep, eventually_ge_atTop 2] with T hT hT2
      have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
      have hcover : {x | x ∈ E T (ρ T) ∧ x.1 ∈ (B' T)ᶜ ∧ x.2.2 ∈ (B T)ᶜ} ⊆
          (⋃ m ∈ S T, {x | x ∈ E T (constSize m) ∧ x.1 ∈ (B' T)ᶜ ∧ x.2.2 ∈ (B T)ᶜ}) ∪
            Prod.fst ⁻¹' {ω | ρ T ω ∉ S T} := by
        intro x hx
        by_cases hxS : ρ T x.1 ∈ S T
        · refine Or.inl (Set.mem_biUnion hxS ⟨?_, hx.2⟩)
          have h1 := hx.1
          rw [hE] at h1 ⊢
          exact h1
        · exact Or.inr hxS
      refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun m hm ↦ (hT _ (isSizeRule_constSize m)).trans
        (mul_le_mul_right (hn T m hm) _)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      have hcard : ((S T).card : ℝ) ≤ (T : ℝ) ^ (δ / 8) := by
        have h1 : ((S T).card : ℝ) = (⌊(T : ℝ) ^ γ⌋₊ : ℝ) ^ Fintype.card ι := by
          simp [hS, Fintype.card_piFinset]
        rw [h1]
        calc (⌊(T : ℝ) ^ γ⌋₊ : ℝ) ^ Fintype.card ι ≤ ((T : ℝ) ^ γ) ^ Fintype.card ι := by
              gcongr
              exact Nat.floor_le (by positivity)
          _ = (T : ℝ) ^ (γ * Fintype.card ι) := by rw [Real.rpow_mul_natCast hT0.le]
          _ ≤ (T : ℝ) ^ (δ / 8) := by
              refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
              rw [hγ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ((S T).card : ℝ) * (2 * (T : ℝ) ^ (-(δ / 4)))
          ≤ (T : ℝ) ^ (δ / 8) * (2 * (T : ℝ) ^ (-(δ / 4))) := by gcongr
        _ = 2 * ((T : ℝ) ^ (δ / 8) * (T : ℝ) ^ (-(δ / 4))) := by ring
        _ = 2 * (T : ℝ) ^ (-(δ / 8)) := by
            rw [← Real.rpow_add hT0]
            congr 2
            ring
    have h := (ENNReal.Tendsto.const_mul (a := 2) (tendsto_rpow_mul_lintegral_sub_onlineCount
      (hcons n) hνt hsub (c := δ / 8) (by positivity)) (Or.inr (by simp))).add hout
    rw [mul_zero, add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) hunion

end Incognita.Exploration.P016
