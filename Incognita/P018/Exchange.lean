/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.ExchangeRateSource
public import Incognita.P018.ChangeOfMeasure

/-! # P018, `lem:exchange`: exchange between prior and online information

The proofs follow the paper. `measure_exchange_le` is Step 1 at one horizon: outside the exceptional
events of the law of large numbers, the likelihood ratio is at most `T^{1 - δ/2}` on the event, and
the best arm `k⋆` of `θ` is pulled at least `T/2` times, which is unlikely under the alternative.

## Main statements

* `exchange_prior` [INC-P018, lem:exchange(a)], `exchange_source` [INC-P018, lem:exchange(b)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

section OneHorizon

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι}

/-- Markov's inequality for the pulls of an arm `s` that is suboptimal under `ϑ`: if `s` is pulled
at least `T/2` times on `A`, then `ℙ_ϑ(A) ≤ 2 E_ϑ[R_T] / (T Δ_s(ϑ))`. -/
lemma measure_le_integral_onlineRegret {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Kernel α ℝ} {s : α}
    (hs : 0 < gap ν s) {T : ℕ} (hT : 1 ≤ T) (Q : Measure (𝒵 × (Fin T → α × ℝ)))
    [IsProbabilityMeasure Q] {A : Set (𝒵 × (Fin T → α × ℝ))} (hA : MeasurableSet A)
    (hN : ∀ x ∈ A, (T : ℝ) / 2 ≤ onlineCount s x.2) :
    Q A ≤ ENNReal.ofReal (2 / (T * gap ν s) * ∫ x, onlineRegret ν x.2 ∂Q) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hint : Integrable (fun x : 𝒵 × (Fin T → α × ℝ) ↦ onlineRegret ν x.2) Q :=
    integrable_finsetSum _ fun k _ ↦ (integrable_onlineCount_snd k Q).const_mul _
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ onlineRegret_nonneg ν x.2),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one hA]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ A
  swap
  · rw [Set.indicator_of_notMem hx]
    exact zero_le
  rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.one_le_ofReal, div_mul_eq_mul_div, one_le_div (by positivity)]
  have h : gap ν s * onlineCount s x.2 ≤ onlineRegret ν x.2 :=
    Finset.single_le_sum (f := fun k ↦ gap ν k * (onlineCount k x.2 : ℝ))
      (fun _ _ ↦ mul_nonneg gap_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ s)
  nlinarith [mul_le_mul_of_nonneg_left (hN x hx) hs.le]

variable [Nonempty α]

open Classical in
/-- **One horizon** [INC-P018, proof of Lemma `lem:exchange`, Step 1]: the probability of the event
of `lem:exchange`(a) is at most that of the exceptional events of the stacks of the arms `k ≠ k⋆`,
plus `(2 / Δ_{k⋆}(ϑ)) E_ϑ[R_T] / T^{δ/2}`. -/
lemma measure_exchange_le [MetricSpace Θ] [CompactSpace Θ] [Finite ι] [MeasurableSingletonClass ι]
    (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal)
    {𝒵 : Type*} [MeasurableSpace 𝒵] {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (π : PriorDataAlgorithm 𝒵 α) {ϑ : Θ} (hϑ : ϑ ∈ M.alternatives θ) {δ B : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hB : 0 < B)
    (hT : 1 ≤ T) (hlog : Fintype.card α * (B * Real.log T) ≤ T / 2) :
    priorGame (P θ) (M.target θ) π T
      {x | priorLogRatio (P θ) (P ϑ) x.1 +
          ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (M.targetKL k θ ϑ).toReal * onlineCount k x.2 : ℝ) : EReal) ≤
          (((1 - δ) * Real.log T : ℝ) : EReal) ∧
        ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T} ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
        {y | ∃ n : ℕ, (n : ℝ) ≤ B * Real.log T ∧ (klDiv (M.target θ k) (M.target ϑ k)).toReal * n +
          δ / (2 * Fintype.card α) * Real.log T <
            ∑ i ∈ Finset.range n, llr (M.target θ k) (M.target ϑ k) (y i)} +
      ENNReal.ofReal (2 / gap (M.target ϑ) (bestArm (M.target θ)) *
        ((∫ x, onlineRegret (M.target ϑ) x.2 ∂(priorGame (P ϑ) (M.target ϑ) π T)) /
          (T : ℝ) ^ (δ / 2))) := by
  set s := bestArm (M.target θ) with hs
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hKpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hgap : 0 < gap (M.target ϑ) s := hϑ.1
  obtain ⟨A, hA⟩ : ∃ A : Set (𝒵 × (Fin T → α × ℝ)), A = {x | priorLogRatio (P θ) (P ϑ) x.1 +
      ((∑ k ∈ Finset.univ.erase s, (M.targetKL k θ ϑ).toReal * onlineCount k x.2 : ℝ) : EReal) ≤
        (((1 - δ) * Real.log T : ℝ) : EReal) ∧
      ∀ k ≠ s, (onlineCount k x.2 : ℝ) ≤ B * Real.log T} := ⟨_, rfl⟩
  have hcm : ∀ k, Measurable fun x : 𝒵 × (Fin T → α × ℝ) ↦ (onlineCount k x.2 : ℝ) := fun k ↦
    measurable_from_top.comp ((measurable_onlineCount k).comp measurable_snd)
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_and]
    refine (measurableSet_le (((P016.measurable_priorLogRatio _ _).comp measurable_fst).add
      (measurable_coe_real_ereal.comp (Finset.measurable_sum _ fun k _ ↦ (hcm k).const_mul _)))
      measurable_const).inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hcm k) measurable_const
  -- the stack model
  obtain ⟨f, hfm, hf⟩ := P016.exists_priorGame_eq_map_priorStackHist π
  have hφ : Measurable fun x : 𝒵 × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦
      (x.1, priorStackHist f T x) :=
    measurable_fst.prodMk (P016.measurable_priorStackHist hfm T)
  have hgame : ∀ ϑ', priorGame (P ϑ') (M.target ϑ') π T A = priorStackMeasure (P ϑ')
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) (M.target ϑ')
        {x | (x.1, priorStackHist f T x) ∈ A} := fun ϑ' ↦ by
    rw [hf (P ϑ') (M.target ϑ') T, Measure.map_apply hφ hAm]
    rfl
  rw [← hA, hgame θ]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = priorStackMeasure (P θ)
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) (M.target θ) := ⟨_, rfl⟩
  have hstack : ∀ k, MeasurePreserving (fun x : 𝒵 × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦ x.2.2 k) μ
      (Measure.infinitePi fun _ : ℕ ↦ M.target θ k) := fun k ↦
    hμ ▸ P016.measurePreserving_stack_priorStackMeasure (P θ) _ (M.target θ) k
  -- the stack of `k⋆` has log-likelihood ratios `0`, almost surely
  have hzero : ∀ᵐ x ∂μ, ∀ i, llr (M.target θ s) (M.target ϑ s) (x.2.2 s i) = 0 := by
    refine ae_all_iff.2 fun i ↦ ?_
    rw [← klDiv_eq_zero_iff.1 hϑ.2]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.target θ s) i).comp
      (hstack s)).quasiMeasurePreserving.ae (llr_self (M.target θ s))
  obtain ⟨Bad, hBad⟩ : ∃ Bad : α → Set (ℕ → ℝ), Bad = fun k ↦ {y | ∃ n : ℕ,
      (n : ℝ) ≤ B * Real.log T ∧ (klDiv (M.target θ k) (M.target ϑ k)).toReal * n +
        δ / (2 * Fintype.card α) * Real.log T <
          ∑ i ∈ Finset.range n, llr (M.target θ k) (M.target ϑ k) (y i)} := ⟨_, rfl⟩
  have hcover : {x : 𝒵 × (ℕ → unitInterval) × (α → ℕ → ℝ) | (x.1, priorStackHist f T x) ∈ A} ≤ᵐ[μ]
      ((⋃ k ∈ Finset.univ.erase s, (fun x ↦ x.2.2 k) ⁻¹' Bad k) ∪
        {x | (x.1, x.2.1, priorStackHist f T x) ∈ {p | (p.1, p.2.2) ∈ A} ∧
          priorLogRatio (P θ) (P ϑ) x.1 +
            ((∑ k, ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
              llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) : ℝ) : EReal) ≤
                (((1 - δ / 2) * Real.log T : ℝ) : EReal)} : Set _) := by
    filter_upwards [hzero] with x hx0 hxA
    by_cases hbad : ∃ k ∈ Finset.univ.erase s, x.2.2 k ∈ Bad k
    · obtain ⟨k, hk, hkb⟩ := hbad
      exact .inl (Set.mem_biUnion (Finset.mem_coe.2 hk) hkb)
    refine .inr ⟨hxA, ?_⟩
    have hxA' : (x.1, priorStackHist f T x) ∈ A := hxA
    rw [hA] at hxA'
    obtain ⟨h1, h2⟩ := hxA'
    have hle : ∑ k, ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
        llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) ≤
        ∑ k ∈ Finset.univ.erase s,
          (M.targetKL k θ ϑ).toReal * onlineCount k (priorStackHist f T x) +
            δ / 2 * Real.log T := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), Finset.sum_eq_zero fun i _ ↦ hx0 i,
        zero_add]
      have hk : ∀ k ∈ Finset.univ.erase s,
          ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
          llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) ≤
          (M.targetKL k θ ϑ).toReal * onlineCount k (priorStackHist f T x) +
            δ / (2 * Fintype.card α) * Real.log T := fun k hk ↦
        not_lt.1 fun hlt ↦ hbad ⟨k, hk, by
          rw [hBad]; exact ⟨_, h2 k (Finset.ne_of_mem_erase hk), hlt⟩⟩
      refine (Finset.sum_le_sum hk).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      calc ((Finset.univ.erase s).card : ℝ) * (δ / (2 * Fintype.card α) * Real.log T)
          ≤ Fintype.card α * (δ / (2 * Fintype.card α) * Real.log T) := by
            gcongr
            exact Finset.card_le_univ _
        _ = δ / 2 * Real.log T := by field_simp
    calc _ ≤ priorLogRatio (P θ) (P ϑ) x.1 + ((∑ k ∈ Finset.univ.erase s,
          (M.targetKL k θ ϑ).toReal * onlineCount k (priorStackHist f T x) +
            δ / 2 * Real.log T : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.2 hle)
      _ ≤ (((1 - δ) * Real.log T : ℝ) : EReal) + ((δ / 2 * Real.log T : ℝ) : EReal) := by
          rw [EReal.coe_add, ← add_assoc]
          exact add_le_add_left h1 _
      _ = _ := by
          rw [← EReal.coe_add]
          congr 1
          ring
  rw [← hμ]
  refine (measure_mono_ae hcover).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← (hstack k).map_eq, ← congrFun hBad k]
    exact Measure.le_map_apply (hstack k).measurable.aemeasurable _
  · have hE : MeasurableSet {p : 𝒵 × (ℕ → unitInterval) × (Fin T → α × ℝ) | (p.1, p.2.2) ∈ A} :=
      (measurable_fst.prodMk measurable_snd.snd) hAm
    rw [hμ]
    refine (change_of_measure hK hM hθ ϑ hfm hT hE _).trans ?_
    have h := measure_le_integral_onlineRegret hgap hT (priorGame (P ϑ) (M.target ϑ) π T) hAm
      fun x hx ↦ ?_
    · rw [hgame ϑ] at h
      refine (mul_le_mul_right h _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [show (1 - δ / 2) * Real.log T = Real.log T - Real.log T * (δ / 2) by ring, Real.exp_sub,
        Real.exp_log hT0, ← Real.rpow_def_of_pos hT0]
      have := Real.rpow_pos_of_pos hT0 (δ / 2)
      field_simp
    · rw [hA] at hx
      have h1 : (∑ k, (onlineCount k x.2 : ℝ)) = T := by exact_mod_cast P002.sum_onlineCount x.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h1
      have h2 : ∑ k ∈ Finset.univ.erase s, (onlineCount k x.2 : ℝ) ≤
          Fintype.card α * (B * Real.log T) := by
        refine (Finset.sum_le_sum fun k hk ↦ hx.2 k (Finset.ne_of_mem_erase hk)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _
      linarith

end OneHorizon

open Classical in
/-- [INC-P018, Lemma `lem:exchange`(a)] Let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)` and `B > 0`. For
arbitrary prior data and every consistent learner, the probability under `ℙ_θ` that
`λ_T(ϑ) + ∑_{k ≠ k⋆} κ_k(θ, ϑ) N_k(T) ≤ (1 - δ) log T` and `max_{k ≠ k⋆} N_k(T) ≤ B log T` tends to
`0` as `T → ∞`. -/
theorem exchange_prior {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {π : (T : ℕ) → PriorDataAlgorithm (𝒵 T) α}
    (hπ : M.IsConsistentLearner P π) {ϑ : Θ} (hϑ : ϑ ∈ M.alternatives θ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℕ ↦ priorGame (P T θ) (M.target θ) (π T) T
      {x | priorLogRatio (P T θ) (P T ϑ) x.1 +
          ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (M.targetKL k θ ϑ).toReal * onlineCount k x.2 : ℝ) : EReal) ≤
          (((1 - δ) * Real.log T : ℝ) : EReal) ∧
        ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0) := by
  have hδ0 := hδ.1
  have hKpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hlln := tendsto_finsetSum (Finset.univ.erase (bestArm (M.target θ))) fun k _ ↦
    P016.tendsto_measure_exists_lt_sum_llr_of_measurePreserving
      (P := M.target θ k) (Q := M.target ϑ k) (hM.targetKL_ne_top k θ ϑ).lt_top
      (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) hB
      (η := δ / (2 * Fintype.card α)) (by positivity)
  have hreg := ENNReal.tendsto_ofReal ((hπ ϑ (δ / 2) (by positivity)).const_mul
    (2 / gap (M.target ϑ) (bestArm (M.target θ))))
  have h := hlln.add hreg
  rw [Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at h
  have hlog : ∀ᶠ T : ℕ in atTop, Fintype.card α * (B * Real.log T) ≤ T / 2 := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (c := (2 * (Fintype.card α * B))⁻¹) (by positivity)
    filter_upwards [h] with T hT
    simp only [Function.comp_apply, id, Real.norm_natCast] at hT
    have h1 := (le_abs_self _).trans hT
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hlog, eventually_ge_atTop 1] with T hT hT1
  exact measure_exchange_le hK hM hθ (π T) hϑ hδ0 hB hT1 hT

open Classical in
/-- [INC-P018, proof of Lemma `lem:exchange`, Step 2] For source data, the log-likelihood ratio
`λ_T(ϑ)` exceeds the information `∑_{j ∉ S} κ'_j N'_j(T)` by `η log T`, with `N'_j(T) ≤ B log T` for
every `j ∉ S`, with a probability that tends to `0`. -/
lemma tendsto_sourcePrior_lt_priorLogRatio {Θ α ι : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace ι] {M : StructuredModel Θ α ι} {θ ϑ : Θ}
    (hfin : ∀ j, M.sourceKL j θ ϑ ≠ ∞) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {B η : ℝ} (hB : 0 < B) (hη : 0 < η) {S : Finset ι} (hS : ∀ j ∈ S, M.sourceKL j θ ϑ = 0)
    {C : ℕ → Set (Source ι)} (hC : ∀ T, C T = {s | (∀ j ∉ S, (sourceCount j s : ℝ) ≤
      B * Real.log T) ∧ ((∑ j ∈ {j | j ∉ S}, (M.sourceKL j θ ϑ).toReal * sourceCount j s +
        η * Real.log T : ℝ) : EReal) <
          priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) s}) :
    Tendsto (fun T ↦ M.sourcePrior ρ T θ (C T)) atTop (𝓝 0) := by
  have hac : ∀ j, M.source θ j ≪ M.source ϑ j := fun j ↦ (klDiv_ne_top_iff.1 (hfin j)).1
  have hstack : ∀ j, MeasurePreserving (fun ω : SourceSpace ι ↦ ω.2 j) (sourceMeasure (M.source θ))
      (Measure.infinitePi fun _ : ℕ ↦ M.source θ j) := fun j ↦
    (measurePreserving_eval_infinitePi
      (fun j ↦ Measure.infinitePi fun _ : ℕ ↦ M.source θ j) j).comp measurePreserving_snd
  have hcard : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ ↦
    P016.tendsto_measure_exists_lt_sum_llr_of_measurePreserving (hfin j).lt_top (hstack j) hB
      (η := η / (Fintype.card ι + 1)) (by positivity)
  rw [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun T ↦ ?_
  have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hcm : ∀ j, Measurable fun s : Source ι ↦ (sourceCount j s : ℝ) := fun j ↦
    measurable_from_top.comp ((measurable_pi_apply j).comp measurable_fst)
  have hCm : MeasurableSet (C T) := by
    rw [hC, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (measurableSet_lt (measurable_coe_real_ereal.comp
      ((Finset.measurable_sum _ fun j _ ↦ (hcm j).const_mul _).add_const _))
      (P016.measurable_priorLogRatio _ _))
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hcm j) measurable_const
  have hzero : ∀ᵐ ω ∂(sourceMeasure (M.source θ)), ∀ j ∈ S, ∀ i,
      llr (M.source θ j) (M.source ϑ j) (ω.2 j i) = 0 := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ∈ S
    swap
    · exact ae_of_all _ fun _ h ↦ absurd h hj
    refine (ae_all_iff.2 fun i ↦ ?_).mono fun ω h _ ↦ h
    rw [← klDiv_eq_zero_iff.1 (hS j hj)]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.source θ j) i).comp
      (hstack j)).quasiMeasurePreserving.ae (llr_self (M.source θ j))
  rw [StructuredModel.sourcePrior, sourceLaw,
    Measure.map_apply (measurable_sourceData (hρ T).measurable) hCm]
  refine (measure_mono_ae ?_).trans (measure_iUnion_fintype_le _ _)
  filter_upwards [hzero, P016.priorLogRatio_sourceData_ae_eq hac (hρ T)] with ω h0 hlam hω
  have hω' : sourceData (ρ T) ω ∈ C T := hω
  rw [hC] at hω'
  obtain ⟨h1, h2⟩ := hω'
  simp only [StructuredModel.sourcePrior, hlam, EReal.coe_lt_coe_iff, sourceCount_sourceData]
    at h1 h2
  by_contra hbad
  have hbad' : ∀ j, ∀ n : ℕ, (n : ℝ) ≤ B * Real.log T →
      ∑ i ∈ Finset.range n, llr (M.source θ j) (M.source ϑ j) (ω.2 j i) ≤
        (M.sourceKL j θ ϑ).toReal * n + η / (Fintype.card ι + 1) * Real.log T := fun j n hn ↦
    not_lt.1 fun hlt ↦ hbad (Set.mem_iUnion.2 ⟨j, n, hn, hlt⟩)
  refine h2.not_ge ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ S),
    Finset.sum_eq_zero (s := Finset.univ.filter fun j ↦ ¬ j ∉ S) fun j hj ↦
      Finset.sum_eq_zero fun i _ ↦ h0 j (not_not.1 (Finset.mem_filter.1 hj).2) i, add_zero]
  refine (Finset.sum_le_sum fun j hj ↦ hbad' j _ (h1 j (Finset.mem_filter.1 hj).2)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  calc _ ≤ ((Fintype.card ι : ℝ) + 1) * (η / (Fintype.card ι + 1) * Real.log T) := by
        gcongr
        have : ((Finset.univ.filter fun j ↦ j ∉ S).card : ℝ) ≤ Fintype.card ι := by
          exact_mod_cast Finset.card_le_univ _
        linarith
    _ = η * Real.log T := by field_simp

open Classical in
/-- [INC-P018, Lemma `lem:exchange`(b)] Let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)` and `B > 0`. For
source data whose sizes are size rules, every consistent learner, and `S ⊂ 𝒥` with `κ'_j(θ, ϑ) = 0`
for every `j ∈ S`, the probability under `ℙ_θ` that `∑_{k ≠ k⋆} κ_k(θ, ϑ) N_k(T) + ∑_{j ∉ S} κ'_j(θ,
ϑ) N'_j(T) ≤ (1 - δ) log T`, `N_k(T) ≤ B log T` for every `k ≠ k⋆` and `N'_j(T) ≤ B log T` for every
`j ∉ S` tends to `0` as `T → ∞`. -/
theorem exchange_source {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {ϑ : Θ} (hϑ : ϑ ∈ M.alternatives θ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ} (hB : 0 < B)
    {S : Finset ι} (hS : ∀ j ∈ S, M.sourceKL j θ ϑ = 0) :
    Tendsto (fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
      {x | ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (M.targetKL k θ ϑ).toReal * onlineCount k x.2 +
          ∑ j ∈ Sᶜ, (M.sourceKL j θ ϑ).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T ∧
        (∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T) ∧
        ∀ j ∉ S, (sourceCount j x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0) := by
  have hδ0 := hδ.1
  have h := (exchange_prior hK hM hθ hπ hϑ (δ := δ / 2) ⟨by linarith, by linarith [hδ.2]⟩ hB).add
    (tendsto_sourcePrior_lt_priorLogRatio (fun j ↦ hM.sourceKL_ne_top j θ ϑ) hρ hB (half_pos hδ0)
      hS fun _ ↦ rfl)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun T ↦ ?_
  have hfst : (priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T).map Prod.fst =
      M.sourcePrior ρ T θ := Measure.fst_compProd _ _
  refine (measure_mono fun x hx ↦ ?_).trans ((measure_union_le _ (Prod.fst ⁻¹' _)).trans
    (add_le_add le_rfl ((Measure.le_map_apply measurable_fst.aemeasurable _).trans_eq
      (congrFun (congrArg _ hfst) _))))
  obtain ⟨h1, h2, h3⟩ := hx
  by_cases hlam : priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) x.1 ≤
      ((∑ j ∈ {j | j ∉ S}, (M.sourceKL j θ ϑ).toReal * sourceCount j x.1 +
        δ / 2 * Real.log T : ℝ) : EReal)
  · refine .inl ⟨(add_le_add_left hlam _).trans ?_, h2⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hSc : (Finset.univ.filter fun j ↦ j ∉ S) = Sᶜ := by ext; simp
    rw [hSc]
    linarith
  · exact .inr ⟨h3, not_le.1 hlam⟩

end Incognita.P018
