/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper
public import Incognita.P018.MeanRegret
public import Incognita.P018.ValuesAgree
public import Incognita.TransferBandits.OnlineKL
public import Incognita.TransferBandits.SourceKL

/-! # P018, `thm:generic`: what one learner must pay

For deterministic sizes the mean regret at a fixed horizon is continuous in the parameter, and its
lower limit is at least the value at each parameter. A category argument gives the theorem. The
continuity comes from a bound of the divergence between the laws of two games, and from Pinsker's
inequality.

## Main statements

* `klDiv_priorGame_le`: the divergence between the laws of two games with prior data.
* `continuous_meanRegret`: Step 1 of the proof.
* `value_le_liminf_meanRegret`: Step 2 of the proof.
* `generic_lower` [INC-P018, thm:generic]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Divergence

variable {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α] [Fintype α]
  [MeasurableSingletonClass α]

/-- For fixed prior data, the divergence between the online laws of a learner against two bandits
is at most `T ∑_k KL(ν_k, ν₂_k)`. -/
lemma klDiv_onlineKernel_le (π : PriorDataAlgorithm 𝒵 α) (ν ν₂ : Kernel α ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel ν₂] (z : 𝒵) (T : ℕ) :
    klDiv (π.onlineKernel ν T z) (π.onlineKernel ν₂ T z) ≤ T * ∑ a, klDiv (ν a) (ν₂ a) := by
  classical
  let τ : TransferAlgorithm α :=
    { policy := fun n ↦ (π.policy n).comap
        (fun p : Source α × (Fin n → α × ℝ) ↦ (z, p.2)) (by fun_prop)
      isMarkovKernel_policy := fun n ↦ Kernel.IsMarkovKernel.comap _ (by fun_prop) }
  have hτ : ∀ n (x : Fin n → α × ℝ), π.policy n (z, x) = τ.policy n (((0, 0) : Source α), x) :=
    fun _ _ ↦ rfl
  rw [P016.onlineKernel_apply_eq_of_policy_eq ν hτ T,
    P016.onlineKernel_apply_eq_of_policy_eq ν₂ hτ T, klDiv_onlineKernel_apply, Finset.mul_sum]
  gcongr with a
  refine (lintegral_mono fun h ↦ (Nat.cast_le (α := ℝ≥0∞)).2
    ((Finset.card_filter_le _ _).trans (by simp) : onlineCount a h ≤ T)).trans ?_
  simp

/-- The divergence between the laws of the games of one learner against two bandits, for two laws
of the prior data. -/
lemma klDiv_priorGame_le (P P₂ : Measure 𝒵) [IsProbabilityMeasure P] [IsProbabilityMeasure P₂]
    (ν ν₂ : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν₂] (π : PriorDataAlgorithm 𝒵 α)
    (T : ℕ) : klDiv (priorGame P ν π T) (priorGame P₂ ν₂ π T) ≤
      klDiv P P₂ + T * ∑ a, klDiv (ν a) (ν₂ a) := by
  rw [priorGame, priorGame, TauCeti.klDiv_compProd_eq_add_lintegral]
  gcongr
  refine (lintegral_mono fun z ↦ klDiv_onlineKernel_le π ν ν₂ z T).trans ?_
  simp

end Divergence

section Structured

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι}

omit [CompactSpace Θ] [Fintype ι] [MeasurableSingletonClass ι] in
/-- [INC-P018, proof of Theorem `thm:generic`, Step 1] For deterministic sizes, the mean regret at a
fixed horizon is continuous in the parameter. -/
lemma continuous_meanRegret [Finite ι] (hM : M.HasContinuousDivergences) (n : ℕ → ι → ℕ)
    (π : PriorDataAlgorithm (Source ι) α) (T : ℕ) :
    Continuous fun θ ↦ ∫ x, onlineRegret (M.target θ) x.2
      ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) π T) := by
  cases nonempty_fintype ι
  simp only [integral_onlineRegret]
  refine continuous_finsetSum _ fun k _ ↦ (continuous_gap hM k).mul ?_
  refine continuous_iff_continuousAt.2 fun θ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  set Q : Θ → Measure (Source ι × (Fin T → α × ℝ)) := fun θ ↦
    priorGame (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) π T with hQ
  -- the bound of the divergence, continuous in `ϑ` and null at `θ`
  set b : Θ → ℝ≥0∞ := fun ϑ ↦ ∑ j, n T j * M.sourceKL j ϑ θ + T * ∑ a, M.targetKL a ϑ θ with hb
  have hbfin (ϑ : Θ) : b ϑ ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun j _ ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hM.sourceKL_ne_top j ϑ θ),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.sum_ne_top.2 fun a _ ↦ hM.targetKL_ne_top a ϑ θ)⟩
  have hbcont : Continuous b := by
    refine (continuous_finsetSum _ fun j _ ↦ ?_).add ?_
    · exact (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _)).comp
        ((hM.continuous_sourceKL j).comp (Continuous.prodMk_left θ))
    · exact (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _)).comp
        (continuous_finsetSum _ fun a _ ↦
          (hM.continuous_targetKL a).comp (Continuous.prodMk_left θ))
  have hbθ : b θ = 0 := by
    simp [hb, StructuredModel.sourceKL, StructuredModel.targetKL]
  have hkl (ϑ : Θ) : klDiv (Q ϑ) (Q θ) ≤ b ϑ := by
    refine (klDiv_priorGame_le _ _ _ _ π T).trans (le_of_eq ?_)
    rw [hb, StructuredModel.sourcePrior, StructuredModel.sourcePrior,
      klDiv_sourceLaw (isSizeRule_constSize (n T)) (M.source ϑ) (M.source θ)
        (by simp [constSize])]
    simp [constSize, StructuredModel.sourceKL, StructuredModel.targetKL]
  have h0 : Tendsto (fun ϑ ↦ T * √((b ϑ).toReal / 2)) (𝓝 θ) (𝓝 0) := by
    have h := (((ENNReal.continuousOn_toReal.comp_continuous hbcont hbfin).div_const
      2).sqrt.const_mul (T : ℝ)).tendsto θ
    simpa [hbθ] using h
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun ϑ ↦ ?_) h0
  have hm : Measurable fun x : Source ι × (Fin T → α × ℝ) ↦ (onlineCount k x.2 : ℝ) :=
    measurable_from_nat.comp ((measurable_onlineCount k).comp measurable_snd)
  have hI (x : Source ι × (Fin T → α × ℝ)) : (onlineCount k x.2 : ℝ) ∈ Set.Icc (0 : ℝ) T := by
    classical
    exact ⟨Nat.cast_nonneg _, by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩
  have h1 := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc (μ := Q ϑ) (ν := Q θ) (by simp [hQ])
    hm.aestronglyMeasurable hm.aestronglyMeasurable (ae_of_all _ hI) (ae_of_all _ hI)
  have h2 := LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two
    (ne_top_of_le_ne_top (hbfin ϑ) (hkl ϑ))
  have h3 : √((klDiv (Q ϑ) (Q θ)).toReal / 2) ≤ √((b ϑ).toReal / 2) := by
    gcongr
    exacts [hbfin ϑ, hkl ϑ]
  rw [Real.dist_eq]
  calc _ ≤ ((T : ℝ) - 0) / 2 * tvDist (Q ϑ) (Q θ) := h1
    _ = T * (tvDist (Q ϑ) (Q θ) / 2) := by ring
    _ ≤ _ := by gcongr; exact h2.trans h3

/-- [INC-P018, proof of Theorem `thm:generic`, Step 2] For deterministic sizes with `c_T → c`, the
lower limit of `E_θ[R_T] / log T` for a consistent learner is at least `V_θ(c)`. -/
lemma value_le_liminf_meanRegret (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {n : ℕ → ι → ℕ} {c : ι → ℝ≥0}
    (hn : ∀ j, Tendsto (fun T : ℕ ↦ (n T j : ℝ) / Real.log T) atTop (𝓝 (c j)))
    {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) :
    (M.value θ fun j ↦ (c j : ℝ≥0∞)) ≤ liminf (fun T : ℕ ↦ ENNReal.ofReal
      ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
        (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) (π T) T)) / Real.log T))
          atTop := by
  set cT : ℕ → ι → ℝ≥0∞ := fun T j ↦ ENNReal.ofReal (n T j / Real.log T) with hcT
  have hlim : Tendsto cT atTop (𝓝 fun j ↦ (c j : ℝ≥0∞)) := tendsto_pi_nhds.2 fun j ↦ by
    simpa using ENNReal.tendsto_ofReal (hn j)
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ᶠ T in atTop, ∀ j, cT T j ≤ ENNReal.ofReal B := by
    refine ⟨∑ j, (c j : ℝ) + 1, by positivity, eventually_all.2 fun j ↦ ?_⟩
    have h1 : (c j : ℝ) < ∑ j, (c j : ℝ) + 1 := lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)) (lt_add_one _)
    filter_upwards [(hn j).eventually_le_const h1] with T hT using ENNReal.ofReal_le_ofReal hT
  have hlsc : LowerSemicontinuous (M.value θ) :=
    (value_convex hK hM hθ (D := M.alternatives θ) fun _ h ↦ ⟨subset_closure h.1, h.2⟩).2
  have hρ : IsSourceStrategy fun T ↦ constSize (n T) := fun T ↦ isSizeRule_constSize (n T)
  simp_rw [fun T : ℕ ↦ ofReal_integral_onlineRegret_div (M := M) θ (priorGame
      (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) (π T) T)
        (Real.log_natCast_nonneg T)]
  refine le_of_forall_lt fun v hv ↦ ?_
  obtain ⟨v', hvv', hv'⟩ := exists_between hv
  refine lt_of_lt_of_le hvv' (le_liminf_lintegral (V := fun T _ ↦ M.value θ (cT T))
    ENNReal.ofReal_ne_top (fun _ _ ↦ value_le_valueBound hK hM hθ _) (fun ε hε ↦ ?_) ?_)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((lower_source hK hM hθ hρ hπ hε).1 B hB0) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 2, hB] with T hT hBT
    have hsize : ∀ᵐ x ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ)
        (π T) T), sizeRatio T x.1 = cT T := by
      have hA : MeasurableSet {s : Source ι | s.1 = n T}ᶜ :=
        (measurable_fst (measurableSet_singleton (n T))).compl
      have h0 : M.sourcePrior (fun T ↦ constSize (n T)) T θ {s : Source ι | s.1 = n T}ᶜ = 0 := by
        rw [StructuredModel.sourcePrior, sourceLaw,
          Measure.map_apply (measurable_sourceData (hρ T).measurable) hA]
        exact measure_mono_null (fun ω hω ↦ hω rfl) measure_empty
      rw [← priorGame_preimage_fst _ (M.target θ) (π T) T hA] at h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      have hx' : x.1.1 = n T := Set.notMem_compl_iff.1 hx
      exact funext fun j ↦ by simp only [sizeRatio, sourceCount, hx', hcT]
    refine measure_mono_ae ?_
    filter_upwards [hsize] with x hx hx'
    have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    refine ⟨?_, fun j ↦ hx ▸ hBT j⟩
    rw [hx]
    exact (div_lt_iff₀ hL).1 (by linarith [Set.mem_ofPred.1 hx'])
  · filter_upwards [hlim.eventually (hlsc _ v' hv')] with T hT
    simpa using hT.le

end Structured

/-- [INC-P018, Theorem `thm:generic`] Let the sizes `N'(T)` be deterministic with
`c_T → c ∈ [0, ∞)^𝒥`. For every consistent learner, the set of the `θ ∈ Θ_1` with
`limsup_T E_θ[R_T] / log T < V^♯_θ(c)` is meagre in `Θ_1`. -/
theorem generic_lower {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {n : ℕ → ι → ℕ} {c : ι → ℝ≥0}
    (hn : ∀ j, Tendsto (fun T : ℕ ↦ (n T j : ℝ) / Real.log T) atTop (𝓝 (c j)))
    {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π) :
    IsMeagre {θ : M.uniqueOptimal | limsup (fun T : ℕ ↦ ENNReal.ofReal
        ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
          (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) (π T) T)) /
            Real.log T)) atTop <
      M.valueEnvelope θ fun j ↦ (c j : ℝ≥0∞)} := by
  -- the ratio `f T`, continuous in the parameter, and the value `v`
  set f : ℕ → M.uniqueOptimal → ℝ≥0∞ := fun T θ ↦ ENNReal.ofReal
    ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
      (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) (π T) T)) / Real.log T) with hf
  have hfc (T : ℕ) : Continuous (f T) := ENNReal.continuous_ofReal.comp
    (((continuous_meanRegret hM n (π T) T).comp continuous_subtypeVal).div_const _)
  set v : M.uniqueOptimal → ℝ≥0∞ := fun θ ↦ M.value θ fun j ↦ (c j : ℝ≥0∞) with hv
  have hfv (θ : M.uniqueOptimal) : v θ ≤ liminf (fun T ↦ f T θ) atTop :=
    value_le_liminf_meanRegret hK hM hn hπ θ.property
  -- Step 3: the meagre set
  set D : ℚ → Set M.uniqueOptimal := fun a ↦ {θ | (Real.toNNReal a : ℝ≥0∞) < v θ} with hD
  set O : ℚ → ℕ → Set M.uniqueOptimal := fun a i ↦
    ⋃ T ≥ i, {θ | (Real.toNNReal a : ℝ≥0∞) < f T θ} with hO
  have hOo (a : ℚ) (i : ℕ) : IsOpen (O a i) :=
    isOpen_iUnion fun T ↦ isOpen_iUnion fun _ ↦ isOpen_lt continuous_const (hfc T)
  have hDO (a : ℚ) (i : ℕ) : D a ⊆ O a i := fun θ hθ ↦ by
    obtain ⟨T, hT, hiT⟩ := ((eventually_lt_of_lt_liminf (lt_of_lt_of_le hθ (hfv θ))).and
      (eventually_ge_atTop i)).exists
    exact Set.mem_iUnion₂.2 ⟨T, hiT, hT⟩
  have hmeagre : IsMeagre (⋃ a : ℚ, ⋃ i : ℕ, closure (D a) \ O a i) := by
    refine isMeagre_iUnion fun a ↦ isMeagre_iUnion fun i ↦ IsNowhereDense.isMeagre ?_
    rw [(isClosed_closure.sdiff (hOo a i)).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro θ hθ
    obtain ⟨θ', hθ', hD'⟩ := mem_closure_iff.1 (interior_subset hθ).1 _ isOpen_interior hθ
    exact (interior_subset hθ').2 (hDO a i hD')
  -- Step 4: the conclusion
  refine hmeagre.mono fun θ hθ ↦ ?_
  obtain ⟨a, -, ha1, ha2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (Set.mem_ofPred.1 hθ)
  have hcl : θ ∈ closure (D a) := by
    refine mem_closure_iff.2 fun U hU hθU ↦ ?_
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    have h : (Real.toNNReal a : ℝ≥0∞) <
        ⨆ θ' ∈ U' ∩ M.uniqueOptimal, M.value θ' fun j ↦ (c j : ℝ≥0∞) :=
      ha2.trans_le (iInf₂_le U' ⟨hU', hθU⟩)
    simp only [lt_iSup_iff] at h
    obtain ⟨θ', hθ', h'⟩ := h
    exact ⟨⟨θ', hθ'.2⟩, hθ'.1, h'⟩
  obtain ⟨i, hi⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt ha1)
  refine Set.mem_iUnion₂.2 ⟨a, i, hcl, fun hθO ↦ ?_⟩
  obtain ⟨T, hT, h⟩ := Set.mem_iUnion₂.1 hθO
  exact (hi T hT).not_gt h

end Incognita.P018
