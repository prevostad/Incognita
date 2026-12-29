/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.ExchangeRate
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:change`: change of measure that keeps the prior data

[INC-P016, Lemma `lem:change`] (`Incognita.P016.change_of_measure`) is the case of two bandits that
differ at one arm. Here all the arms may change their laws. As there, the learner is a strategy of
a prior game at fixed prior data and randomisation, so that its numbers of pulls form a size rule;
this replaces the induction on the rounds of the paper.

## Main statements

* `infinitePi_stackHist_change_all`: the change of measure on the target stacks.
* `change_of_measure` [INC-P018, lem:change]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P018

/-- The change of measure on the target stacks for a deterministic learner with choice functions
`f`, when every arm may change its law: `Incognita.P016.infinitePi_stackHist_change` is the case of
one arm. -/
lemma infinitePi_stackHist_change_all {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {ν νt : Kernel α ℝ} [IsMarkovKernel ν]
    [IsMarkovKernel νt] (hac : ∀ k, ν k ≪ νt k) {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) (T : ℕ) {F : Set (Fin T → α × ℝ)} (hF : MeasurableSet F)
    (w : ℝ≥0∞) :
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        {X | stackHist f X T ∈ F ∧ ENNReal.ofReal (Real.exp (∑ k,
          ∑ i ∈ Finset.range (onlineCount k (stackHist f X T)), llr (ν k) (νt k) (X k i))) ≤ w} ≤
      w * (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ νt k)
        {X | stackHist f X T ∈ F} := by
  classical
  -- the learner as a strategy `g` of a prior game, whose counts form a size rule
  let g : PriorStrategy α := ⟨fun r p ↦ f r p.2, fun r ↦ (hf r).comp measurable_snd⟩
  have hsize : IsSizeRule (g.counts T) := (P003.priorCounts_isSizeRule hK g T).1
  have hhist : ∀ ω : SourceSpace α, (g.state ω T).2 = stackHist f ω.2 T := fun ω ↦
    P010.state_snd_eq_stackHist g f (fun _ _ ↦ rfl) ω T
  have hcount : ∀ (ω : SourceSpace α) k, g.counts T ω k = onlineCount k (stackHist f ω.2 T) :=
    fun ω k ↦ by rw [PriorStrategy.counts, PriorStrategy.state_fst_eq_card, hhist, onlineCount]
  -- the history is a function of the source data of this size rule
  have hdata : ∀ ω : SourceSpace α,
      stackHist f (sourceData (g.counts T) ω).2 T = stackHist f ω.2 T := fun ω ↦ by
    have h := PriorStrategy.state_eq_of_eqOn_box g (n := g.counts T ω) (ω := ω)
      (ω' := (ω.1, (sourceData (g.counts T) ω).2)) rfl
      (fun k j hj ↦ by simp [sourceData, hj]) T fun _ ↦ le_rfl
    rw [← hhist ω, h, hhist]
  have hin : ∀ (ω : SourceSpace α) k, ∀ j ∈ Finset.range ((sourceData (g.counts T) ω).1 k),
      (sourceData (g.counts T) ω).2 k j = ω.2 k j := fun ω k j hj ↦ by
    simp only [sourceData] at hj ⊢
    rw [ite_eq_left (Finset.mem_range.1 hj)]
  have hD := measurable_sourceData hsize.measurable
  -- the density of the source data, and the events on the source data
  obtain ⟨hDm, hlaw⟩ := P016.sourceLaw_eq_withDensity_prod hsize hac
  obtain ⟨S, hSdef⟩ : ∃ S : Source α → ℝ, S = fun s ↦ ∑ k, ∑ i ∈ Finset.range (s.1 k),
      llr (ν k) (νt k) (s.2 k i) := ⟨_, rfl⟩
  have hS : Measurable S := by
    rw [hSdef]
    refine measurable_from_prod_countable_right fun m ↦ ?_
    dsimp only
    exact Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun i _ ↦
      (measurable_llr (ν k) (νt k)).comp (by fun_prop : Measurable fun x : α → ℕ → ℝ ↦ x k i)
  have hSdata : ∀ ω : SourceSpace α, S (sourceData (g.counts T) ω) = ∑ k,
      ∑ i ∈ Finset.range (onlineCount k (stackHist f ω.2 T)), llr (ν k) (νt k) (ω.2 k i) :=
    fun ω ↦ by
      rw [hSdef]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcount]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hin ω k i hi]
  have hB : MeasurableSet {s : Source α | stackHist f s.2 T ∈ F} :=
    ((P010.measurable_stackHist hf T).comp measurable_snd) hF
  have hA : MeasurableSet {s : Source α | stackHist f s.2 T ∈ F ∧
      ENNReal.ofReal (Real.exp (S s)) ≤ w} :=
    hB.inter (measurableSet_le (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hS))
      measurable_const)
  have hstack : ∀ (η : Kernel α ℝ) [IsMarkovKernel η] {C : Set (α → ℕ → ℝ)}
      {C' : Set (Source α)}, MeasurableSet C' →
      (∀ ω : SourceSpace α, sourceData (g.counts T) ω ∈ C' ↔ ω.2 ∈ C) →
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ η k) C =
        sourceLaw η (g.counts T) C' := by
    intro η _ C C' hC' h
    have hpre : sourceData (g.counts T) ⁻¹' C' = Set.univ ×ˢ C := by
      ext ω
      simp [h]
    rw [sourceLaw, Measure.map_apply hD hC', hpre, sourceMeasure, Measure.prod_prod, measure_univ,
      one_mul]
  rw [hstack ν hA fun ω ↦ by simp only [Set.mem_ofPred_eq, hdata, hSdata],
    hstack νt hB fun ω ↦ by simp only [Set.mem_ofPred_eq, hdata], hlaw, withDensity_apply _ hA]
  -- the density is at most `e^S`, hence at most `w` on the event
  have hval : ∀ᵐ ω ∂(sourceMeasure νt), ∀ k j, (ν k).rnDeriv (νt k) (ω.2 k j) < ∞ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦
      (MeasurePreserving.mk (f := fun ω : SourceSpace α ↦ ω.2 k j) (by fun_prop)
        (map_eval_sourceMeasure νt k j)).quasiMeasurePreserving.ae
          (Measure.rnDeriv_lt_top (ν k) (νt k))
  have hae : ∀ᵐ s ∂(sourceLaw νt (g.counts T)), s ∈ {s : Source α | stackHist f s.2 T ∈ F ∧
      ENNReal.ofReal (Real.exp (S s)) ≤ w} →
      ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν k).rnDeriv (νt k) (s.2 k j) ≤ w := by
    have hgoal : MeasurableSet {s : Source α | s ∈ {s : Source α | stackHist f s.2 T ∈ F ∧
        ENNReal.ofReal (Real.exp (S s)) ≤ w} →
        ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν k).rnDeriv (νt k) (s.2 k j) ≤ w} :=
      MeasurableSet.imp hA (measurableSet_le hDm measurable_const)
    rw [sourceLaw, ae_map_iff hD.aemeasurable hgoal]
    filter_upwards [hval] with ω hω hωA
    refine le_trans ?_ hωA.2
    rw [hSdef, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le]
    exact Finset.prod_le_prod fun k _ ↦ P016.prod_le_ofReal_exp_sum_log _ fun j hj ↦ by
      rw [hin ω k j hj]; exact hω k j
  refine (lintegral_mono_ae ((ae_restrict_iff' hA).2 hae)).trans ?_
  rw [setLIntegral_const]
  gcongr
  exact And.left

/-- [INC-P018, Lemma `lem:change`] Let `θ ∈ Θ_1`, `ϑ ∈ Θ`, `T ≥ 1` and
`S_{k,s} = ∑_{i ≤ s} log (dν_{θ,k}/dν_{ϑ,k})(X_{k,i})`. For every event `E` determined by
`(Z_T, V_0, A_1, Y_1, …, A_T, Y_T)` and every real `z`,
`ℙ_θ(E ∩ {λ_T(ϑ) + ∑_k S_{k,N_k(T)} ≤ z}) ≤ e^z ℙ_ϑ(E)`. Only the finiteness of the divergences of
the arms is used. The prior data are treated as in `Incognita.P016.change_of_measure`. -/
@[nolint unusedArguments]
theorem change_of_measure {𝒵 𝒱 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (_hθ : θ ∈ M.uniqueOptimal) (ϑ : Θ) {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    {Q : Measure 𝒱} [IsProbabilityMeasure Q] {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) {T : ℕ} (_hT : 1 ≤ T) {E : Set (𝒵 × 𝒱 × (Fin T → α × ℝ))}
    (hE : MeasurableSet E) (z : ℝ) :
    priorStackMeasure (P θ) Q (M.target θ) {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
        priorLogRatio (P θ) (P ϑ) x.1 +
          ((∑ k, ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
            llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) : ℝ) : EReal) ≤ (z : EReal)} ≤
      ENNReal.ofReal (Real.exp z) *
        priorStackMeasure (P ϑ) Q (M.target ϑ) {x | (x.1, x.2.1, priorStackHist f T x) ∈ E} := by
  have hac : ∀ k, M.target θ k ≪ M.target ϑ k := fun k ↦
    (InformationTheory.klDiv_ne_top_iff.1 (hM.targetKL_ne_top k θ ϑ)).1
  have hEm : MeasurableSet {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) | (x.1, x.2.1, priorStackHist f T x) ∈ E} :=
    (measurable_fst.prodMk
      (measurable_snd.fst.prodMk (P016.measurable_priorStackHist hf T))) hE
  obtain ⟨S, hS⟩ : ∃ S : 𝒵 × 𝒱 × (α → ℕ → ℝ) → ℝ, S = fun x ↦
      ∑ k, ∑ i ∈ Finset.range (onlineCount k (priorStackHist f T x)),
        llr (M.target θ k) (M.target ϑ k) (x.2.2 k i) := ⟨_, rfl⟩
  have hSm : Measurable S := hS ▸ Finset.measurable_sum _ fun k _ ↦
    P016.measurable_sum_llr_onlineCount (M.target θ) (M.target ϑ) k hf T
  change priorStackMeasure (P θ) Q (M.target θ) {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
    priorLogRatio (P θ) (P ϑ) x.1 + ((_ : ℝ) : EReal) ≤ (z : EReal)} ≤ _
  simp only [← congrFun hS]
  have hm : MeasurableSet {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
      priorLogRatio (P θ) (P ϑ) x.1 + (S x : EReal) ≤ (z : EReal)} :=
    hEm.inter (measurableSet_le (((P016.measurable_priorLogRatio _ _).comp measurable_fst).add
      (measurable_coe_real_ereal.comp hSm)) measurable_const)
  -- at fixed prior data `ζ`: the probability of `E` under `ϑ`, and the bound under `θ`
  obtain ⟨G, hG⟩ : ∃ G : 𝒵 → ℝ≥0∞, G = fun ζ ↦
      (Q.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target ϑ k))
        (Prod.mk ζ ⁻¹' {x | (x.1, x.2.1, priorStackHist f T x) ∈ E}) := ⟨_, rfl⟩
  have hGm : Measurable G := hG ▸ measurable_measure_prodMk_left hEm
  have hr := Measure.measurable_rnDeriv (P θ) (P ϑ)
  have hsing := Measure.mutuallySingular_singularPart (P θ) (P ϑ)
  have hbound : ∀ ζ,
      (Q.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
        (Prod.mk ζ ⁻¹' {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
          priorLogRatio (P θ) (P ϑ) x.1 + (S x : EReal) ≤ (z : EReal)}) ≤
      hsing.nullSet.indicator
        (fun ζ ↦ ENNReal.ofReal (Real.exp z) * ((P θ).rnDeriv (P ϑ) ζ)⁻¹ * G ζ) ζ := by
    intro ζ
    by_cases hζ : ζ ∈ hsing.nullSet
    · rw [Set.indicator_of_mem hζ, hG]
      dsimp only
      rw [Measure.prod_apply (measurable_prodMk_left hm),
        Measure.prod_apply (measurable_prodMk_left hEm),
        ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurable_prodMk_left hEm))]
      refine lintegral_mono fun u ↦ ?_
      refine (measure_mono fun X hX ↦ ?_).trans (infinitePi_stackHist_change_all hK hac
        (f := fun n h ↦ f n (ζ, u, h))
        (fun n ↦ (hf n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) T
        (F := {h | (ζ, u, h) ∈ E})
        ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE) _)
      refine ⟨hX.1, P016.ofReal_exp_le_of_log_add_le ?_⟩
      have h2 := hX.2
      simp only [priorLogRatio, hζ, ite_true, hS] at h2
      exact h2
    · rw [Set.indicator_of_notMem hζ, nonpos_iff_eq_zero]
      convert measure_empty (μ := Q.prod _)
      ext ⟨u, X⟩
      simp [priorLogRatio, hζ]
  rw [priorStackMeasure, Measure.prod_apply hm, priorStackMeasure, Measure.prod_apply hEm]
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_indicator hsing.measurableSet_nullSet]
  have hP : (P θ).restrict hsing.nullSet =
      ((P ϑ).withDensity ((P θ).rnDeriv (P ϑ))).restrict hsing.nullSet := by
    refine (congrArg (Measure.restrict · hsing.nullSet)
      (Measure.haveLebesgueDecomposition_add (P θ) (P ϑ))).trans ?_
    rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add]
  rw [hP]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hHm : Measurable fun ζ ↦
      ENNReal.ofReal (Real.exp z) * ((P θ).rnDeriv (P ϑ) ζ)⁻¹ * G ζ :=
    (measurable_const.mul hr.inv).mul hGm
  rw [lintegral_withDensity_eq_lintegral_mul _ hr hHm,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hEm)]
  refine lintegral_mono fun ζ ↦ ?_
  simp only [Pi.mul_apply]
  calc (P θ).rnDeriv (P ϑ) ζ *
        (ENNReal.ofReal (Real.exp z) * ((P θ).rnDeriv (P ϑ) ζ)⁻¹ * G ζ)
      = (P θ).rnDeriv (P ϑ) ζ * ((P θ).rnDeriv (P ϑ) ζ)⁻¹ *
          (ENNReal.ofReal (Real.exp z) * G ζ) := by ring
    _ ≤ 1 * (ENNReal.ofReal (Real.exp z) * G ζ) := by gcongr; exact ENNReal.mul_inv_le_one _
    _ = _ := by rw [one_mul, hG]

end Incognita.P018
