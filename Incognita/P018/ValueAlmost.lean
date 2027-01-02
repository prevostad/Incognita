/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper
public import TauCeti.MeasureTheory.Measure.ProductKernel
import Incognita.P016.LearnerRate

/-! # P018, `thm:almost`: the value is attained almost everywhere

With the constant tolerance `1 / (q + 1)` the learner pays at most the value from some horizon on.
This horizon depends on the parameter, but it is bounded outside a set of measure `2^{-q}`. The
tolerance decreases after this horizon, and the Borel–Cantelli lemma concludes.

## Main statements

* `measurable_runLaw_section`: Step 2 of the proof, the probability of an event that depends on the
  parameter is a measurable function of the parameter.
* `measurableSet_goodRun`: Step 2, the event that the run is good for all the sizes.
* `exists_forall_measure_badRun_le`: Step 1.
* `value_almost` [INC-P018, thm:almost].
* `value_countable` [INC-P018, the sentence on a countable `Θ_1` after thm:almost]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P018

section Law

/-- Laws whose divergences are finite and continuous depend measurably on the parameter. -/
lemma measurable_law_of_continuous_klDiv {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {κ : Θ → Measure ℝ} [∀ θ, IsProbabilityMeasure (κ θ)]
    (hfin : ∀ ϑ θ, klDiv (κ ϑ) (κ θ) ≠ ∞)
    (hcont : Continuous fun p : Θ × Θ ↦ klDiv (κ p.1) (κ p.2)) : Measurable κ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h : Continuous fun θ ↦ (κ θ).real s := by
    refine continuous_iff_continuousAt.2 fun θ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have h0 := (tendsto_tvDist_of_continuous_klDiv (fun ϑ ↦ hfin ϑ θ)
      (hcont.comp (Continuous.prodMk_left θ))).div_const 2
    rw [zero_div] at h0
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun ϑ ↦ abs_measureReal_sub_measureReal_le_tvDist_div_two (by simp) hs) h0
  have h1 : (fun θ ↦ κ θ s) = fun θ ↦ ENNReal.ofReal ((κ θ).real s) :=
    funext fun θ ↦ (ofReal_measureReal (μ := κ θ) (s := s)).symm
  rw [h1]
  exact h.measurable.ennreal_ofReal

/-- The law of independent stacks depends measurably on the parameter if their laws do. -/
lemma measurable_infinitePi_stacks {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {N : Ω → Kernel β ℝ} [∀ ω, IsMarkovKernel (N ω)] (hN : ∀ k, Measurable fun ω ↦ N ω k) :
    Measurable fun ω ↦ Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ N ω k := by
  have h1 (k : β) : Measurable fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ N ω k :=
    TauCeti.MeasureTheory.measurable_infinitePi_const.comp
      ((hN k).subtype_mk (h := fun ω ↦ (inferInstance : IsProbabilityMeasure (N ω k))))
  exact TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval fun k ↦
    (h1 k).subtype_mk (h := fun ω ↦
      (inferInstance : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ N ω k))))

end Law

section Run

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  [MeasurableSpace Θ] [BorelSpace Θ]

omit [CompactSpace Θ] [Nonempty Θ] [MeasurableSingletonClass α] [Fintype ι]
  [MeasurableSingletonClass ι] in
/-- [INC-P018, proof of Theorem `thm:almost`, Step 2] The probability under `ℙ_θ`, on the source
space and the stacks of the arms, of an event that depends on `θ` is measurable in `θ`. -/
lemma measurable_runLaw_section (hM : M.HasContinuousDivergences)
    {E : Set (M.uniqueOptimal × SourceSpace ι × (α → ℕ → ℝ))} (hE : MeasurableSet E) :
    Measurable fun θ : M.uniqueOptimal ↦ ((sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
        (Prod.mk θ ⁻¹' E) := by
  let κ₁ : Kernel M.uniqueOptimal (ι → ℕ → ℝ) :=
    ⟨fun θ ↦ Measure.infinitePi fun j ↦ Measure.infinitePi fun _ : ℕ ↦ M.source θ j,
      measurable_infinitePi_stacks (N := fun θ : M.uniqueOptimal ↦ M.source θ) fun j ↦
        (measurable_law_of_continuous_klDiv (κ := fun θ ↦ M.source θ j)
          (hM.sourceKL_ne_top j) (hM.continuous_sourceKL j)).comp measurable_subtypeVal⟩
  let κ₂ : Kernel M.uniqueOptimal (α → ℕ → ℝ) :=
    ⟨fun θ ↦ Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k,
      measurable_infinitePi_stacks (N := fun θ : M.uniqueOptimal ↦ M.target θ) fun k ↦
        (measurable_law_of_continuous_klDiv (κ := fun θ ↦ M.target θ k)
          (hM.targetKL_ne_top k) (hM.continuous_targetKL k)).comp measurable_subtypeVal⟩
  have : IsMarkovKernel κ₁ := ⟨fun θ ↦ by dsimp only [κ₁, Kernel.coe_mk]; infer_instance⟩
  have : IsMarkovKernel κ₂ := ⟨fun θ ↦ by dsimp only [κ₂, Kernel.coe_mk]; infer_instance⟩
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := (Kernel.const M.uniqueOptimal (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ×ₖ
      κ₁) ×ₖ κ₂) hE
  simp only [Kernel.prod_apply, Kernel.const_apply] at h
  exact h

/-- [INC-P018, proof of Theorem `thm:almost`, Step 2] The event, which depends on `θ`, that for all
the orders of the arms and all the deterministic sizes the run with the tolerance `g` does not play
UCB1 and has a regret of at most `(Φ^g_θ + δ) log T`, is measurable. -/
lemma measurableSet_goodRun (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) {T : ℕ} (hT : S.start ≤ T) :
    MeasurableSet {p : M.uniqueOptimal × SourceSpace ι × (α → ℕ → ℝ) |
      ∀ (e : Fin (Fintype.card α) ≃ α) (n : ι → ℕ),
        ENNReal.ofReal (onlineRegret (M.target p.1) (M.ptcHist e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (constSize n) p.2.1)) p.2.2)) ≤
          (M.toleranceValue p.1 g (sizeRatio T (sourceData (constSize n) p.2.1)) +
            ENNReal.ofReal δ) * ENNReal.ofReal (Real.log T) ∧
        ¬ M.PTCFallsBack e S g T (M.sourceEvidence (S.level T) (S.maxPulls T)
          (sourceData (constSize n) p.2.1)) p.2.2} := by
  simp only [Set.ofPred_forall]
  refine .iInter fun e ↦ .iInter fun n ↦ ?_
  have hG := isPriorEvidence_sourceData (S := S) hK hM (ρ := fun _ ↦ constSize n)
    (fun _ ↦ isSizeRule_constSize n) hT
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_le (Measurable.ennreal_ofReal ?_) ?_) ?_
  · unfold onlineRegret
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    refine ((continuous_gap hM k).measurable.comp
      (measurable_subtypeVal.comp measurable_fst)).mul ?_
    exact measurable_from_nat.comp ((measurable_onlineCount k).comp
      ((measurable_ptcHist (M := M) e (S := S) g (T := T) hG).comp measurable_snd))
  · have h := (value_semicontinuous hK hM (fun j ↦ (n j / Real.log T : ℝ).toNNReal) hg).1
    have h' := (upperSemicontinuousOn_iff_restrict.2 h).measurable
    exact ((h'.comp measurable_fst).add_const _).mul_const _
  · exact (measurable_snd (measurableSet_exists_phase (M := M) e (S := S) g (T := T) hG
      {.fallback})).compl

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- [INC-P018, proof of Theorem `thm:almost`, Step 1] For one parameter, from some horizon on, the
run is good for all the orders and all the sizes outside an event of probability at most
`(log T)^{-2}`. -/
lemma exists_forall_measure_badRun_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {g δ : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ T₁ : ℕ, ∀ T ≥ T₁, S.start ≤ T → ((sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
      {x | ∀ (e : Fin (Fintype.card α) ≃ α) (n : ι → ℕ),
        ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (constSize n) x.1)) x.2)) ≤
          (M.toleranceValue θ g (sizeRatio T (sourceData (constSize n) x.1)) +
            ENNReal.ofReal δ) * ENNReal.ofReal (Real.log T) ∧
        ¬ M.PTCFallsBack e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (constSize n) x.1)) x.2}ᶜ ≤
        ENNReal.ofReal (Real.log T ^ 2)⁻¹ := by
  obtain ⟨T₁, hT₁⟩ := one_tolerance hK hM hS hθ hg (half_pos hδ)
  refine ⟨T₁, fun T h1 hT ↦ le_trans ?_ (hS.measure_compl_good_le T (by exact_mod_cast hT) θ)⟩
  refine measure_mono (Set.compl_subset_compl.2 fun x hx ↦ ?_)
  intro e n
  obtain ⟨h, hc⟩ := hT₁ e (fun _ ↦ constSize n) (fun _ ↦ isSizeRule_constSize n) T h1 x.1 hx.1 x.2
    hx.2
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  exact ⟨h, not_ptcFallsBack_of_ptcCommits hc⟩

end Run

/-- [INC-P018, Theorem `thm:almost`] Let `π` be a finite Borel measure on `Θ_1`. There are
tolerances `g_T → 0`, which depend only on the model and on `π`, such that `Plan-Test-Commit` with
these tolerances is consistent for every size rule and, for `π`-almost every `θ ∈ Θ_1` and every
size rule, `E_θ[(R_T / log T - V_θ(c_T))_+] → 0`. -/
theorem value_almost {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    [MeasurableSpace Θ] [BorelSpace Θ] {S : Schedule α} (hS : M.IsSlowSchedule S)
    (μ : Measure M.uniqueOptimal) [IsFiniteMeasure μ] :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card α) ≃ α,
        (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
          M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g)) ∧
        ∀ᵐ θ : M.uniqueOptimal ∂μ, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
          Tendsto (fun T : ℕ ↦
            ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
                (M.value θ (sizeRatio T x.1)).toReal)
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
            atTop (𝓝 0) := by
  have hpos : ∀ q : ℕ, (0 : ℝ) < 1 / ((q : ℝ) + 1) := fun q ↦ by positivity
  have hIcc : ∀ q : ℕ, 1 / ((q : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun q ↦
    ⟨(hpos q).le, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) q])⟩
  -- the event that the run with the tolerance `1 / (q + 1)` is good for all the sizes
  set E : ℕ → ℕ → Set (M.uniqueOptimal × SourceSpace ι × (α → ℕ → ℝ)) := fun q T ↦
    {p | ∀ (e : Fin (Fintype.card α) ≃ α) (n : ι → ℕ),
      ENNReal.ofReal (onlineRegret (M.target p.1) (M.ptcHist e S (1 / ((q : ℝ) + 1)) T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (constSize n) p.2.1)) p.2.2)) ≤
        (M.toleranceValue p.1 (1 / ((q : ℝ) + 1)) (sizeRatio T (sourceData (constSize n) p.2.1)) +
          ENNReal.ofReal (1 / ((q : ℝ) + 1))) * ENNReal.ofReal (Real.log T) ∧
      ¬ M.PTCFallsBack e S (1 / ((q : ℝ) + 1)) T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (constSize n) p.2.1)) p.2.2}
    with hE
  set W : M.uniqueOptimal → Measure (SourceSpace ι × (α → ℕ → ℝ)) := fun θ ↦
    (sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) with hW
  -- Step 2: the sets `A q i` are measurable, nondecreasing in `i`, and their union is `Θ_1`
  set A : ℕ → ℕ → Set M.uniqueOptimal := fun q i ↦ {θ | ∀ T ≥ i, S.start ≤ T →
    W θ (Prod.mk θ ⁻¹' (E q T)ᶜ) ≤ ENNReal.ofReal (Real.log T ^ 2)⁻¹} with hA
  have hAm (q i : ℕ) : MeasurableSet (A q i) := by
    simp only [hA, Set.ofPred_forall]
    exact .iInter fun T ↦ .iInter fun _ ↦ .iInter fun hT ↦ measurableSet_le
      (measurable_runLaw_section hM (measurableSet_goodRun hK hM (hIcc q) _ hT).compl)
        measurable_const
  have hAlim (q : ℕ) : Tendsto (fun i ↦ μ (A q i)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun i ↦ (A q i)ᶜ)
      (fun i ↦ (hAm q i).compl.nullMeasurableSet)
      (fun i j hij ↦ Set.compl_subset_compl.2 fun θ hθ T hT ↦ hθ T (hij.trans hT))
      ⟨0, measure_ne_top _ _⟩
    have h0 : ⋂ i, (A q i)ᶜ = ∅ := by
      rw [← Set.compl_iUnion, Set.compl_empty_iff, Set.eq_univ_iff_forall]
      exact fun θ ↦ Set.mem_iUnion.2
        (exists_forall_measure_badRun_le hK hM hS θ.property (hIcc q) (hpos q))
    rwa [h0, measure_empty] at h
  -- Step 3: the tolerances
  have hφ (q : ℕ) : ∃ i, μ (A q i)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ q :=
    ((hAlim q).eventually_le_const (ENNReal.pow_pos (by simp) q)).exists
  choose φ hφ using hφ
  obtain ⟨q, -, hq, hφq⟩ := P016.exists_monotone_tendsto_eventually fun q : ℕ ↦
    eventually_ge_atTop (φ q)
  have hg0 : Tendsto (fun T ↦ 1 / ((q T : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  have hBC : ∀ᵐ θ ∂μ, ∀ᶠ q in atTop, θ ∈ A q (φ q) := by
    have h := ae_eventually_notMem (μ := μ) (s := fun q ↦ (A q (φ q))ᶜ)
      (ne_top_of_le_ne_top (by simp [ENNReal.tsum_geometric]) (tsum_le_tsum hφ))
    simpa only [Set.notMem_compl_iff] using h
  -- Step 4: the conclusion
  refine ⟨fun T ↦ 1 / ((q T : ℝ) + 1), fun T ↦ hIcc (q T), hg0, fun e ↦
    ⟨fun ρ hρ ↦ isConsistentLearner_sourcePlanTestCommit hK hM hS hρ e (fun T ↦ hIcc (q T)) hg0,
      ?_⟩⟩
  filter_upwards [hBC] with θ hθ ρ hρ
  refine tendsto_lintegral_posPart hK hM hS hρ e (fun T ↦ hIcc (q T)) hg0 (θ : Θ)
    (V := fun T s ↦ M.value θ (sizeRatio T s))
    (fun T s ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hM θ.property _))
    fun ε hε ↦ ?_
  filter_upwards [hq.eventually hθ, hφq, hg0.eventually_le_const hε, eventually_ge_atTop S.start]
    with T hT hφT hεT hST
  refine ⟨Prod.mk θ ⁻¹' (E (q T) T)ᶜ, hT T hφT hST, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (Set.notMem_compl_iff.1 hx : (θ, x) ∈ E (q T) T) e (ρ T x.1)
  refine ⟨h1.trans ?_, h2⟩
  gcongr
  exact StructuredModel.toleranceValue_le_value _ (hpos (q T)) _

/-- [INC-P018, Theorem `thm:almost`, the sentence "In particular, if `Θ_1` is countable…" after it]
Let `Θ_1` be countable. One learner attains `V_θ` at every `θ ∈ Θ_1`: there are tolerances
`g_T → 0`, which depend only on the model, such that `Plan-Test-Commit` with these tolerances is
consistent for every size rule and, for every `θ ∈ Θ_1` and every size rule,
`E_θ[(R_T / log T - V_θ(c_T))_+] → 0`.

Form: that of `value_almost`, and "attains" has the sense of `thm:almost`. The tolerances are chosen
before the size rule, `θ` and the order `e` of the arms; they may depend on the slow schedule `S`,
which `lem:schedule` chooses from the model. -/
theorem value_countable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (hc : M.uniqueOptimal.Countable) {S : Schedule α}
    (hS : M.IsSlowSchedule S) :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card α) ≃ α, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
              (M.value θ (sizeRatio T x.1)).toReal)
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
          atTop (𝓝 0) := by
  let _ : MeasurableSpace Θ := borel Θ
  have : BorelSpace Θ := ⟨rfl⟩
  have : Countable M.uniqueOptimal := hc.to_subtype
  -- a finite measure with a positive mass at each point
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero M.uniqueOptimal
  set μ : Measure M.uniqueOptimal := Measure.sum fun θ ↦ w θ • Measure.dirac θ with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.sum_apply _ .univ]
    simpa using hsum.trans ENNReal.one_lt_top⟩
  obtain ⟨g, hg, hg0, h⟩ := value_almost hK hM hS μ
  refine ⟨g, hg, hg0, fun e ρ hρ ↦ ⟨(h e).1 ρ hρ, fun θ hθ ↦ ?_⟩⟩
  have hae := (h e).2
  rw [hμ, Measure.ae_sum_iff] at hae
  have h1 := (Measure.ae_ennreal_smul_measure_iff (hw ⟨θ, hθ⟩).ne').1 (hae ⟨θ, hθ⟩)
  rw [ae_dirac_eq, eventually_pure] at h1
  exact h1 ρ hρ

end Incognita.P018
