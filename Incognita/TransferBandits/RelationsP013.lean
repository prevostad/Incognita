/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ExactConstant
public import Incognita.P016.SeveralSourcesAlternative
public import Incognita.TransferBandits.LogPulls
public import Incognita.TransferBandits.UnitRelations

/-! # Relations between P013 and P002, P003, P008

The statements of [INC-P013] (`papers/P013-transfer-on-unit-interval`) against those of [INC-P002],
[INC-P003] and [INC-P008]. The implying results are hypotheses, in the form of their frozen
statements.

## Main statements

* `Relations.isConsistentOn_roundedTransfer_of_refined_upper_bound`: [INC-P013, Theorem
  `thm:refined`(i)], which allows random source sizes, puts the rounded learners in the class
  `𝒞(Θ)` of [INC-P008], consistent against **every source strategy**. [INC-P013, Corollary
  `cor:exact`] states the consistency for deterministic sizes only.
* `Relations.isConsistent_roundedTransfer_of_refined_upper_bound`: for the mean gap and the bounds
  `L'_k > L_k`, they are in the class `𝒞_L` of [INC-P003].
* `Relations.exact_constant_of_lower_bound_of_refined_upper_bound`: the lower bound `prop:lower` and
  the upper bound `thm:refined` imply [INC-P013, Corollary `cor:exact`, consistency and counts].
* `Relations.tendsto_pulls_of_lower_bound_gt_of_refined_upper_bound`: the lower bound of [INC-P008,
  Theorem `thm:main`(ii)] and the upper bound of [INC-P013, Theorem `thm:refined`(i)] meet: if
  `μ'_a > μ⋆ - L_a`, the pulls of the rounded learner are `(1 / 𝒦_a + o(1)) log T` for every source
  strategy with finite expected sizes.
* `Relations.sub_div_le_unitArmConstant_of_lower_bound_lt`: on the same learner, [INC-P008, Theorem
  `thm:main`(i)] and [INC-P013, Theorem `thm:refined`(ii)] give
  `(1 - 𝒦'_a c)_+ / 𝒦_a ≤ D_a(c)` for the mean gap (no contradiction).
* `Relations.isLawConsistent_of_isConsistentOnSizes`: a learner of `Cons(N')` on `[0, 1]` belongs to
  the class `Cons(N')` of [INC-P002] on every finite support `S ⊆ [0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Bandits LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.TransferBandits.Relations

variable {α : Type*} [MeasurableSpace α]

section Rounded

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- **Implication** [INC-P013, `thm:refined`(i) ⇒ INC-P008, `def:class`]: the upper bound
`limsup_T E[N_a(T)] / log T ≤ 1 / 𝒦_inf(ν_a, μ⋆)` for all random source sizes puts the rounded
learners in `𝒞(Θ)`: they are consistent on `Θ` against every source strategy. -/
lemma isConsistentOn_roundedTransfer_of_refined_upper_bound {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ}
    {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hup : ∀ {ν ν' : Kernel α ℝ}, ν ∈ unitBandits α → ν' ∈ unitBandits α → ∀ {i : α},
      (ν i)[id] = bestMean ν → unitIpm 𝓕 (ν i) (ν' i) < L i →
      ∀ {N' : ℕ → SourceSpace α → α → ℕ}, (∀ T, Measurable (N' T)) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → ∀ {P : ProbabilityMeasure ℝ}, (P : Measure ℝ) = ν a →
      limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
        (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
          (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹) :
    IsConsistentOn (unitDriftClass 𝓕 L) (roundedTransfer 𝓕 L M δ) := by
  intro ν ν' hΘ ρ hρ a ⟨b, hb⟩ p hp
  obtain ⟨hν, hν', hd⟩ := hΘ
  have := hν.1
  have := hν'.1
  have ha : (ν a)[id] < bestMean ν := hb.trans_le (P008.integral_id_le_bestMean ν b)
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  exact tendsto_integral_onlineCount_div_rpow_of_limsup_le a _
    (ENNReal.inv_ne_top.2 (P013.kInfUpper_unitIntervalLaws_pos (P := ⟨ν a, inferInstance⟩)
      (mem_unitIntervalLaws_iff.2 (hν.2 a)) ha (P008.bestMean_le_one hν)).ne')
    (hup hν hν' hi (hd i) (fun T ↦ (hρ T).measurable) ha rfl) hp

/-- **Implication** [INC-P013, `thm:refined`(i) ⇒ INC-P003, `def:consistency`]: for the mean gap,
the rounded learners run with bounds `L'_k > L_k` are in the class `𝒞_L`, whose drift condition
`|μ_k - μ'_k| ≤ L_k` is not strict. -/
lemma isConsistent_roundedTransfer_of_refined_upper_bound {L L' : α → ℝ} (hLL' : ∀ k, L k < L' k)
    {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hup : IsConsistentOn (unitDriftClass unitMeanClass L')
      (roundedTransfer unitMeanClass L' M δ)) :
    IsConsistent L (roundedTransfer unitMeanClass L' M δ) :=
  fun ν ν' h ↦ hup ν ν'
    ⟨h.1, h.2.1, fun k ↦ by rw [unitIpm_unitMeanClass]; exact (h.2.2 k).trans_lt (hLL' k)⟩

/-- **Implication** [INC-P013, `prop:lower` and `thm:refined` ⇒ `cor:exact`, consistency and
counts]: the two bounds, taken as hypotheses in the form of their frozen statements, meet at
`D_a(c_a)`. Same hypotheses and constant. -/
lemma exact_constant_of_lower_bound_of_refined_upper_bound {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ}
    {M : ℕ → ℕ} {δ : ℕ → ℝ} (N' : ℕ → α → ℕ)
    (hlow : ∀ {π : TransferAlgorithm α}, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π →
      ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ unitDriftClass 𝓕 L → ∀ {a : α}, (ν a)[id] < bestMean ν →
      limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞ →
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
          (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
        liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)) atTop)
    (hup : ∀ {ν ν' : Kernel α ℝ}, ν ∈ unitBandits α → ν' ∈ unitBandits α → ∀ {i : α},
      (ν i)[id] = bestMean ν → unitIpm 𝓕 (ν i) (ν' i) < L i →
      ∀ {N' : ℕ → SourceSpace α → α → ℕ}, (∀ T, Measurable (N' T)) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → ∀ {P : ProbabilityMeasure ℝ}, (P : Measure ℝ) = ν a →
      let E : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (roundedTransfer 𝓕 L M δ) T)) / ENNReal.ofReal (Real.log T)
      limsup E atTop ≤ (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, E T ≤
        ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((N' T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν') + ENNReal.ofReal ε) ∧
      ∀ c : ℝ, 0 ≤ c → TendstoInMeasure (sourceMeasure ν')
        (fun (T : ℕ) ω ↦ (N' T ω a : ℝ) / Real.log T) atTop (fun _ ↦ c) →
        limsup E atTop ≤ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c)) :
    IsConsistentOnSizes (unitDriftClass 𝓕 L) N' (roundedTransfer 𝓕 L M δ) ∧
    ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitDriftClass 𝓕 L → ∀ a, (ν a)[id] < bestMean ν →
      ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      let E : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
      Tendsto (E (roundedTransfer 𝓕 L M δ)) atTop
        (𝓝 (ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c))) ∧
      ∀ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤ liminf (E π) atTop := by
  have hcons := (isConsistentOn_roundedTransfer_of_refined_upper_bound
    fun hν hν' _ hi hid _ hN _ ha _ hP ↦ (hup hν hν' hi hid hN ha hP).1).isConsistentOnSizes N'
  refine ⟨hcons, fun ν ν' hΘ a ha c hc hlim ↦ ?_⟩
  intro E
  have hlow' (π : TransferAlgorithm α) (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) :
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤ liminf (E π) atTop := by
    have hsup := P002.limsup_div_log_eq_ofReal hlim
    have h := hlow hπ hΘ ha (by rw [hsup]; exact ENNReal.ofReal_lt_top)
    rwa [hsup, ENNReal.toReal_ofReal hc] at h
  refine ⟨tendsto_of_le_liminf_of_limsup_le (hlow' _ hcons) ?_, hlow'⟩
  have := hΘ.2.1.1
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  exact (hup hΘ.1 hΘ.2.1 hi (hΘ.2.2 i) (N' := fun T ↦ constSize (N' T))
    (fun _ ↦ measurable_const) ha (P := ⟨ν a, hΘ.1.1.isProbabilityMeasure a⟩) rfl).2.2 c hc
      (tendstoInMeasure_of_tendsto_ae (f := fun (T : ℕ) _ ↦ (N' T a : ℝ) / Real.log T)
        (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ hlim))

/-- **Lower against upper bound** [INC-P008, `thm:main`(ii) and INC-P013, `thm:refined`(i)]: for the
mean gap, if `μ'_a > μ⋆ - L_a`, the lower bound on `𝒞(𝒫^<_L)` and the upper bound for the rounded
learner, which is in that class (`isConsistentOn_roundedTransfer_of_refined_upper_bound`), are both
`1 / 𝒦_a`: for every source strategy with finite expected sizes, `E[N_a(T)] / log T → 1 / 𝒦_a`. The
two papers write `𝒦_a` with the laws of mean `> μ⋆` and `≥ μ⋆`; both forms are `∞` at `μ⋆ = 1`. -/
lemma tendsto_pulls_of_lower_bound_gt_of_refined_upper_bound {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ strictMeanBand L)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hlow : 1 / dInf BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (ρ T) ν (roundedTransfer unitMeanClass L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop)
    (hup : ∀ {i : α}, (ν i)[id] = bestMean ν → unitIpm unitMeanClass (ν i) (ν' i) < L i →
      (∀ T, Measurable (ρ T)) → ∀ {P : ProbabilityMeasure ℝ}, (P : Measure ℝ) = ν a →
      limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (ρ T) ν (roundedTransfer unitMeanClass L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
        (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
          (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))⁻¹) :
    Tendsto (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (ρ T) ν (roundedTransfer unitMeanClass L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (1 / dInf BatchedBandits.unitLaws (ν a) (bestMean ν))) := by
  have := hνν'.1.1
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  have hid : unitIpm unitMeanClass (ν i) (ν' i) < L i := by
    rw [unitIpm_unitMeanClass]
    exact hνν'.2.2 i
  refine tendsto_of_le_liminf_of_limsup_le hlow
    ((hup hi hid (fun T ↦ (hρ T).measurable) (P := ⟨ν a, inferInstance⟩) rfl).trans_eq ?_)
  rw [one_div]
  congr 1
  rcases (P008.bestMean_le_one hνν'.1).lt_or_eq with h | h
  · exact (P016.dInf_unitLaws_eq_kInfUpper ⟨ν a, inferInstance⟩ h).symm
  · rw [h, BatchedBandits.dInf_unitLaws_eq_top_of_one_le _ le_rfl]
    exact P013.kInfUpper_one_eq_top (P := ⟨ν a, inferInstance⟩) (h ▸ ha)

/-- **Lower against upper bound** [INC-P008, `thm:main`(i) and INC-P013, `thm:refined`(ii)]: for the
mean gap and deterministic sizes with `N'_a(T) / log T → c`, the lower bound
`(1 / 𝒦_a) liminf_T (1 - 𝒦'_a N'_a(T) / log T)_+` on `𝒞(𝒫^<_L)` and the upper bound `D_a(c)` for the
rounded learner give `(1 - 𝒦'_a c)_+ / 𝒦_a ≤ D_a(c)`. No contradiction: a pair `(Q, Q')` of means
`μ⋆` and `μ⋆ - L_a` is an alternative pair, so `J_a(x, c) ≤ x 𝒦_a + c 𝒦'_a`. -/
lemma sub_div_le_unitArmConstant_of_lower_bound_lt {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ}
    {ν ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (N' : ℕ → α → ℕ) {a : α} {c : ℝ}
    (hc : Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c))
    (hfin : dInf BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞)
    (hlow : (liminf (fun T : ℕ ↦ 1 - dInf BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) *
          ((∫⁻ ω, (constSize (N' T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
            ENNReal.ofReal (Real.log T))) atTop) /
        dInf BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (roundedTransfer unitMeanClass L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop)
    (hup : limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (roundedTransfer unitMeanClass L M δ) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
      ENNReal.ofReal (unitArmConstant unitMeanClass L ν ν' a c)) :
    (1 - dInf BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) * ENNReal.ofReal c) /
        dInf BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      ENNReal.ofReal (unitArmConstant unitMeanClass L ν ν' a c) := by
  have := hν'.1
  have hlim : Tendsto (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (ENNReal.ofReal c)) := by
    refine ((ENNReal.continuous_ofReal.tendsto c).comp hc).congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
      with T hT
    simp only [Function.comp_apply] at hT ⊢
    rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_natCast]
  have h := (ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.const_mul hlim
    (.inr hfin.ne)) (.inl ENNReal.one_ne_top)).liminf_eq (f := atTop) (a := (1 : ℝ≥0∞) -
      dInf BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) * ENNReal.ofReal c)
  simp only [constSize, lintegral_const, measure_univ, mul_one] at hlow
  rw [h] at hlow
  exact (hlow.trans liminf_le_limsup).trans hup

end Rounded

/-- **Relation between [INC-P013, `def:class`] and [INC-P002, `def:class`]**: for a finite support
`S ⊆ [0, 1]`, the instances of `Θ` on `S` are instances of `Θ` on `[0, 1]` (with the test functions
restricted to `S`), so every learner of `Cons(N')` on `[0, 1]` is in `Cons(N')` on `S`. -/
lemma isLawConsistent_of_isConsistentOnSizes {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {N' : ℕ → α → ℕ}
    {π : TransferAlgorithm α} (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) :
    IsLawConsistent ((fun f (y : S) ↦ f y) '' 𝓕) L N' π := by
  have hunit {ν : Kernel α ℝ} (hν : ν ∈ supportBandits S α) : ν ∈ unitBandits α :=
    ⟨hν.1, fun k ↦ measure_mono_null (Set.compl_subset_compl.2 hS) (hν.2 k)⟩
  intro ν ν' ⟨hν, hν', hd⟩
  have := hν.1
  have := hν'.1
  exact hπ ν ν' ⟨hunit hν, hunit hν', fun k ↦ by
    rw [unitIpm_eq_ipm_lawVec (hν.2 k) (hν'.2 k)]; exact hd k⟩

end Incognita.TransferBandits.Relations
