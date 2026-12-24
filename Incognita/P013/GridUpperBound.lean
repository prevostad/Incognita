/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.UpperBoundTransfer
public import Incognita.P013.DiracConstant
public import Incognita.P013.Reduction
public import Incognita.P013.TypesDeviation

/-! # P013: the rounded learner on a fixed grid

`grid_upper_bound` [INC-P013, Theorem `thm:main`(i), (ii)]: by the reduction
(`lintegral_onlineCount_roundedTransfer_const`), the pulls of `Rounded-Transfer_M` on `(ν, ν')` are
those of KL-UCB-`d`-Transfer on the rounded instance, on the finite support `S_M`, and the theorem
is [INC-P002, thm:main] there.

`grid_suboptimal` [INC-P013, Proposition `prop:fixed-grid`]: without source data, on two Dirac laws,
the constant `1/𝒦^(M)_a` of the fixed grid is attained, by the lower bound of [INC-P002] on the
rounded instance, and is strictly above `1/𝒦_inf`, by Lemma `lem:strict-loss`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-! ### The rounded instance -/

section Rounded

variable {α : Type*} [MeasurableSpace α]

/-- [INC-P013, Lemma `lem:reduction`] The rounded instance `(ν_k ρ_M)_k`: an instance on `S_M` with
the same means. -/
lemma exists_roundedInstance [Countable α] [MeasurableSingletonClass α] {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) {M : ℕ} (hM : 1 ≤ M) :
    ∃ νr ∈ supportBandits (unitGrid M) α, (∀ k, νr k = roundLaw M (ν k)) ∧
      (∀ k, (νr k)[id] = (ν k)[id]) ∧ bestMean νr = bestMean ν := by
  have := hν.1
  have hm (k : α) : (roundLaw M (ν k))[id] = (ν k)[id] :=
    integral_id_roundLaw hM (P := ⟨ν k, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hν.2 k))
  exact ⟨Kernel.ofFunOfCountable fun k ↦ roundLaw M (ν k),
    ⟨⟨fun k ↦ isProbabilityMeasure_roundLaw M (ν k)⟩, fun k ↦ roundLaw_compl_unitGrid M (ν k)⟩,
    fun _ ↦ rfl, hm, iSup_congr hm⟩

/-- [INC-P013, Lemma `lem:reduction`(b)] The distance on the grid between the rounded laws is at
most the distance between the laws. -/
lemma ipm_lawVec_roundLaw_le {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {M : ℕ}
    (hM : 1 ≤ M) (k : α) :
    ipm ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) (lawVec (unitGrid M) (roundLaw M (ν k)))
      (lawVec (unitGrid M) (roundLaw M (ν' k))) ≤ unitIpm 𝓕 (ν k) (ν' k) := by
  have := hν.1
  have := hν'.1
  have := isProbabilityMeasure_roundLaw M (ν k)
  have := isProbabilityMeasure_roundLaw M (ν' k)
  rw [← unitIpm_eq_ipm_lawVec (roundLaw_compl_unitGrid M _) (roundLaw_compl_unitGrid M _)]
  exact unitIpm_roundLaw_le hM h𝓕 (P := ⟨ν k, inferInstance⟩) (Q := ⟨ν' k, inferInstance⟩)
    (mem_unitIntervalLaws_iff.2 (hν.2 k)) (mem_unitIntervalLaws_iff.2 (hν'.2 k))

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- [INC-P013, Lemma `lem:reduction`(c)] The mean number of pulls of `Rounded-Transfer_M` is that of
KL-UCB-`d`-Transfer on the rounded instance. -/
lemma lintegral_onlineCount_roundedTransfer_const (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ)
    {ν ν' νr νr' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν'] [IsMarkovKernel νr]
    [IsMarkovKernel νr'] {M : ℕ} (hνr : ∀ k, νr k = roundLaw M (ν k))
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k)) (n : α → ℕ) (T : ℕ) (a : α) :
    ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize n) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T) =
      ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure νr' (constSize n) νr
        (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) T) :=
  lintegral_gameMeasure_roundedTransfer_const 𝓕 L hνr hνr' n T
    (g := fun h ↦ (onlineCount a h : ℝ≥0∞))
    ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp (measurable_onlineCount a))
    fun _ _ ↦ rfl

end Rounded

/-! ### The upper bound -/

/-- [INC-P013, Theorem `thm:main`(i), (ii)] On a fixed grid `S_M`, the rounded learner pulls a
suboptimal arm at most `log T / 𝒦^(M)_a` and at most `D^(M)_a(c_a) log T` times, to first order. -/
theorem grid_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ} (hM : 1 ≤ M) (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν) :
    let E : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν'
      (constSize (N' T)) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) /
        ENNReal.ofReal (Real.log T)
    (limsup E atTop ≤ (unitGridKs M (ν a) (bestMean ν))⁻¹ ∧
      0 < unitGridKs M (ν a) (bestMean ν)) ∧
    ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      limsup E atTop ≤
        ENNReal.ofReal (unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) c) := by
  intro E
  have := hν.1
  have := hν'.1
  obtain ⟨νr, hr, hνr, hm, hb⟩ := exists_roundedInstance hν hM
  obtain ⟨νr', hr', hνr', -, -⟩ := exists_roundedInstance hν' hM
  have := hr.1
  have := hr'.1
  have hS : ∀ y ∈ unitGrid M, y ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ mem_Icc_of_mem_unitGrid M
  have hS2 : 2 ≤ (unitGrid M).card := by rw [card_unitGrid hM]; omega
  have hG := isTestClass_image_unitGrid M h𝓕
  have har : (νr a)[id] < bestMean νr := by rwa [hm, hb]
  have hopt : ∃ i, (νr i)[id] = bestMean νr ∧ ipm ((fun f (y : unitGrid M) ↦ f y) '' 𝓕)
      (lawVec (unitGrid M) (νr i)) (lawVec (unitGrid M) (νr' i)) < L i :=
    ⟨i, by rw [hm, hb, hi], by
      rw [hνr, hνr']; exact (ipm_lawVec_roundLaw_le hν hν' h𝓕 hM i).trans_lt hid⟩
  have hE : E = fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure νr'
      (constSize (N' T)) νr (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) T)) /
        ENNReal.ofReal (Real.log T) :=
    funext fun T ↦ by
      rw [← lintegral_onlineCount_roundedTransfer_const 𝓕 L hνr hνr' (N' T) T a]
  have hKs : unitGridKs M (ν a) (bestMean ν) =
      vecKs (unitGrid M) (lawVec (unitGrid M) (νr a)) (bestMean νr) := by
    rw [unitGridKs, hνr, hb]
  rw [hE, hKs]
  refine ⟨⟨P002.upper_bound_klucb hK hS hS2 hG hL hr hr' hopt N' har,
    vecKs_lawVec_pos hS hr har⟩, fun c _ hc ↦ ?_⟩
  have h := P002.upper_bound_transfer hK hS hS2 hG hL hr hr' hopt N' har hc
  rwa [armConstant, hνr, hνr', hb] at h

/-! ### A fixed grid is not enough -/

/-- [INC-P013, proof of Proposition `prop:fixed-grid`] Without source data, the pulls of
`Rounded-Transfer_M` are `(1/𝒦^(M)_a + o(1)) log T`: the lower bound of [INC-P002] on the rounded
instance, at `c = 0`. -/
lemma tendsto_grid_pulls_zero {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {M : ℕ} (hM : 1 ≤ M) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦ (∫⁻ y, (onlineCount a y.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize fun _ ↦ 0) ν
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) / ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (unitGridKs M (ν a) (bestMean ν))⁻¹) := by
  obtain ⟨hν, hν', hd⟩ := hνν'
  dsimp only at hν hν' hd
  have := hν.1
  have := hν'.1
  obtain ⟨νr, hr, hνr, hm, hb⟩ := exists_roundedInstance hν hM
  obtain ⟨νr', hr', hνr', -, -⟩ := exists_roundedInstance hν' hM
  have := hr.1
  have := hr'.1
  have hS : ∀ y ∈ unitGrid M, y ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ mem_Icc_of_mem_unitGrid M
  have hS2 : 2 ≤ (unitGrid M).card := by rw [card_unitGrid hM]; omega
  have hG := isTestClass_image_unitGrid M h𝓕
  have har : (νr a)[id] < bestMean νr := by rwa [hm, hb]
  have hΘ : (νr, νr') ∈ lawDriftClass ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L :=
    ⟨hr, hr', fun k ↦ by
      dsimp only
      rw [hνr, hνr']; exact (ipm_lawVec_roundLaw_le hν hν' h𝓕 hM k).trans_lt (hd k)⟩
  have hlim := P002.optimal_tendsto_pulls hK hS hS2 hG hL hΘ (fun _ _ ↦ 0) (c := fun _ ↦ 0)
    (fun _ _ ↦ by simp) har
  have hge := P002.inv_vecKs_le_armConstant hK hS hS2 (Finset.card_pos.1 (by omega)) hG hL hr hr'
    har le_rfl (.inl rfl)
  simp_rw [← lintegral_onlineCount_roundedTransfer_const 𝓕 L hνr hνr'] at hlim
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  have hup := (grid_upper_bound hK h𝓕 hL hν hν' hi (hd i) hM (fun _ _ ↦ 0) ha).1.1
  rw [hlim.limsup_eq] at hup
  have hKs : unitGridKs M (ν a) (bestMean ν) =
      vecKs (unitGrid M) (lawVec (unitGrid M) (νr a)) (bestMean νr) := by
    rw [unitGridKs, hνr, hb]
  rwa [le_antisymm hup (hKs ▸ hge)] at hlim

/-- [INC-P013, Proposition `prop:fixed-grid`] For every `M ≥ 2`, on the instance `(δ_{μ₁}, δ_x)`
without source data, the first-order constant of the learner on the grid `S_M` is strictly above
that of the lower bound. -/
theorem grid_suboptimal {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M j : ℕ}
    (hj : j + 2 ≤ M) {x μ₁ : ℝ} (hx : x ∈ Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M))
    (hμ₁ : μ₁ ∈ Set.Ico (((j : ℝ) + 1) / M) 1) {ν : Kernel α ℝ} (hνi : ν i = Measure.dirac μ₁)
    (hνa : ν a = Measure.dirac x) {K : ℝ≥0∞}
    (hKinf : K = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (diracProba x) μ₁) :
    (ν, ν) ∈ unitDriftClass 𝓕 L ∧
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν a 0) = K⁻¹ ∧
    Tendsto (fun T : ℕ ↦ (∫⁻ y, (onlineCount a y.2 : ℝ≥0∞) ∂(gameMeasure ν (constSize fun _ ↦ 0) ν
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) / ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (unitGridKs M (ν a) (bestMean ν))⁻¹) ∧
    K⁻¹ < (unitGridKs M (ν a) (bestMean ν))⁻¹ := by
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  have hxμ : x < μ₁ := hx.2.trans_le hμ₁.1
  have hlog : 0 < Real.log ((1 - x) / (1 - μ₁)) :=
    Real.log_pos ((one_lt_div (by linarith [hμ₁.2])).2 (by linarith))
  obtain ⟨hΘ, hb, -, hD1, hD2, -⟩ := dirac_constant hK hia hx0 hxμ hμ₁.2 hL hνi hνa rfl rfl rfl
  have hΘ' := hΘ 𝓕 h𝓕
  obtain ⟨hle, hlt, hKeq⟩ := grid_strict_loss hj rfl rfl hx hμ₁ rfl
  rw [← hKinf] at hKeq
  have hD : unitArmConstant 𝓕 L ν ν a 0 = 1 / Real.log ((1 - x) / (1 - μ₁)) := by
    rcases h𝓕 with h | h | h | h
    · rw [hD1 𝓕 (.inl h) 0 le_rfl]; simp
    · rw [hD1 𝓕 (.inr h) 0 le_rfl]; simp
    · rw [hD2 𝓕 (.inl h) 0 le_rfl]; simp
    · rw [hD2 𝓕 (.inr h) 0 le_rfl]; simp
  have ha : (ν a)[id] < bestMean ν := by rwa [hb, hνa, integral_dirac, id]
  refine ⟨hΘ', by rw [hD, hKeq, one_div, ENNReal.ofReal_inv_of_pos hlog],
    tendsto_grid_pulls_zero hK.ge h𝓕 hL hΘ' (by omega) ha, ENNReal.inv_lt_inv.2 ?_⟩
  rw [hb, hνa, hKeq]
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hlog).2 hlt)

end Incognita.P013
