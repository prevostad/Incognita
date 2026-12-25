/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRelations

/-! # The closed drift class, the ceiling of an arm and critical arms

The objects of [INC-P016, def:class and def:constant] (paper `P016-value-of-source-data`) that
complete those of [INC-P013] (`Incognita.TransferBandits.UnitDrift`: the four distances
`unitIpm 𝓕`, the strict class `Θ^<` = `unitDriftClass 𝓕 L`, the constant `D_a` =
`unitArmConstant`).

## Main definitions

* `unitClosedDriftClass 𝓕 L`: the class `Θ` of the drift condition `d(ν_k, ν'_k) ≤ L_k`.
* `unitCeiling 𝓕 l P`: the ceiling `β(P, l)`, the largest mean of a law within `l` of `P`.
* `unitLimitKinf 𝓕 l P P' μ`: the divergence `𝒦^∞_a` for very large sources.
* `IsCriticalArm 𝓕 L ν ν' a`: the arm `a` is critical.

## Main statements

* `unitDriftClass_subset_unitClosedDriftClass`, `unitClosedDriftClass_unitMeanClass` (known cases).
* `integral_id_le_unitCeiling` (known case: `m(P) ≤ β(P, l)`) and
  `vecMean_add_reachGain_le_unitCeiling` (relation with `reachGain` of [INC-P002]).
* `unitLimitKinf_eq_kInfUpper` (known case: LMLExplore's `kInfUpper` over the laws within `l` of
  `P'`).
* `not_isCriticalArm_of_bestMean_eq_one` (exclusion); `unitCeiling_unitMeanClass_dirac_zero`, used
  for the witness `Incognita.P016.isCriticalArm_nuHalf`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Identification

open scoped ENNReal

namespace Incognita.TransferBandits

/-! ### The closed class -/

section Class

variable {α : Type*} [MeasurableSpace α] {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ}

/-- The **closed drift class** `Θ` [INC-P016, def:class]: the pairs `(ν, ν')` of instances with laws
on `[0, 1]` such that `d_𝓕(ν_k, ν'_k) ≤ L_k` for every arm `k`. Its subset of the strict
inequalities, `Θ^<`, is `unitDriftClass 𝓕 L` of [INC-P013]. -/
def unitClosedDriftClass (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) : Set (Kernel α ℝ × Kernel α ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ ∀ k, unitIpm 𝓕 (p.1 k) (p.2 k) ≤ L k}

/-- Known case: `Θ^< ⊆ Θ`. -/
lemma unitDriftClass_subset_unitClosedDriftClass :
    unitDriftClass 𝓕 L ⊆ unitClosedDriftClass 𝓕 L :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun k ↦ (hp.2.2 k).le⟩

/-- Known case: for the mean gap, `Θ` is the set `𝒫_L` of [INC-P003]. -/
lemma unitClosedDriftClass_unitMeanClass (L : α → ℝ) :
    unitClosedDriftClass unitMeanClass L = meanBand L := by
  ext p
  simp [unitClosedDriftClass, meanBand, unitIpm_unitMeanClass]

end Class

/-! ### The ceiling and the limit of the constant -/

/-- The **ceiling** `β(P, l) = sup {m(Q) : Q ∈ 𝒫, d(Q, P) ≤ l}` [INC-P016, def:constant]; the
ceiling `b_a` of an arm `a` is `β(ν'_a, L_a)`. A real supremum of numbers of `[0, 1]`, over a set
that contains `m(P)` for `P ∈ 𝒫` and `l ≥ 0`, so without junk value. On a finite support, the
ceiling minus the mean is `reachGain` of [INC-P002] (`vecMean_add_reachGain_le_unitCeiling`). -/
noncomputable def unitCeiling (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P : Measure ℝ) : ℝ :=
  sSup ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
    {Q | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P ≤ l})

/-- The divergence `𝒦^∞_a = inf {KL(ν_a, Q) : m(Q) ≥ μ⋆, d(Q, ν'_a) ≤ L_a}`
[INC-P016, def:constant], with `P = ν_a`, `P' = ν'_a`, `l = L_a` and `μ = μ⋆`; in `ℝ≥0∞`, with
`inf ∅ = ∞`. -/
noncomputable def unitLimitKinf (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ⨅ Q ∈ {Q : ProbabilityMeasure ℝ | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P' ≤ l ∧
    μ ≤ (Q : Measure ℝ)[id]}, klDiv P Q

/-- The arm `a` is **critical** [INC-P016, def:constant]: its ceiling is `μ⋆ < 1`, and
`𝒦^∞_a < ∞`. -/
def IsCriticalArm {α : Type*} [MeasurableSpace α] (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ)
    (ν ν' : Kernel α ℝ) (a : α) : Prop :=
  unitCeiling 𝓕 (L a) (ν' a) = bestMean ν ∧ bestMean ν < 1 ∧
    unitLimitKinf 𝓕 (L a) (ν a) (ν' a) (bestMean ν) < ∞

/-- The means in the definition of the ceiling are at most `1`. -/
lemma mem_upperBounds_unitCeiling (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P : Measure ℝ) :
    1 ∈ upperBounds ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
      {Q | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P ≤ l}) := by
  rintro _ ⟨Q, hQ, rfl⟩
  exact (integral_id_mem_Icc_of_ae_mem_Icc (mem_unitIntervalLaws_iff.1 hQ.1)).2

/-- Known case: `m(P) ≤ β(P, l)` for `P ∈ 𝒫` and `l ≥ 0`. -/
lemma integral_id_le_unitCeiling (𝓕 : Set (ℝ → ℝ)) {l : ℝ} (hl : 0 ≤ l) {P : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) : (P : Measure ℝ)[id] ≤ unitCeiling 𝓕 l P :=
  le_csSup ⟨1, mem_upperBounds_unitCeiling 𝓕 l P⟩ ⟨P, ⟨hP, by rwa [unitIpm_self]⟩, rfl⟩

/-- Relation with [INC-P002, prop:threshold]: for a law `P` carried by a finite set `S ⊆ [0, 1]` and
`l ≥ 0`, the ceiling is at least `m(P) + ω_d(P)`, with `ω_d` the `reachGain` on `S`. It is an
inequality because the laws on `[0, 1]` include those on `S`. -/
lemma vecMean_add_reachGain_le_unitCeiling {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0) (𝓕 : Set (ℝ → ℝ)) {l : ℝ}
    (hl : 0 ≤ l) : vecMean (lawVec S P) + reachGain ((fun f (y : S) ↦ f y) '' 𝓕) l (lawVec S P) ≤
      unitCeiling 𝓕 l P := by
  have h (Q : ProbabilityMeasure ℝ) (hQ : (Q : Measure ℝ) (↑S : Set ℝ)ᶜ = 0)
      (hd : unitIpm 𝓕 Q P ≤ l) : vecMean (lawVec S Q) ≤ unitCeiling 𝓕 l P :=
    le_csSup ⟨1, mem_upperBounds_unitCeiling 𝓕 l P⟩
      ⟨Q, ⟨mem_unitIntervalLaws_of_compl_eq_zero hS hQ, hd⟩, integral_id_eq_vecMean hQ⟩
  refine le_sub_iff_add_le'.1 (reachGain_le
    (sub_nonneg.2 (h ⟨P, ‹_›⟩ hP ((unitIpm_self 𝓕 P).trans_le hl))) fun q hq hd ↦ ?_)
  obtain ⟨Q, hQ, rfl⟩ := exists_probabilityMeasure_lawVec_eq hq
  exact sub_le_sub_right (h Q hQ (by rwa [unitIpm_eq_ipm_lawVec hQ hP])) _

/-- Known case: `𝒦^∞_a` is LMLExplore's `kInfUpper` over the laws of `[0, 1]` within `l` of `P'`,
the form used in the statements of [INC-P013]. -/
lemma unitLimitKinf_eq_kInfUpper (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P : ProbabilityMeasure ℝ)
    (P' : Measure ℝ) (μ : ℝ) :
    unitLimitKinf 𝓕 l P P' μ = kInfUpper ProbabilityMeasure.toMeasure
      {Q ∈ unitIntervalLaws | unitIpm 𝓕 Q P' ≤ l} (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
  simp only [unitLimitKinf, kInfUpper_def, Set.mem_ofPred_eq, and_assoc]

/-! ### Critical arms -/

section Critical

variable {α : Type*} [MeasurableSpace α]

/-- Exclusion: no arm is critical when `μ⋆ = 1`. -/
lemma not_isCriticalArm_of_bestMean_eq_one (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) {ν : Kernel α ℝ}
    (ν' : Kernel α ℝ) (a : α) (hν : bestMean ν = 1) : ¬ IsCriticalArm 𝓕 L ν ν' a :=
  fun h ↦ h.2.1.ne hν

/-- For the mean gap, the ceiling of `δ_0` at `l ∈ [0, 1]` is `l`. -/
lemma unitCeiling_unitMeanClass_dirac_zero {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    unitCeiling unitMeanClass l (Measure.dirac 0) = l := by
  refine le_antisymm (csSup_le ⟨_, diracProba l, ⟨?_, ?_⟩, rfl⟩ ?_) (le_csSup
    ⟨1, mem_upperBounds_unitCeiling _ _ _⟩ ⟨diracProba l, ⟨?_, ?_⟩, ?_⟩)
  any_goals exact mem_unitIntervalLaws_iff.2 ((ae_dirac_iff measurableSet_Icc).2 hl)
  any_goals
    rw [unitIpm_unitMeanClass]
    simp [diracProba, abs_of_nonneg hl.1]
  · rintro _ ⟨Q, hQ, rfl⟩
    have h := hQ.2
    rw [unitIpm_unitMeanClass, integral_dirac, id, sub_zero] at h
    exact (le_abs_self _).trans h
  · simp [diracProba]

end Critical

end Incognita.TransferBandits
