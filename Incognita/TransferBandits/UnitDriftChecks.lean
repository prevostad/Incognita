/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Checks of the objects of [INC-P013, sec:setting] on `[0, 1]`

Witnesses, known cases and exclusions (AGENTS.md §6.4) for the definitions of
`Incognita.TransferBandits.UnitDrift`. The known cases that need other notions of the library or of
its dependencies (`tvDist`, `wassersteinEDist`, `ipm`, `strictMeanBand`, …) are in
`Incognita.TransferBandits.UnitRelations`.

* `unitIpm_self` (witness), `unitIpm_unitMeanClass` (known case: the mean gap),
  `unitIpm_unitMeanClass_dirac` (exclusion: `d(δ_1, δ_0) = 1`).
* `id_mem_unitTvClass`, `id_mem_unitW1Class` (known cases: `x ↦ x` is a test function of the
  total variation and of `W₁`, as the paper notes after def:distances),
  `const_two_not_mem_unitTvClass` (exclusion).
* `mem_unitDriftClass_self` (witness), `not_mem_unitDriftClass_dirac` (exclusion).
* `isLawConsistent_iff_isConsistentOnSizes` (known case: [INC-P002]'s `Cons(N')`).
* `diracProba_one_mem_unitAltPairs` (witness), `unitProgramme_zero_zero` (known case:
  `J(0, 0) = 0`), `unitAltPairs_eq_empty_of_one_lt`, `unitProgramme_eq_top_of_one_lt` and
  `unitDriftConstant_eq_zero_of_one_lt` (exclusion: no law of `𝒫` has a mean above `1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter InformationTheory LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-! ### Integral probability metrics -/

/-- Witness: `d_𝓕(P, P) = 0`. -/
lemma unitIpm_self (𝓕 : Set (ℝ → ℝ)) (P : Measure ℝ) : unitIpm 𝓕 P P = 0 := by
  simp [unitIpm]

/-- Known case: for the test function `x ↦ x`, `d_𝓕` is the mean gap `|m(P) - m(Q)|`. -/
lemma unitIpm_unitMeanClass (P Q : Measure ℝ) :
    unitIpm unitMeanClass P Q = |P[id] - Q[id]| := by
  have : Unique unitMeanClass := Set.uniqueSingleton _
  have hd : ((default : unitMeanClass) : ℝ → ℝ) = id :=
    Set.mem_singleton_iff.mp (default : unitMeanClass).property
  rw [unitIpm, ciSup_unique, hd]

/-- Exclusion: the mean gap between `δ_1` and `δ_0` is `1`, not `0`. -/
lemma unitIpm_unitMeanClass_dirac :
    unitIpm unitMeanClass (Measure.dirac (1 : ℝ)) (Measure.dirac 0) = 1 := by
  rw [unitIpm_unitMeanClass]
  simp

/-- Known case: `x ↦ x` is a test function of the total variation. -/
lemma id_mem_unitTvClass : (id : ℝ → ℝ) ∈ unitTvClass :=
  ⟨measurable_id, fun _ hx ↦ hx⟩

/-- Known case: `x ↦ x` is a test function of the Wasserstein distance. -/
lemma id_mem_unitW1Class : (id : ℝ → ℝ) ∈ unitW1Class :=
  ⟨measurable_id, fun _ hx ↦ hx, LipschitzWith.id.lipschitzOnWith⟩

/-- Exclusion: the constant `2` is not a test function of the total variation. -/
lemma const_two_not_mem_unitTvClass : (fun _ : ℝ ↦ (2 : ℝ)) ∉ unitTvClass := by
  rintro ⟨-, h⟩
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2
  norm_num at this

/-! ### The class `Θ` and consistency -/

variable {α : Type*} [MeasurableSpace α]

/-- Witness: a pair `(ν, ν)` with laws on `[0, 1]` is in `Θ` for every positive `L`. -/
lemma mem_unitDriftClass_self {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) : (ν, ν) ∈ unitDriftClass 𝓕 L :=
  ⟨hν, hν, fun k ↦ by simpa [unitIpm_self] using hL k⟩

/-- Exclusion: the pair `(δ_1, δ_0)` (constant kernels) is not in `Θ` for the mean gap when some
`L_a ≤ 1`. -/
lemma not_mem_unitDriftClass_dirac {L : α → ℝ} {a : α} (ha : L a ≤ 1) :
    (Kernel.const α (Measure.dirac (1 : ℝ)), Kernel.const α (Measure.dirac (0 : ℝ))) ∉
      unitDriftClass unitMeanClass L := by
  rintro ⟨-, -, h⟩
  have := h a
  simp only [Kernel.const_apply, unitIpm_unitMeanClass_dirac] at this
  linarith

/-- Known case: on the class `Θ` of [INC-P002] (laws on a finite set `S`), `IsConsistentOnSizes`
is the consistency class `IsLawConsistent` of [INC-P002]. -/
lemma isLawConsistent_iff_isConsistentOnSizes {S : Finset ℝ} (𝓕 : Set (S → ℝ)) (L : α → ℝ)
    (N' : ℕ → α → ℕ) (π : TransferAlgorithm α) :
    IsLawConsistent 𝓕 L N' π ↔ IsConsistentOnSizes (lawDriftClass 𝓕 L) N' π :=
  Iff.rfl

/-! ### The constant -/

/-- The Dirac mass at `1` is a law of `𝒫`. -/
lemma diracProba_one_mem_unitIntervalLaws : diracProba (1 : ℝ) ∈ unitIntervalLaws := by
  rw [mem_unitIntervalLaws_iff]
  exact (ae_dirac_iff measurableSet_Icc).mpr ⟨zero_le_one, le_rfl⟩

/-- Witness: the pair `(δ_1, δ_1)` is an alternative pair for every level `μ ≤ 1` and every
`l ≥ 0`. -/
lemma diracProba_one_mem_unitAltPairs (𝓕 : Set (ℝ → ℝ)) {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ≤ 1) :
    (diracProba 1, diracProba 1) ∈ unitAltPairs 𝓕 l μ := by
  refine ⟨diracProba_one_mem_unitIntervalLaws, diracProba_one_mem_unitIntervalLaws, ?_, ?_⟩
  · change μ ≤ (Measure.dirac (1 : ℝ))[id]
    simpa using hμ
  · rw [unitIpm_self]
    exact hl

/-- Known case: `J(0, 0) = 0` when an alternative pair exists. -/
lemma unitProgramme_zero_zero (𝓕 : Set (ℝ → ℝ)) {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ≤ 1)
    (P P' : Measure ℝ) : unitProgramme 𝓕 l P P' μ 0 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine (biInf_le _ (diracProba_one_mem_unitAltPairs 𝓕 hl hμ)).trans ?_
  simp

/-- Exclusion: no law of `𝒫` has a mean above `1`, so there is no alternative pair at a level
`μ > 1`. -/
lemma unitAltPairs_eq_empty_of_one_lt (𝓕 : Set (ℝ → ℝ)) (l : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    unitAltPairs 𝓕 l μ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  have h1 : (p.1 : Measure ℝ)[id] ≤ 1 :=
    (integral_id_mem_Icc_of_ae_mem_Icc (mem_unitIntervalLaws_iff.1 hp.1)).2
  linarith [hp.2.2.1]

/-- Exclusion: at a level `μ > 1`, the programme is `∞` (`inf ∅ = ∞`). -/
lemma unitProgramme_eq_top_of_one_lt (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) {μ : ℝ}
    (hμ : 1 < μ) (x c : ℝ) : unitProgramme 𝓕 l P P' μ x c = ∞ := by
  simp [unitProgramme, unitAltPairs_eq_empty_of_one_lt 𝓕 l hμ]

/-- Exclusion: at a level `μ > 1`, every `x > 0` is admissible and the constant is `0`. -/
lemma unitDriftConstant_eq_zero_of_one_lt (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ)
    {μ : ℝ} (hμ : 1 < μ) (c : ℝ) : unitDriftConstant 𝓕 l P P' μ c = 0 := by
  have : {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c} = Set.Ioi 0 := by
    ext x
    simp [unitProgramme_eq_top_of_one_lt 𝓕 l P P' hμ]
  rw [unitDriftConstant, this, csInf_Ioi]

end Incognita.TransferBandits
