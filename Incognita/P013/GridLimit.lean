/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ProgrammeShape
public import Incognita.P013.Rounding

/-! # P013: the programmes and the constants on the grids

[INC-P013, Lemmas `lem:J-order` and `lem:J-limit`, Theorem `thm:main`(iii)]. Rounding an alternative
pair to a coarser grid keeps it an alternative pair and does not increase its cost, so
`J^(M) ≤ J^(M') ≤ J` when `M` divides `M'`. As the alternatives on the grid are alternatives on
`[0, 1]`, `J^(M)` is at least the programme on `[0, 1]` of the rounded laws
(`unitProgramme_roundLaw_le`); the rounded laws tend weakly to the laws, and the programme is lower
semicontinuous (Lemma `lem:lsc-unit`), so `J^(M) → J`. This replaces the extraction of a subsequence
of near-optimal pairs in the paper. The constants follow, as first crossings of the level `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {M : ℕ} {𝓕 : Set (ℝ → ℝ)} {P P' : ProbabilityMeasure ℝ}

/-- [INC-P013, proof of Lemma `lem:J-order`] The rounding of an alternative pair is an alternative
pair. -/
lemma roundLaw_mem_unitAltPairs (hM : 1 ≤ M) (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l μ : ℝ}
    {p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ} (hp : p ∈ unitAltPairs 𝓕 l μ) :
    ((⟨roundLaw M p.1, isProbabilityMeasure_roundLaw M p.1⟩,
      ⟨roundLaw M p.2, isProbabilityMeasure_roundLaw M p.2⟩) :
        ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) ∈ unitAltPairs 𝓕 l μ :=
  ⟨roundLaw_mem_unitIntervalLaws M _, roundLaw_mem_unitIntervalLaws M _,
    hp.2.2.1.trans_eq (integral_id_roundLaw hM hp.1).symm,
    (unitIpm_roundLaw_le hM h𝓕 hp.1 hp.2.1).trans hp.2.2.2⟩

/-- [INC-P013, Lemma `lem:J-order`], the second inequality: `J^(M)_a(x, c) ≤ J_a(x, c)`. -/
lemma unitGridProgramme_le_unitProgramme (hM : 1 ≤ M) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (P P' : ProbabilityMeasure ℝ) (l μ x c : ℝ) :
    unitGridProgramme M 𝓕 l P P' μ x c ≤ unitProgramme 𝓕 l P P' μ x c := by
  rw [unitGridProgramme_eq_iInf]
  refine le_iInf₂ fun p hp ↦ (iInf₂_le _ ⟨roundLaw_mem_unitAltPairs hM h𝓕 hp,
    roundLaw_compl_unitGrid M _, roundLaw_compl_unitGrid M _⟩).trans ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  gcongr <;> exact klDiv_roundLaw_le M _ _

/-- [INC-P013, Lemma `lem:J-order`], the first inequality: `J^(M)_a(x, c) ≤ J^(M')_a(x, c)` if `M`
divides `M'`. -/
lemma unitGridProgramme_le_of_dvd (hM : 1 ≤ M) {M' : ℕ} (hM' : 1 ≤ M') (hdvd : M ∣ M')
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (l μ x c : ℝ) :
    unitGridProgramme M 𝓕 l P P' μ x c ≤ unitGridProgramme M' 𝓕 l P P' μ x c := by
  have := isProbabilityMeasure_roundLaw M' (P : Measure ℝ)
  have := isProbabilityMeasure_roundLaw M' (P' : Measure ℝ)
  rw [unitGridProgramme_eq_iInf, unitGridProgramme_eq_iInf]
  refine le_iInf₂ fun p hp ↦ (iInf₂_le _ ⟨roundLaw_mem_unitAltPairs hM h𝓕 hp.1,
    roundLaw_compl_unitGrid M _, roundLaw_compl_unitGrid M _⟩).trans ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [← roundLaw_roundLaw hM' hdvd hP, ← roundLaw_roundLaw hM' hdvd hP']
  gcongr <;> exact klDiv_roundLaw_le M _ _

/-- The alternatives on the grid are alternatives on `[0, 1]`: `J^(M)_a(x, c)` is at least the
programme on `[0, 1]` of the rounded laws. -/
lemma unitProgramme_roundLaw_le (M : ℕ) (𝓕 : Set (ℝ → ℝ)) (P P' : ProbabilityMeasure ℝ)
    (l μ x c : ℝ) :
    unitProgramme 𝓕 l (roundLaw M P) (roundLaw M P') μ x c ≤
      unitGridProgramme M 𝓕 l P P' μ x c :=
  have := isProbabilityMeasure_roundLaw M (P : Measure ℝ)
  have := isProbabilityMeasure_roundLaw M (P' : Measure ℝ)
  unitProgramme_le_programme (fun _ ↦ mem_Icc_of_mem_unitGrid M) (roundLaw_compl_unitGrid M P)
    (roundLaw_compl_unitGrid M P') 𝓕 l μ x c

/-- [INC-P013, Lemma `lem:J-limit`] `J^(M)_a(x, c) → J_a(x, c)` as `M → ∞`. -/
lemma tendsto_unitGridProgramme (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) (l μ x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ ↦ unitGridProgramme M 𝓕 l P P' μ x c) atTop
      (𝓝 (unitProgramme 𝓕 l P P' μ x c)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Tendsto (fun M : ℕ ↦
        (((⟨roundLaw M P, isProbabilityMeasure_roundLaw M P⟩ : ProbabilityMeasure ℝ),
          (⟨roundLaw M P', isProbabilityMeasure_roundLaw M P'⟩ : ProbabilityMeasure ℝ), c, μ) :
          ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ)) atTop
        (𝓝[unitIntervalLaws ×ˢ unitIntervalLaws ×ˢ Set.Ici 0 ×ˢ Set.univ] (P, P', c, μ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_roundLaw hP).prodMk_nhds
        ((tendsto_roundLaw hP').prodMk_nhds tendsto_const_nhds), .of_forall fun M ↦
          ⟨roundLaw_mem_unitIntervalLaws M P, roundLaw_mem_unitIntervalLaws M P', hc, trivial⟩⟩
    filter_upwards [hlim.eventually (lowerSemicontinuousOn_unitProgramme h𝓕 l x (P, P', c, μ)
      ⟨hP, hP', hc, trivial⟩ b hb)] with M hM
    exact hM.trans_le (unitProgramme_roundLaw_le M 𝓕 P P' l μ x c)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (unitGridProgramme_le_unitProgramme hM h𝓕 P P' l μ x c).trans_lt hb

/-- [INC-P013, Lemma `lem:J-order`] The programme increases when the grid is refined, and is at most
the programme on `[0, 1]`. -/
theorem programme_order {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (_hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (_hμ : (P : Measure ℝ)[id] < μ) (_hμ1 : μ ≤ 1)
    {x c : ℝ} (_hx : 0 ≤ x) (_hc : 0 ≤ c) {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hdvd : M ∣ M') :
    unitGridProgramme M 𝓕 l P P' μ x c ≤ unitGridProgramme M' 𝓕 l P P' μ x c ∧
      unitGridProgramme M' 𝓕 l P P' μ x c ≤ unitProgramme 𝓕 l P P' μ x c :=
  ⟨unitGridProgramme_le_of_dvd hM hM' hdvd h𝓕 hP hP' l μ x c,
    unitGridProgramme_le_unitProgramme hM' h𝓕 P P' l μ x c⟩

/-- [INC-P013, Lemma `lem:J-limit`] The programme on the grid `S_M` tends to the programme on
`[0, 1]` as `M → ∞`. -/
theorem programme_limit {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (_hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (_hμ : (P : Measure ℝ)[id] < μ) (_hμ1 : μ ≤ 1)
    {x c : ℝ} (_hx : 0 ≤ x) (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ ↦ unitGridProgramme M 𝓕 l P P' μ x c) atTop
      (𝓝 (unitProgramme 𝓕 l P P' μ x c)) :=
  tendsto_unitGridProgramme h𝓕 hP hP' l μ x hc

/-! ### The constants -/

/-- [INC-P013, proof of Theorem `thm:main`(iii)] The constant on the grid is a finite infimum. -/
lemma nonempty_setOf_one_le_unitGridProgramme (hM : 1 ≤ M) (𝓕 : Set (ℝ → ℝ)) (l : ℝ)
    (hP : P ∈ unitIntervalLaws) (P' : ProbabilityMeasure ℝ) {μ : ℝ}
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) (c : ℝ) :
    {x : ℝ | 0 < x ∧ 1 ≤ unitGridProgramme M 𝓕 l P P' μ x c}.Nonempty := by
  obtain ⟨x, hx, h1⟩ := nonempty_setOf_one_le_unitProgramme 𝓕 l (roundLaw M P')
    (roundLaw_mem_unitIntervalLaws M P) ((integral_id_roundLaw hM hP).trans_lt hμ) hμ1 c
  exact ⟨x, hx, h1.trans (unitProgramme_roundLaw_le M 𝓕 P P' l μ x c)⟩

/-- [INC-P013, proof of Theorem `thm:main`(iii)] `𝒦^(M)_a` is the programme on the grid without
source data, at `x = 1`. -/
lemma unitGridKs_eq_unitGridProgramme (M : ℕ) (𝓕 : Set (ℝ → ℝ)) {l : ℝ} (hl : 0 ≤ l)
    (P P' : Measure ℝ) (μ : ℝ) : unitGridKs M P μ = unitGridProgramme M 𝓕 l P P' μ 1 0 := by
  rw [unitGridProgramme, programme_zero hl _ _ _ one_pos, ENNReal.ofReal_one, one_mul, unitGridKs]

/-- [INC-P013, Theorem `thm:main`(iii)] The constant on the grid decreases to `D_a(c)` along
multiples and tends to it as `M → ∞`; `𝒦^(M)_a` increases to `𝒦_inf(ν_a, μ⋆)`. -/
theorem grid_constant_limit {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    (∀ c : ℝ, 0 ≤ c →
      (∀ M M' : ℕ, 1 ≤ M → 1 ≤ M' → M ∣ M' →
        unitDriftConstant 𝓕 l P P' μ c ≤ unitGridDriftConstant M' 𝓕 l P P' μ c ∧
        unitGridDriftConstant M' 𝓕 l P P' μ c ≤ unitGridDriftConstant M 𝓕 l P P' μ c) ∧
      Tendsto (fun M : ℕ ↦ unitGridDriftConstant M 𝓕 l P P' μ c) atTop
        (𝓝 (unitDriftConstant 𝓕 l P P' μ c))) ∧
    (∀ M M' : ℕ, 1 ≤ M → 1 ≤ M' → M ∣ M' →
      unitGridKs M P μ ≤ unitGridKs M' P μ ∧ unitGridKs M' P μ ≤ K) ∧
    Tendsto (fun M : ℕ ↦ unitGridKs M P μ) atTop (𝓝 K) := by
  have hbdd : ∀ g : ℝ → ℝ≥0∞, BddBelow {x : ℝ | 0 < x ∧ 1 ≤ g x} := fun g ↦ ⟨0, fun _ h ↦ h.1.le⟩
  have hle : ∀ c : ℝ, ∀ M : ℕ, 1 ≤ M →
      unitDriftConstant 𝓕 l P P' μ c ≤ unitGridDriftConstant M 𝓕 l P P' μ c := fun c M hM ↦
    csInf_le_csInf (hbdd _) (nonempty_setOf_one_le_unitGridProgramme hM 𝓕 l hP P' hμ hμ1 c)
      fun x hx ↦ ⟨hx.1, hx.2.trans (unitGridProgramme_le_unitProgramme hM h𝓕 P P' l μ x c)⟩
  have hK' : K = unitProgramme 𝓕 l P P' μ 1 0 := by
    rw [unitProgramme_zero_right 𝓕 hl.le one_pos, ENNReal.ofReal_one, one_mul, hK]
  refine ⟨fun c hc ↦ ⟨fun M M' hM hM' hdvd ↦ ⟨hle c M' hM', ?_⟩, ?_⟩, fun M M' hM hM' hdvd ↦ ?_, ?_⟩
  · exact csInf_le_csInf (hbdd _) (nonempty_setOf_one_le_unitGridProgramme hM 𝓕 l hP P' hμ hμ1 c)
      fun x hx ↦ ⟨hx.1, hx.2.trans (unitGridProgramme_le_of_dvd hM hM' hdvd h𝓕 hP hP' l μ x c)⟩
  · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with M hM
      exact hb.trans_le (hle c M hM)
    · -- a level `x` between `D_a(c)` and `b` is eventually crossed
      obtain ⟨x, hx, hxb⟩ := exists_between hb
      have hx0 : 0 < x := (Real.sInf_nonneg fun y (hy : 0 < y ∧ _) ↦ hy.1.le).trans_lt hx
      filter_upwards [(tendsto_unitGridProgramme h𝓕 hP hP' l μ x hc).eventually_const_lt
        (one_lt_unitProgramme 𝓕 l P' hP hμ hμ1 hx)] with M hM
      exact (csInf_le (hbdd _) ⟨hx0, hM.le⟩).trans_lt hxb
  · simp only [unitGridKs_eq_unitGridProgramme _ 𝓕 hl.le (P : Measure ℝ) P', hK']
    exact ⟨unitGridProgramme_le_of_dvd hM hM' hdvd h𝓕 hP hP' l μ 1 0,
      unitGridProgramme_le_unitProgramme hM' h𝓕 P P' l μ 1 0⟩
  · simp only [unitGridKs_eq_unitGridProgramme _ 𝓕 hl.le (P : Measure ℝ) P', hK']
    exact tendsto_unitGridProgramme h𝓕 hP hP' l μ 1 le_rfl

end Incognita.P013
