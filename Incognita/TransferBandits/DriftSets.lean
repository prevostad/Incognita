/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Checks

/-! # The four drift sets and consistency on a set of pairs

The objects of [INC-P008, Definitions `def:drift` and `def:class`] (paper
`P008-transfer-lower-bound`, extending the setting of [INC-P003] to the four one- and two-sided
mean-drift conditions and consistency on an arbitrary set of pairs).

## Main definitions

* `strictMeanBand L`: the two-sided strict drift set `𝒫^<_L` (`|μ_k - μ'_k| < L_k`), built from
  `TwoSidedDriftBound` of [INC-P003].
* `oneSidedMeanBand L`: the one-sided closed drift set `𝒫^+_L` (`μ_k - μ'_k ≤ L_k`).
* `strictOneSidedMeanBand L`: the one-sided strict drift set `𝒫^{+,<}_L` (`μ_k - μ'_k < L_k`),
  built from `DriftBound` of [INC-P003].
* `IsConsistentOn I π`: the consistency class `𝒞(ℐ)` of transfer learners on an arbitrary set of
  pairs `ℐ`. On `meanBand L` (`𝒫_L` of [INC-P003]), it is definitionally equal to `IsConsistent L`.

## Main statements

Witnesses, known cases and exclusions for each definition (`mem_*_self`, `mem_*_const_dirac_iff`,
`not_mem_*_dirac_one_zero`, `isConsistentOn_meanBand_iff`, `not_isConsistentOn_constArm`), and the
inclusions `meanBand_subset_oneSidedMeanBand`, `strictOneSidedMeanBand_subset_oneSidedMeanBand`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α]

/-! ### The drift sets -/

/-- The two-sided strict drift set `𝒫^<_L` [INC-P008, Definition `def:drift`]: the pairs `(ν, ν')`
of instances of `𝒫^K` with `|μ_k - μ'_k| < L_k` for every arm `k`. -/
def strictMeanBand (L : α → ℝ) : Set (Kernel α ℝ × Kernel α ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ TwoSidedDriftBound L p.1 p.2}

/-- The one-sided closed drift set `𝒫^+_L` [INC-P008, Definition `def:drift`]: the pairs `(ν, ν')`
of instances of `𝒫^K` with `μ_k - μ'_k ≤ L_k` for every arm `k`. -/
def oneSidedMeanBand (L : α → ℝ) : Set (Kernel α ℝ × Kernel α ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ ∀ a, (p.1 a)[id] - (p.2 a)[id] ≤ L a}

/-- The one-sided strict drift set `𝒫^{+,<}_L` [INC-P008, Definition `def:drift`]: the pairs
`(ν, ν')` of instances of `𝒫^K` with `μ_k - μ'_k < L_k` for every arm `k`. -/
def strictOneSidedMeanBand (L : α → ℝ) : Set (Kernel α ℝ × Kernel α ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ DriftBound L p.1 p.2}

/-! ### Consistency on a set of pairs -/

/-- The consistency class `𝒞(ℐ)` on a set of transfer instances `ℐ`
[INC-P008, Definition `def:class`]: for every pair `(ν, ν') ∈ ℐ`, every source strategy `ρ`, every
suboptimal arm `a` of `ν` and every `c > 0`, `E[N_a(T)] / T ^ c → 0` as `T → ∞`. -/
def IsConsistentOn (I : Set (Kernel α ℝ × Kernel α ℝ)) (π : TransferAlgorithm α) : Prop :=
  ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ I →
    ∀ ρ : ℕ → SourceSpace α → α → ℕ, IsSourceStrategy ρ →
      ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
        Tendsto (fun T : ℕ ↦
            (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
          atTop (𝓝 0)

/-! ### Checks of the definitions -/

/-- Witness: a pair `(ν, ν)` of `𝒫^K` belongs to `𝒫^<_L` for every positive `L`. -/
lemma mem_strictMeanBand_self {L : α → ℝ} (hL : ∀ a, 0 < L a) {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) : (ν, ν) ∈ strictMeanBand L :=
  ⟨hν, hν, twoSidedDriftBound_self hL ν⟩

/-- Known case: for Dirac masses on `[0, 1]`, membership in `𝒫^<_L` compares the atoms. -/
lemma mem_strictMeanBand_const_dirac_iff {L : α → ℝ} {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) :
    (Kernel.const α (Measure.dirac x), Kernel.const α (Measure.dirac y)) ∈ strictMeanBand L ↔
      ∀ a, |x - y| < L a := by
  simp [strictMeanBand, const_dirac_mem_unitBandits hx, const_dirac_mem_unitBandits hy,
    twoSidedDriftBound_const_dirac_iff]

/-- Exclusion: the pair `(δ_1, δ_0)` is not in `𝒫^<_L` when `L a ≤ 1` for some arm `a`. -/
lemma not_mem_strictMeanBand_dirac_one_zero {L : α → ℝ} {a : α} (hL : L a ≤ 1) :
    (Kernel.const α (Measure.dirac (1 : ℝ)), Kernel.const α (Measure.dirac (0 : ℝ))) ∉
      strictMeanBand L := by
  rintro ⟨-, -, h⟩
  have ha := h a
  simp only [Kernel.const_apply, integral_dirac, id_eq, sub_zero, abs_one] at ha
  linarith

/-- Witness: a pair `(ν, ν)` of `𝒫^K` belongs to `𝒫^+_L` for every nonnegative `L`. -/
lemma mem_oneSidedMeanBand_self {L : α → ℝ} (hL : ∀ a, 0 ≤ L a) {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) : (ν, ν) ∈ oneSidedMeanBand L :=
  ⟨hν, hν, fun a ↦ by simpa using hL a⟩

/-- Known case: for Dirac masses on `[0, 1]`, membership in `𝒫^+_L` compares the atoms
one-sidedly. -/
lemma mem_oneSidedMeanBand_const_dirac_iff {L : α → ℝ} {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) :
    (Kernel.const α (Measure.dirac x), Kernel.const α (Measure.dirac y)) ∈ oneSidedMeanBand L ↔
      ∀ a, x - y ≤ L a := by
  simp [oneSidedMeanBand, const_dirac_mem_unitBandits hx, const_dirac_mem_unitBandits hy]

/-- Exclusion: the pair `(δ_1, δ_0)` is not in `𝒫^+_L` when `L a < 1` for some arm `a`. -/
lemma not_mem_oneSidedMeanBand_dirac_one_zero {L : α → ℝ} {a : α} (hL : L a < 1) :
    (Kernel.const α (Measure.dirac (1 : ℝ)), Kernel.const α (Measure.dirac (0 : ℝ))) ∉
      oneSidedMeanBand L := by
  rintro ⟨-, -, h⟩
  have ha := h a
  simp only [Kernel.const_apply, integral_dirac, id_eq, sub_zero] at ha
  linarith

/-- Witness: a pair `(ν, ν)` of `𝒫^K` belongs to `𝒫^{+,<}_L` for every positive `L`. -/
lemma mem_strictOneSidedMeanBand_self {L : α → ℝ} (hL : ∀ a, 0 < L a) {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) : (ν, ν) ∈ strictOneSidedMeanBand L :=
  ⟨hν, hν, driftBound_self hL ν⟩

/-- Known case: for Dirac masses on `[0, 1]`, membership in `𝒫^{+,<}_L` compares the atoms
strictly and one-sidedly. -/
lemma mem_strictOneSidedMeanBand_const_dirac_iff {L : α → ℝ} {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) :
    (Kernel.const α (Measure.dirac x), Kernel.const α (Measure.dirac y)) ∈
        strictOneSidedMeanBand L ↔
      ∀ a, x - y < L a := by
  simp [strictOneSidedMeanBand, const_dirac_mem_unitBandits hx, const_dirac_mem_unitBandits hy,
    driftBound_const_dirac_iff]

/-- Exclusion: the pair `(δ_1, δ_0)` is not in `𝒫^{+,<}_L` when `L a ≤ 1` for some arm `a`. -/
lemma not_mem_strictOneSidedMeanBand_dirac_one_zero {L : α → ℝ} {a : α} (hL : L a ≤ 1) :
    (Kernel.const α (Measure.dirac (1 : ℝ)), Kernel.const α (Measure.dirac (0 : ℝ))) ∉
      strictOneSidedMeanBand L := by
  rintro ⟨-, -, h⟩
  have ha := h a
  simp only [Kernel.const_apply, integral_dirac, id_eq, sub_zero] at ha
  linarith

/-- Known case: `𝒫_L ⊆ 𝒫^+_L`, relating `oneSidedMeanBand` to `meanBand` of [INC-P003]. -/
lemma meanBand_subset_oneSidedMeanBand (L : α → ℝ) : meanBand L ⊆ oneSidedMeanBand L :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun a ↦ (le_abs_self _).trans (hp.2.2 a)⟩

/-- Known case: `𝒫^{+,<}_L ⊆ 𝒫^+_L`. -/
lemma strictOneSidedMeanBand_subset_oneSidedMeanBand (L : α → ℝ) :
    strictOneSidedMeanBand L ⊆ oneSidedMeanBand L :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun a ↦ (hp.2.2 a).le⟩

/-- Known case: on `𝒫_L = meanBand L`, `IsConsistentOn` agrees definitionally with `IsConsistent`
of [INC-P003]. -/
lemma isConsistentOn_meanBand_iff (L : α → ℝ) (π : TransferAlgorithm α) :
    IsConsistentOn (meanBand L) π ↔ IsConsistent L π :=
  Iff.rfl

/-- Exclusion: the learner `constArm a` is not in `𝒞(ℐ)` whenever `ℐ` contains a pair of Markov
kernels for which `a` is suboptimal. -/
lemma not_isConsistentOn_constArm [MeasurableSingletonClass α]
    {I : Set (Kernel α ℝ × Kernel α ℝ)} {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν']
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : ∃ b, (ν a)[id] < (ν b)[id]) :
    ¬ IsConsistentOn I (TransferAlgorithm.constArm a) := by
  intro h
  have ht := h ν ν' hνν' (fun _ ↦ constSize 0) (fun _ ↦ isSizeRule_constSize 0) a ha 1 one_pos
  simp only [integral_onlineCount_constArm, Real.rpow_one] at ht
  have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ) / T) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun T hT ↦
      (div_self (Nat.cast_ne_zero.mpr hT)).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 ht)

end Incognita.TransferBandits
