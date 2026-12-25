/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PriorData
public import Incognita.TransferBandits.UnitRelations
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Source strategies on any finite set of stacks, and learners that may depend on the horizon

The objects of [INC-P016, def:model, def:class and ass:pair] (paper `P016-value-of-source-data`).
The source stacks are indexed by a finite type `ι`: `ι = α` for one source, `ι = α × Fin m` for `m`
sources. A source strategy is a sequence `ρ T : SourceSpace ι → ι → ℕ` of size maps, which are size
rules (`IsSizeRule` of [INC-P003]) or only measurable. The learner may depend on the horizon: it is
a sequence `π T : PriorDataAlgorithm (Source ι) α`.

## Main definitions

* `sourceGame ν' ρ ν π T`: the law of (source data, online history) at horizon `T`.
* `IsConsistentUnder I ρ π`: the class `𝒞(I, N')`; `IsConsistentOnAllSizes I π`: the class
  `𝒞_det(I)`.
* `SourceAssumption I ν' ρ π`: Assumption `ass:pair`.
* `HasTightRatio ν' ρ j`: the sequence `(N'_j(T) / log T)_{T ≥ 2}` is tight.

## Main statements

* `sourceGame_toPriorData`, `isConsistentUnder_constSize_iff` (known cases): the law of the game of
  [INC-P003] and the class `IsConsistentOnSizes` of [INC-P013].
* `isConsistentOnAllSizes_meanBand_iff` (known case): the class `𝒞^det_L` of [INC-P010].
* `IsConsistentOnAllSizes.sourceAssumption`: deterministic sizes satisfy case (A).
* `hasTightRatio_constSize_zero` (witness).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal Topology

namespace Incognita.TransferBandits

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]

/-! ### The game -/

/-- The law of (source data, online history) at horizon `T` [INC-P016, def:model], for the source
laws `ν'`, the source strategy `ρ`, the target laws `ν` and the learner `π`, which may depend on
`T`. -/
noncomputable def sourceGame (ν' : Kernel ι ℝ) (ρ : ℕ → SourceSpace ι → ι → ℕ) (ν : Kernel α ℝ)
    (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ) :
    Measure (Source ι × (Fin T → α × ℝ)) :=
  priorGame (sourceLaw ν' (ρ T)) ν (π T) T

/-- Known case: with one stack per arm and a learner that does not depend on the horizon, the law of
the game is that of [INC-P003]. -/
lemma sourceGame_toPriorData (ν' ν : Kernel α ℝ) (ρ : ℕ → SourceSpace α → α → ℕ)
    (π : TransferAlgorithm α) (T : ℕ) :
    sourceGame ν' ρ ν (fun _ ↦ π.toPriorData) T = gameMeasure ν' (ρ T) ν π T :=
  priorGame_toPriorData ν' ν (ρ T) π T

/-! ### Consistent learners -/

/-- The class `𝒞(I, N')` of the learners **consistent under the strategy** `ρ`, on a set `I` of
instances [INC-P016, def:class]: for every `(ν, ν') ∈ I`, every arm `k` with `μ_k < μ⋆` and every
`c > 0`, `E[N_k(T)] / T ^ c → 0` when the sizes are `ρ T`. -/
def IsConsistentUnder (I : Set (Kernel α ℝ × Kernel ι ℝ)) (ρ : ℕ → SourceSpace ι → ι → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source ι) α) : Prop :=
  ∀ (ν : Kernel α ℝ) (ν' : Kernel ι ℝ), (ν, ν') ∈ I →
    ∀ k, (ν k)[id] < bestMean ν → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame ν' ρ ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0)

/-- The class `𝒞_det(I)` of the learners consistent under **every deterministic strategy**
[INC-P016, def:class]: the class `𝒞^det_L` of [INC-P010, def:classes] for any `I`, any stacks and
learners that depend on `T` (`isConsistentOnAllSizes_meanBand_iff`). -/
def IsConsistentOnAllSizes (I : Set (Kernel α ℝ × Kernel ι ℝ))
    (π : ℕ → PriorDataAlgorithm (Source ι) α) : Prop :=
  ∀ n : ℕ → ι → ℕ, IsConsistentUnder I (fun T ↦ constSize (n T)) π

/-- Known case: with one stack per arm, deterministic sizes and a learner that does not depend on
the horizon, this is the class `Cons(N')` of [INC-P013]. -/
lemma isConsistentUnder_constSize_iff (I : Set (Kernel α ℝ × Kernel α ℝ)) (n : ℕ → α → ℕ)
    (π : TransferAlgorithm α) :
    IsConsistentUnder I (fun T ↦ constSize (n T)) (fun _ ↦ π.toPriorData) ↔
      IsConsistentOnSizes I n π := by
  simp only [IsConsistentUnder, IsConsistentOnSizes, sourceGame_toPriorData]

/-- Known case: on the band `𝒫_L` of [INC-P003], with one stack per arm and a learner that does not
depend on the horizon, `𝒞_det(I)` is the class `𝒞^det_L` of [INC-P010, def:classes]. -/
lemma isConsistentOnAllSizes_meanBand_iff [Finite α] (L : α → ℝ) (π : TransferAlgorithm α) :
    IsConsistentOnAllSizes (meanBand L) (fun _ ↦ π.toPriorData) ↔
      IsConsistentAgainst L deterministicStrategies π := by
  simp only [IsConsistentOnAllSizes, isConsistentUnder_constSize_iff,
    ← isConsistentAgainst_iff_isConsistentOnSizes]
  exact ⟨fun h ν ν' hνν' ρ ⟨n, hn⟩ ↦ h n ν ν' hνν' ρ hn,
    fun h n ↦ h.mono (by rintro _ rfl; exact ⟨n, rfl⟩)⟩

/-- **Assumption on the strategy and the learner** [INC-P016, ass:pair], for the class `I` and the
source laws `ν'` at hand. (A): every `ρ T` is a size rule and the learner is in `𝒞(I, N')`. (B): the
sizes are measurable, the learner is in `𝒞_det(I)`, and `log (1 + max_j N'_j(T)) / log T → 0` in
probability. -/
def SourceAssumption [Fintype ι] (I : Set (Kernel α ℝ × Kernel ι ℝ)) (ν' : Kernel ι ℝ)
    (ρ : ℕ → SourceSpace ι → ι → ℕ) (π : ℕ → PriorDataAlgorithm (Source ι) α) : Prop :=
  (IsSourceStrategy ρ ∧ IsConsistentUnder I ρ π) ∨
    ((∀ T, Measurable (ρ T)) ∧ IsConsistentOnAllSizes I π ∧
      TendstoInMeasure (sourceMeasure ν')
        (fun (T : ℕ) ω ↦ Real.log (1 + (Finset.univ.sup (ρ T ω) : ℕ)) / Real.log T) atTop
        (fun _ ↦ 0))

/-- Known case: a learner of `𝒞_det(I)` satisfies the assumption (case (A)) with any deterministic
sizes. -/
lemma IsConsistentOnAllSizes.sourceAssumption [Fintype ι] {I : Set (Kernel α ℝ × Kernel ι ℝ)}
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : IsConsistentOnAllSizes I π)
    (ν' : Kernel ι ℝ) (n : ℕ → ι → ℕ) :
    SourceAssumption I ν' (fun T ↦ constSize (n T)) π :=
  Or.inl ⟨fun T ↦ isSizeRule_constSize (n T), hπ n⟩

/-! ### Tight ratios -/

/-- The sequence of the laws of `N'_j(T) / log T`, `T ≥ 2`, is **tight** [INC-P016, thm:main (iii)
and thm:several]. -/
def HasTightRatio (ν' : Kernel ι ℝ) (ρ : ℕ → SourceSpace ι → ι → ℕ) (j : ι) : Prop :=
  IsTightMeasureSet ((fun T : ℕ ↦ (sourceMeasure ν').map fun ω ↦ (ρ T ω j : ℝ) / Real.log T) ''
    Set.Ici 2)

/-- Witness: without source samples the ratios are tight. -/
lemma hasTightRatio_constSize_zero (ν' : Kernel ι ℝ) [IsMarkovKernel ν'] (j : ι) :
    HasTightRatio ν' (fun _ ↦ constSize 0) j := by
  refine IsTightMeasureSet.subset (isTightMeasureSet_singleton (μ := Measure.dirac (0 : ℝ))) ?_
  rintro _ ⟨T, -, rfl⟩
  simp [constSize]

end Incognita.TransferBandits
