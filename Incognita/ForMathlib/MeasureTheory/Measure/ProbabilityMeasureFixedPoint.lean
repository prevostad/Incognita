/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Analysis.MarkovKakutani
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic

/-! # Fixed points of commuting maps of a weakly compact convex set of probability measures

The Markov–Kakutani theorem `IsCompact.exists_forall_eq_of_commute` for a set of probability
measures, compact for the weak topology and stable by mixtures. The probability measures are
embedded in the topological vector space `(Ω →ᵇ ℝ) → ℝ` by their integrals. The maps are maps of
measures, and their continuity is asked along sequences, against the bounded continuous functions.

## Main statements

* `MeasureTheory.ProbabilityMeasure.exists_forall_map_eq_of_commute`.
-/

@[expose] public section

open Filter Set Topology

open scoped BoundedContinuousFunction ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- **Markov–Kakutani theorem for probability measures.** Let `M` be a nonempty set of probability
measures, compact for the weak topology and stable by mixtures. Maps `A i` of `M` to itself that are
weakly continuous along sequences, respect the mixtures and commute have a common fixed point
in `M`. -/
theorem exists_forall_map_eq_of_commute [TopologicalSpace.PseudoMetrizableSpace Ω]
    [TopologicalSpace.SeparableSpace Ω] [BorelSpace Ω]
    {M : Set (ProbabilityMeasure Ω)} (hM : IsCompact M) (hne : M.Nonempty)
    (hconv : ∀ P ∈ M, ∀ P' ∈ M, ∀ l ∈ Icc (0 : ℝ) 1, ∃ P'' ∈ M, (P'' : Measure Ω) =
      ENNReal.ofReal l • (P : Measure Ω) + ENNReal.ofReal (1 - l) • (P' : Measure Ω))
    {ι : Type*} (A : ι → Measure Ω → Measure Ω)
    (hA : ∀ i, ∀ P ∈ M, ∃ P' ∈ M, (P' : Measure Ω) = A i P)
    (hcont : ∀ i (Ps : ℕ → ProbabilityMeasure Ω), (∀ n, Ps n ∈ M) → ∀ P ∈ M,
      Tendsto Ps atTop (𝓝 P) → ∀ φ : Ω →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(A i (Ps n))) atTop (𝓝 (∫ ω, φ ω ∂(A i P))))
    (haff : ∀ i, ∀ P ∈ M, ∀ P' ∈ M, ∀ l ∈ Icc (0 : ℝ) 1,
      A i (ENNReal.ofReal l • (P : Measure Ω) + ENNReal.ofReal (1 - l) • (P' : Measure Ω)) =
        ENNReal.ofReal l • A i P + ENNReal.ofReal (1 - l) • A i P')
    (hcomm : ∀ i j, ∀ P ∈ M, A i (A j P) = A j (A i P)) :
    ∃ P ∈ M, ∀ i, A i P = P := by
  classical
  -- the maps on the probability measures, and the embedding
  have hB : ∀ i (P : ProbabilityMeasure Ω), ∃ P' : ProbabilityMeasure Ω,
      P ∈ M → P' ∈ M ∧ (P' : Measure Ω) = A i P := fun i P ↦ by
    by_cases hP : P ∈ M
    · obtain ⟨P', h⟩ := hA i P hP
      exact ⟨P', fun _ ↦ h⟩
    · exact ⟨P, fun h ↦ absurd h hP⟩
  choose B hB using hB
  let emb : ProbabilityMeasure Ω → ((Ω →ᵇ ℝ) → ℝ) := fun P φ ↦ ∫ ω, φ ω ∂(P : Measure Ω)
  have hind : IsInducing emb := isInducing_integral_boundedContinuousFunction
  have hinj : Function.Injective emb := hind.injective
  let A' : ι → ((Ω →ᵇ ℝ) → ℝ) → ((Ω →ᵇ ℝ) → ℝ) := fun i ↦ Function.extend emb (emb ∘ B i) id
  have hA' : ∀ i P, A' i (emb P) = emb (B i P) := fun i P ↦ hinj.extend_apply _ _ P
  have hint : ∀ (P P' : ProbabilityMeasure Ω) {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → ∀ φ : Ω →ᵇ ℝ,
      ∫ ω, φ ω ∂(ENNReal.ofReal l • (P : Measure Ω) + ENNReal.ofReal (1 - l) • (P' : Measure Ω)) =
        l * ∫ ω, φ ω ∂(P : Measure Ω) + (1 - l) * ∫ ω, φ ω ∂(P' : Measure Ω) := by
    intro P P' l hl φ
    rw [integral_add_measure ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal hl.1, ENNReal.toReal_ofReal (sub_nonneg.2 hl.2),
      smul_eq_mul, smul_eq_mul]
  have hmix : ∀ P ∈ M, ∀ P' ∈ M, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∃ P'' ∈ M,
      a • emb P + b • emb P' = emb P'' ∧
        ∀ i, emb (B i P'') = a • emb (B i P) + b • emb (B i P') := by
    intro P hP P' hP' a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hl : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain ⟨P'', hP'', h⟩ := hconv P hP P' hP' a hl
    refine ⟨P'', hP'', funext fun φ ↦ ?_, fun i ↦ funext fun φ ↦ ?_⟩
    · simp only [emb, h, hint P P' hl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [emb, (hB i P'' hP'').2, h, haff i P hP P' hP' a hl, ← (hB i P hP).2,
        ← (hB i P' hP').2, hint _ _ hl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  suffices h : ∃ x ∈ emb '' M, ∀ i, A' i x = x by
    obtain ⟨_, ⟨P, hP, rfl⟩, hfix⟩ := h
    refine ⟨P, hP, fun i ↦ ?_⟩
    rw [← (hB i P hP).2, hinj ((hA' i P).symm.trans (hfix i))]
  refine (hM.image hind.continuous).exists_forall_eq_of_commute ?_ (hne.image emb) ?_
    (fun i ↦ ?_) ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ a b ha hb hab
    obtain ⟨P'', hP'', h, -⟩ := hmix P hP P' hP' a b ha hb hab
    exact ⟨P'', hP'', h.symm⟩
  · rintro i _ ⟨P, hP, rfl⟩
    exact ⟨B i P, (hB i P hP).1, (hA' i P).symm⟩
  · refine hind.continuousOn_image_iff.2 (continuousOn_iff_continuous_domRestrict.2
      (continuous_iff_seqContinuous.2 fun Ps P hPs ↦ tendsto_pi_nhds.2 fun φ ↦ ?_))
    have h := hcont i (fun n ↦ Ps n) (fun n ↦ (Ps n).property) P P.property
      ((continuous_subtypeVal.tendsto P).comp hPs) φ
    simp only [← (hB i _ (Subtype.coe_prop _)).2] at h
    simpa only [Function.comp_def, domRestrict_apply, hA'] using h
  · rintro i _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ a b ha hb hab
    obtain ⟨P'', hP'', h, h'⟩ := hmix P hP P' hP' a b ha hb hab
    rw [h, hA', hA', hA', h']
  · rintro i j _ ⟨P, hP, rfl⟩
    rw [hA', hA', hA', hA']
    congr 1
    refine toMeasure_injective ?_
    rw [(hB i _ (hB j P hP).1).2, (hB j _ (hB i P hP).1).2, (hB j P hP).2, (hB i P hP).2,
      hcomm i j P hP]

end MeasureTheory.ProbabilityMeasure
