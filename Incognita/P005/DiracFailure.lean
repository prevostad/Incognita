/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.RelationsKurtosis

/-! # P005, after `prop:regularity`: lower semicontinuity of `𝒦` fails at a Dirac mass

Proof of the frozen statement `Incognita.Statements.P005.kinf_lsc_fails_dirac` ([INC-P005,
Proposition `prop:regularity`, the paragraph "Failure at Dirac masses"]), from
`Relations.liminf_dInf_kurtosisLaws_lt_dirac` (`Incognita.StochasticBandits.RelationsKurtosis`),
which is the statement for `𝒦` and the laws `𝒩(0, (n + 1)⁻²)`, `n ≥ 0`. The index is shifted by one,
and the values of `𝒦^≥` are those of `𝒦` (`kinf_eq_kinf_ge`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, Proposition `prop:regularity`, the paragraph "Failure at Dirac masses" that follows
it] Let `κ ≥ 3` and `P_n = 𝒩(0, n⁻²)`, `n ≥ 1`. Then every `P_n` is in `𝓗_κ`, has mean `0`, and
`𝒦(P_n, 0) = 𝒦^≥(P_n, 0) = 0`; `P_n → δ_0` weakly; and `𝒦(δ_0, 0) = 𝒦^≥(δ_0, 0) = 𝒦_∞(κ) > 0`. So
`liminf_n 𝒦(P_n, 0) < 𝒦(δ_0, 0)`. -/
theorem kinf_lsc_fails_dirac {κ : ℝ} (hκ : 3 ≤ κ)
    {P : ℕ → MeasureTheory.ProbabilityMeasure ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → (P n : MeasureTheory.Measure ℝ) =
      ProbabilityTheory.gaussianReal 0 ((n : NNReal) ^ 2)⁻¹) :
    (∀ n : ℕ, 1 ≤ n →
        (P n : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧
        ∫ x, id x ∂(P n : MeasureTheory.Measure ℝ) = 0 ∧
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (P n : MeasureTheory.Measure ℝ) 0 = 0 ∧
        ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ 0 ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv (P n : MeasureTheory.Measure ℝ) Q = 0) ∧
      Filter.Tendsto P Filter.atTop
        (nhds (⟨MeasureTheory.Measure.dirac 0, inferInstance⟩ :
          MeasureTheory.ProbabilityMeasure ℝ)) ∧
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (MeasureTheory.Measure.dirac 0) 0 =
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ∧
      ⨅ Q ∈ {Q | Q ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧ 0 ≤ ∫ x, id x ∂Q},
          InformationTheory.klDiv (MeasureTheory.Measure.dirac (0 : ℝ)) Q =
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ∧
      0 < Incognita.StochasticBandits.kurtKinfInfty κ ∧
      Filter.liminf (fun n ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (P n : MeasureTheory.Measure ℝ) 0) Filter.atTop <
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          (MeasureTheory.Measure.dirac 0) 0 := by
  have hκ1 : 1 < κ := by linarith
  have hshift (n : ℕ) :
      (P (n + 1) : Measure ℝ) = gaussianReal 0 (((n : ℝ≥0) + 1) ^ 2)⁻¹ := by
    rw [hP (n + 1) n.succ_pos, Nat.cast_add_one]
  obtain ⟨hmem, hlim, hdirac, hlt⟩ :=
    Relations.liminf_dInf_kurtosisLaws_lt_dirac hκ (P := fun n ↦ P (n + 1)) hshift
  refine ⟨fun n hn ↦ ?_, (tendsto_add_atTop_iff_nat 1).1 hlim, hdirac, ?_,
    kurtKinfInfty_pos hκ1, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨h1, h2, h3⟩ := hmem m
    exact ⟨h1, h2, h3, ((kinf_eq_kinf_ge hκ1 _).1 0).symm.trans h3⟩
  · exact ((kinf_eq_kinf_ge hκ1 _).1 0).symm.trans hdirac
  · rwa [← liminf_nat_add _ 1]

end Incognita.P005
