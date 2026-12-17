/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.NormalisedClass
public import Incognita.P008.ChangeOfMeasure

/-! # P005, `lem:tail`: mass far away is expensive

Proof of the frozen statement `Incognita.Statements.P005.normalisedKinf_tail` ([INC-P005, Lemma
`lem:tail`]), following the paper's proof: data processing on the partition `{A, Aᶜ}`
(LMLExplore's `klBer_measureReal_le_klDiv`, applied to `Aᶜ`) and the folklore bound
`kl(1 - a, 1 - b) ≥ a log (1/b) - log 2` in `EReal` ([INC-P008, Lemma `lem:kl`],
`Incognita.P008.kl_ber_lower_bound`), then Markov's inequality with `∫ y⁴ dQ < 4 κ²`
(`lem:G`(a), `normalised_moments`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, proof of Lemma `lem:tail`] For a law `R`, a Borel set `A` and `Q ∈ 𝒢`, in `EReal`,
`R(A) log (1 / sup_{Q' ∈ 𝒢} Q'(A)) - log 2 ≤ KL(R, Q)`: `KL(R, Q) ≥ kl(R(Aᶜ), Q(Aᶜ))
≥ R(A) log (1/Q(A)) - log 2`, and `Q(A) ≤ sup_{Q' ∈ 𝒢} Q'(A)`. -/
lemma tail_le_klDiv {κ : ℝ} {R : Measure ℝ} [IsProbabilityMeasure R] {A : Set ℝ}
    (hA : MeasurableSet A) {Q : Measure ℝ} (hQ : Q ∈ normalisedKurtosisLaws κ) :
    ((R A : ℝ≥0∞) : EReal) * -ENNReal.log (⨆ Q ∈ normalisedKurtosisLaws κ, Q A) -
      ((Real.log 2 : ℝ) : EReal) ≤ ((klDiv R Q : ℝ≥0∞) : EReal) := by
  have := hQ.1
  have hp : R.real Aᶜ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hq : Q.real Aᶜ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h := Incognita.P008.kl_ber_lower_bound hp hq
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA, sub_sub_cancel, sub_sub_cancel,
    ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _),
    ENNReal.log_inv, ← probReal_compl_eq_one_sub hA, ← probReal_compl_eq_one_sub hA] at h
  refine le_trans ?_ (h.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (LMLExplore.klBer_measureReal_le_klDiv hA.compl)))
  refine EReal.sub_le_sub (mul_le_mul_of_nonneg_left ?_ (EReal.coe_ennreal_nonneg _)) le_rfl
  exact EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (le_iSup₂ (f := fun Q _ ↦ Q A) Q hQ))

/-- [INC-P005, Lemma `lem:tail`] Let `κ > 1`. For every law `R` and every Borel set `A`,
`𝒦_𝒢(R) ≥ R(A) log (1 / sup_{Q ∈ 𝒢} Q(A)) - log 2` (`tail_le_klDiv`, then the infimum over
`Q ∈ 𝒢`, through `EReal.toENNReal` when the left side is positive), and
`sup_{Q ∈ 𝒢} Q([-M, M]ᶜ) ≤ 4 κ² / M⁴` for `M > 0` (Markov's inequality for `y⁴`, with
`∫ y⁴ dQ < 4 κ²` by `lem:G`(a)). -/
theorem normalisedKinf_tail {κ : ℝ} (hκ : 1 < κ) :
    (∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
      ∀ A : Set ℝ, MeasurableSet A →
        ((R A : ENNReal) : EReal) * -ENNReal.log
            (⨆ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, Q A) -
            ((Real.log 2 : ℝ) : EReal) ≤
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal)) ∧
      ∀ M : ℝ, 0 < M →
        ⨆ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, Q (Set.Icc (-M) M)ᶜ ≤
          ENNReal.ofReal (4 * κ ^ 2 / M ^ 4) := by
  refine ⟨fun R hR A hA ↦ ?_, fun M hM ↦ iSup₂_le fun Q hQ ↦ ?_⟩
  · rcases le_or_gt (((R A : ℝ≥0∞) : EReal) * -ENNReal.log
        (⨆ Q ∈ normalisedKurtosisLaws κ, Q A) - ((Real.log 2 : ℝ) : EReal)) 0 with h | h
    · exact h.trans (EReal.coe_ennreal_nonneg _)
    rw [← EReal.coe_toENNReal h.le]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun Q hQ ↦ ?_)
    rw [← EReal.toENNReal_coe (x := klDiv R Q)]
    exact EReal.toENNReal_le_toENNReal (tail_le_klDiv hA hQ)
  · have := hQ.1
    obtain ⟨-, -, h4le, h4lt, -⟩ := (normalised_moments hκ).2 Q hQ
    have hsub : (Set.Icc (-M) M)ᶜ ⊆ {x | M ^ 4 ≤ x ^ 4} := by
      intro x hx
      have hMx : M ≤ |x| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      calc M ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hM.le hMx 4
        _ = x ^ 4 := Even.pow_abs (by decide) x
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun x ↦ x ^ 4)
      (.of_forall fun x ↦ by positivity) hQ.2.1 (M ^ 4)
    calc Q (Set.Icc (-M) M)ᶜ ≤ Q {x | M ^ 4 ≤ x ^ 4} := measure_mono hsub
      _ = ENNReal.ofReal (Q.real {x | M ^ 4 ≤ x ^ 4}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (4 * κ ^ 2 / M ^ 4) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity)]
        linarith

end Incognita.P005
