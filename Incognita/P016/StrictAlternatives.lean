/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.StrictAlternatives

/-! # P016, lem:perturb: strict alternatives for the closed class

Proof of `Incognita.Statements.P016.strict_alternatives` [INC-P016, Lemma `lem:perturb`], following
the paper: the laws `(1 - s) Q + s δ_1` and `(1 - s) Q' + s δ_1`, with `1 - s = e^{-η}`, so that the
cost `log (1/(1 - s))` is exactly `η`. The mixtures are described by `P013.mix_dirac_one` (with the
weight `0` on its second law).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- The mixture `e^{-η} Q + (1 - e^{-η}) δ_1` is a law on `[0, 1]`; its integrals are the mixtures
of the integrals, and it raises a divergence `KL(R, Q)` by at most `η`. -/
lemma exists_mix_dirac_one {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) {η : ℝ}
    (hη : 0 < η) :
    ∃ Qt ∈ unitIntervalLaws,
      (∀ f ∈ unitTvClass, ∫ x, f x ∂(Qt : Measure ℝ) =
        Real.exp (-η) * ∫ x, f x ∂(Q : Measure ℝ) + (1 - Real.exp (-η)) * f 1) ∧
      ∀ R : ProbabilityMeasure ℝ,
        klDiv (R : Measure ℝ) Qt ≤ klDiv (R : Measure ℝ) Q + ENNReal.ofReal η := by
  have hs : 0 ≤ 1 - Real.exp (-η) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨S, hS⟩ : ∃ S : Measure ℝ, S = ENNReal.ofReal (Real.exp (-η)) • (Q : Measure ℝ) +
      ENNReal.ofReal 0 • (Q : Measure ℝ) +
      ENNReal.ofReal (1 - Real.exp (-η)) • Measure.dirac 1 := ⟨_, rfl⟩
  obtain ⟨hp, hsupp, hint⟩ :=
    P013.mix_dirac_one hQ hQ (Real.exp_pos (-η)).le le_rfl hs (by ring) hS
  refine ⟨⟨S, hp⟩, mem_unitIntervalLaws_iff.2 hsupp, fun f hf ↦ ?_, fun R ↦ ?_⟩
  · exact (hint f hf).trans (by ring)
  · have h := klDiv_le_add_ofReal_neg_log_of_smul_le (μ := (R : Measure ℝ)) (ν := (Q : Measure ℝ))
      (Q := S) (c := (Real.exp (-η)).toNNReal) (Real.toNNReal_pos.2 (Real.exp_pos _))
      (by rw [hS, add_assoc]; exact Measure.le_add_right le_rfl)
    rwa [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg] at h

/-- [INC-P016, Lemma `lem:perturb`] The constraints of an alternative pair can be made strict at an
arbitrarily small cost. The hypotheses on `P, P'` (`_hP`, `_hP'`, `_hPP'`, `_hμ`) and the finiteness
of the divergences (`_hKL`, `_hKL'`) are not used. -/
theorem strict_alternatives {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (_hP : P ∈ unitIntervalLaws) (_hP' : P' ∈ unitIntervalLaws)
    (_hPP' : unitIpm 𝓕 P P' ≤ l) {μ : ℝ} (_hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1)
    {Q Q' : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws)
    (hQμ : μ ≤ (Q : Measure ℝ)[id]) (hQQ' : unitIpm 𝓕 Q Q' ≤ l)
    (_hKL : klDiv (P : Measure ℝ) Q < ∞) (_hKL' : klDiv (P' : Measure ℝ) Q' < ∞) {η : ℝ}
    (hη : 0 < η) :
    ∃ Qt ∈ unitIntervalLaws, ∃ Qt' ∈ unitIntervalLaws,
      μ < (Qt : Measure ℝ)[id] ∧ unitIpm 𝓕 Qt Qt' < l ∧
      klDiv (P : Measure ℝ) Qt ≤ klDiv (P : Measure ℝ) Q + ENNReal.ofReal η ∧
      klDiv (P' : Measure ℝ) Qt' ≤ klDiv (P' : Measure ℝ) Q' + ENNReal.ofReal η := by
  obtain ⟨Qt, hQt, hint, hdiv⟩ := exists_mix_dirac_one hQ hη
  obtain ⟨Qt', hQt', hint', hdiv'⟩ := exists_mix_dirac_one hQ' hη
  have he0 := Real.exp_pos (-η)
  have he1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨Qt, hQt, Qt', hQt', ?_, ?_, hdiv P, hdiv' P'⟩
  · rw [hint id id_mem_unitTvClass, id]
    nlinarith [mul_le_mul_of_nonneg_left hQμ he0.le, mul_pos (sub_pos.2 he1) (sub_pos.2 hμ1)]
  · refine lt_of_le_of_lt (Real.iSup_le (fun f ↦ ?_) (by positivity))
      (mul_lt_of_lt_one_left hl he1)
    have hf := P013.subset_unitTvClass h𝓕 f.property
    rw [hint _ hf, hint' _ hf, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos he0]
    exact mul_le_mul_of_nonneg_left
      ((P013.abs_integral_sub_le_unitIpm (P013.subset_unitTvClass h𝓕) hQ hQ' f.property).trans
        hQQ') he0.le

end Incognita.P016
