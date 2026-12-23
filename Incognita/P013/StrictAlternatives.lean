/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P013.DistanceLSC

/-! # P013: strict alternatives

[INC-P013, Lemma `lem:perturb`]. Mixing an alternative pair `(Q, Q')` with the pair of laws
`(ν_a, ν'_a)` of the arm and with the Dirac mass at `1` makes the constraints on the mean and on the
distance strict, and the divergences finite, at a small cost.

The mixtures `a Q + b P + s δ_1` are described by `mix_dirac_one`: they are laws on `[0, 1]`, and
the integral of a test function is the mixture of the three integrals. The divergences are bounded
by `Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le`, since `Q_s ≥ (1 - t - s) Q` and
`Q'_s ≥ t ν'_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

variable {𝓕 : Set (ℝ → ℝ)} {P P' Q Q' : ProbabilityMeasure ℝ}

/-- The mixture `a Q + b P + s δ_1` of two laws on `[0, 1]` and of the Dirac mass at `1`: it is a
law on `[0, 1]`, and its integrals are the mixtures of the integrals. -/
lemma mix_dirac_one (hQ : Q ∈ unitIntervalLaws) (hP : P ∈ unitIntervalLaws) {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (habs : a + b + s = 1) {S : Measure ℝ}
    (hS : S = ENNReal.ofReal a • (Q : Measure ℝ) + ENNReal.ofReal b • (P : Measure ℝ) +
      ENNReal.ofReal s • Measure.dirac 1) :
    IsProbabilityMeasure S ∧ (∀ᵐ x ∂S, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f ∈ unitTvClass, ∫ x, f x ∂S =
        a * ∫ x, f x ∂(Q : Measure ℝ) + b * ∫ x, f x ∂(P : Measure ℝ) + s * f 1 := by
  have hint : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws → ∀ {f : ℝ → ℝ},
      f ∈ unitTvClass → Integrable f (R : Measure ℝ) := fun hR _ hf ↦
    .of_mem_Icc 0 1 hf.1.aemeasurable ((mem_unitIntervalLaws_iff.1 hR).mono hf.2)
  refine ⟨⟨?_⟩, ?_, fun f hf ↦ ?_⟩
  · rw [hS]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hs, habs,
      ENNReal.ofReal_one]
  · rw [hS, ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨Measure.ae_smul_measure (mem_unitIntervalLaws_iff.1 hQ) _,
      Measure.ae_smul_measure (mem_unitIntervalLaws_iff.1 hP) _⟩,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩) _⟩
  · have h1 := (hint hQ hf).smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
    have h2 := (hint hP hf).smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
    have h3 := (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure
      (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top
    rw [hS, integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hs, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]

/-- [INC-P013, Lemma `lem:perturb`] Mixing an alternative pair with `(ν_a, ν'_a)` and `δ_1` makes
its constraints strict and its divergences finite, at a small cost. The hypothesis
`KL(ν_a, Q) < ∞` (`_hKL`) is not used. -/
theorem strict_alternatives {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ}
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (hPP' : unitIpm 𝓕 P P' < l) {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1)
    {Q Q' : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws)
    (hQμ : μ ≤ (Q : Measure ℝ)[id]) (hQQ' : unitIpm 𝓕 Q Q' ≤ l)
    (_hKL : klDiv (P : Measure ℝ) Q < ∞) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t = s * (1 - μ) / 2) {Qs Qs' : Measure ℝ}
    (hQs : Qs = ENNReal.ofReal (1 - t - s) • (Q : Measure ℝ) + ENNReal.ofReal t • (P : Measure ℝ) +
      ENNReal.ofReal s • Measure.dirac 1)
    (hQs' : Qs' = ENNReal.ofReal (1 - t - s) • (Q' : Measure ℝ) +
      ENNReal.ofReal t • (P' : Measure ℝ) + ENNReal.ofReal s • Measure.dirac 1) :
    μ < Qs[id] ∧ unitIpm 𝓕 Qs Qs' < l ∧
    klDiv (P : Measure ℝ) Qs ≤
      klDiv (P : Measure ℝ) Q + ENNReal.ofReal (Real.log (1 / (1 - t - s))) ∧
    klDiv (P' : Measure ℝ) Qs' ≤ min (ENNReal.ofReal (Real.log (1 / t)))
      (klDiv (P' : Measure ℝ) Q' + ENNReal.ofReal (Real.log (1 / (1 - t - s)))) := by
  obtain ⟨hs0, hs2⟩ := hs
  have hm0 : 0 ≤ (P : Measure ℝ)[id] :=
    (integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hP) id_mem_unitTvClass).1
  have ht0 : 0 < t := by rw [ht]; have := sub_pos.2 hμ1; positivity
  have hts : t < s := by rw [ht]; nlinarith
  have ha0 : 0 < 1 - t - s := by linarith
  obtain ⟨hp, -, hint⟩ := mix_dirac_one hQ hP ha0.le ht0.le hs0.le (by ring) hQs
  obtain ⟨hp', -, hint'⟩ := mix_dirac_one hQ' hP' ha0.le ht0.le hs0.le (by ring) hQs'
  -- the two divergence bounds that come from `Q_s ≥ (1 - t - s) Q`
  have hdiv : ∀ {R B S : ProbabilityMeasure ℝ} {T ρ : Measure ℝ} [IsProbabilityMeasure T],
      T = ENNReal.ofReal (1 - t - s) • (S : Measure ℝ) + ENNReal.ofReal t • (B : Measure ℝ) + ρ →
      klDiv (R : Measure ℝ) T ≤
        klDiv (R : Measure ℝ) S + ENNReal.ofReal (Real.log (1 / (1 - t - s))) := by
    intro R B S T ρ _ hT
    have h := klDiv_le_add_ofReal_neg_log_of_smul_le (μ := (R : Measure ℝ)) (ν := (S : Measure ℝ))
      (Q := T) (c := (1 - t - s).toNNReal) (Real.toNNReal_pos.2 ha0)
      (by rw [hT, add_assoc]; exact Measure.le_add_right le_rfl)
    rwa [Real.coe_toNNReal _ ha0.le, ← Real.log_inv, ← one_div] at h
  refine ⟨?_, ?_, hdiv hQs, le_min ?_ (hdiv hQs')⟩
  · -- the mean
    have h := hint id id_mem_unitTvClass
    rw [h, id]
    have h2 : 2 * t = s * (1 - μ) := by rw [ht]; ring
    nlinarith [mul_le_mul_of_nonneg_left hQμ ha0.le, mul_nonneg ht0.le hm0,
      mul_pos ht0 (sub_pos.2 hμ1)]
  · -- the distance
    have hd0 : 0 ≤ unitIpm 𝓕 P P' := Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hlt : (1 - t - s) * l + t * unitIpm 𝓕 P P' < l := by nlinarith
    refine lt_of_le_of_lt (Real.iSup_le (fun f ↦ ?_) (by nlinarith)) hlt
    have hf := subset_unitTvClass h𝓕 f.property
    have h1 := abs_integral_sub_le_unitIpm (subset_unitTvClass h𝓕) hQ hQ' f.property
    have h2 := abs_integral_sub_le_unitIpm (subset_unitTvClass h𝓕) hP hP' f.property
    rw [hint _ hf, hint' _ hf, add_sub_add_right_eq_sub, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos ht0]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans hQQ') ha0.le)
      (mul_le_mul_of_nonneg_left h2 ht0.le)
  · -- the source divergence is finite: `Q'_s ≥ t ν'_a`
    have h := klDiv_le_ofReal_neg_log_of_smul_le (μ := (P' : Measure ℝ)) (ν := Qs')
      (c := t.toNNReal) (Real.toNNReal_pos.2 ht0)
      (by rw [hQs', add_right_comm]; exact Measure.le_add_left le_rfl)
    rwa [Real.coe_toNNReal _ ht0.le, ← Real.log_inv, ← one_div] at h

end Incognita.P013
