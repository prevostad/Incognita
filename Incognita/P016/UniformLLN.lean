/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.StrongLawDeviation
public import LMLExplore.Identification.Task.RealLaws

/-! # P016, lem:lln: a uniform law of large numbers for log-likelihood ratios

Proof of `Incognita.Statements.P016.uniform_lln` [INC-P016, Lemma `lem:lln`]. If the inequality
fails at some `s ≤ B log T`, then the sum of the first `s` log-likelihood ratios exceeds
`s (κ + η/(2B)) + (η/2) log T`, since `s η/(2B) ≤ (η/2) log T`. The probability of this event tends
to `0` by the strong law (`Incognita.tendsto_infinitePi_exists_lt_sum_llr`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.P016

/-- The form of [INC-P016, Lemma `lem:lln`] used in the proofs: for any probability measures `P, Q`
with `KL(P, Q) < ∞` and a random sequence `X` of law `P^{⊗ℕ}`, the event where the inequality fails
for some `s ≤ B log T` has a probability that tends to `0`. -/
lemma tendsto_measure_exists_lt_sum_llr_of_measurePreserving {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
    {P Q : Measure 𝓧} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hκ : klDiv P Q < ∞)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℕ → 𝓧} (hX : MeasurePreserving X μ (Measure.infinitePi fun _ ↦ P)) {B η : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ μ {ω | ∃ s : ℕ, (s : ℝ) ≤ B * Real.log T ∧
        (klDiv P Q).toReal * s + η * Real.log T < ∑ i ∈ Finset.range s, llr P Q (X ω i)})
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun T : ℕ ↦ η / 2 * Real.log T) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_infinitePi_exists_lt_sum_llr P Q hκ.ne (ε := η / (2 * B)) (by positivity)).comp hlog)
    (fun _ ↦ zero_le) fun T ↦ ?_
  rw [Function.comp_apply, ← hX.map_eq]
  refine (measure_mono ?_).trans (Measure.le_map_apply hX.measurable.aemeasurable _)
  rintro ω ⟨s, hs, hlt⟩
  refine ⟨s, lt_of_le_of_lt ?_ hlt⟩
  have h1 : (s : ℝ) * (η / (2 * B)) ≤ η / 2 * Real.log T := by
    calc (s : ℝ) * (η / (2 * B)) ≤ B * Real.log T * (η / (2 * B)) := by gcongr
      _ = η / 2 * Real.log T := by field_simp
  linarith

/-- `tendsto_measure_exists_lt_sum_llr_of_measurePreserving` for independent variables `ξ i` of
law `P`. -/
lemma tendsto_measure_exists_lt_sum_llr {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hκ : klDiv P Q < ∞)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → 𝓧} (hξ : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, μ.map (ξ i) = P)
    (hind : iIndepFun ξ μ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ μ {ω | ∃ s : ℕ, (s : ℝ) ≤ B * Real.log T ∧
        (klDiv P Q).toReal * s + η * Real.log T < ∑ i ∈ Finset.range s, llr P Q (ξ i ω)})
      atTop (𝓝 0) := by
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hξ).1 hind
  simp only [hlaw] at h
  exact tendsto_measure_exists_lt_sum_llr_of_measurePreserving hκ ⟨measurable_pi_iff.2 hξ, h⟩ hB hη

/-- If the probability of `B T` tends to `0` and `G T` contains the complement of `B T`, then the
probability of `G T` tends to `1`. -/
lemma tendsto_measure_one_of_compl_subset {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : ℕ → Set Ω} (hB : Tendsto (fun T ↦ μ (B T)) atTop (𝓝 0))
    (hBG : ∀ T, (B T)ᶜ ⊆ G T) : Tendsto (fun T ↦ μ (G T)) atTop (𝓝 1) := by
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop)) hB
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun T ↦ ?_)
    fun _ ↦ prob_le_one
  refine tsub_le_iff_right.2 ?_
  rw [← measure_univ (μ := μ)]
  refine (measure_mono fun ω _ ↦ ?_).trans (measure_union_le _ _)
  by_cases hω : ω ∈ B T
  exacts [Or.inr hω, Or.inl (hBG T hω)]

/-- [INC-P016, Lemma `lem:lln`] With probability tending to `1`, the log-likelihood ratios of the
first `s` samples exceed `κ s` by at most `η log T`, for all `1 ≤ s ≤ B log T` at once. The
hypotheses `_hP`, `_hQ` (laws on `[0, 1]`) are not used. -/
theorem uniform_lln {P Q : ProbabilityMeasure ℝ} (_hP : P ∈ unitIntervalLaws)
    (_hQ : Q ∈ unitIntervalLaws) (hκ : klDiv (P : Measure ℝ) Q < ∞)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, μ.map (ξ i) = P)
    (hind : iIndepFun ξ μ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ μ {ω | ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ B * Real.log T →
        ∑ i ∈ Finset.range s, llr (P : Measure ℝ) Q (ξ i ω) ≤
          (klDiv (P : Measure ℝ) Q).toReal * s + η * Real.log T})
      atTop (𝓝 1) := by
  exact tendsto_measure_one_of_compl_subset
    (tendsto_measure_exists_lt_sum_llr hκ hξ hlaw hind hB hη)
    fun T ω hω s _ hs ↦ not_lt.1 fun hlt ↦ hω ⟨s, hs, hlt⟩

end Incognita.P016
