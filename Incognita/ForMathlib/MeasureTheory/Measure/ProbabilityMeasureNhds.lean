/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Basic neighbourhoods of the topology of weak convergence

* `ProbabilityMeasure.exists_finset_of_mem_nhds`: every neighbourhood of a probability measure `P`
  for the topology of weak convergence contains a set
  `{Q | ∀ f ∈ s, |∫ f dQ - ∫ f dP| < η}`, for a finite set `s` of bounded continuous functions
  with values in `[0, 1]` and some `η > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction

open scoped NNReal ENNReal

namespace Incognita.ProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- The test against a nonnegative bounded continuous function is the real integral. -/
lemma coe_testAgainstNN_eq_integral (Q : MeasureTheory.ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ≥0) :
    (Q.toFiniteMeasure.testAgainstNN f : ℝ) = ∫ x, (f x : ℝ) ∂(Q : Measure Ω) :=
  toReal_lintegral_coe_eq_integral f _

/-- **Basic neighbourhoods of the weak topology.** Every neighbourhood `N` of a probability
measure `P` contains a set `{Q | ∀ f ∈ s, |∫ f dQ - ∫ f dP| < η}` for a finite set `s` of bounded
continuous functions with values in `[0, 1]` and some `η > 0`. -/
lemma exists_finset_of_mem_nhds {P : MeasureTheory.ProbabilityMeasure Ω}
    {N : Set (MeasureTheory.ProbabilityMeasure Ω)} (hN : N ∈ 𝓝 P) :
    ∃ s : Finset (Ω →ᵇ ℝ≥0), (∀ f ∈ s, ∀ x, f x ≤ 1) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ Q : MeasureTheory.ProbabilityMeasure Ω,
        (∀ f ∈ s, |∫ x, (f x : ℝ) ∂(Q : Measure Ω) - ∫ x, (f x : ℝ) ∂(P : Measure Ω)| < η) →
          Q ∈ N := by
  classical
  have hI : Topology.IsInducing fun Q : MeasureTheory.ProbabilityMeasure Ω ↦
      fun f : Ω →ᵇ ℝ≥0 ↦ Q.toFiniteMeasure.testAgainstNN f :=
    ((⟨rfl⟩ : Topology.IsInducing fun (φ : WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0)) (f : Ω →ᵇ ℝ≥0) ↦ φ f).comp
      (⟨rfl⟩ : Topology.IsInducing (FiniteMeasure.toWeakDualBCNN (Ω := Ω)))).comp
      (MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding Ω).isInducing
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hN
  obtain ⟨t, ht, hts⟩ := hN
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, t', ht', hsub⟩ := ht
  choose r hr hball using fun f ↦ Metric.mem_nhds_iff.1 (ht' f)
  obtain ⟨r₀, hr₀I, hr₀⟩ : ∃ r₀ : ℝ, (∀ f ∈ I, r₀ < r f) ∧ 0 < r₀ := by
    have h : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), ∀ f ∈ I, r₀ < r f :=
      (Filter.eventually_all_finset I).2 fun f _ ↦
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hr f))
    exact (h.and self_mem_nhdsWithin).exists
  set c : ℝ≥0 := ((I.sup fun f ↦ nndist f 0) + 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by positivity)
  refine ⟨I.image (c • ·), ?_, c * r₀, mul_pos hc0 hr₀, fun Q hQ ↦ hts ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨f, hf, rfl⟩ x
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hc, inv_mul_le_iff₀ (by positivity), mul_one]
    calc f x ≤ nndist f 0 := by
          have := f.dist_coe_le_dist (g := 0) x
          rw [← NNReal.coe_le_coe, coe_nndist]
          simpa [NNReal.dist_eq] using this
      _ ≤ I.sup fun f ↦ nndist f 0 := Finset.le_sup (f := fun f ↦ nndist f 0) hf
      _ ≤ _ := le_self_add
  refine hsub fun f hf ↦ hball f (lt_of_lt_of_le ?_ (hr₀I f hf).le)
  have h := hQ (c • f) (Finset.mem_image_of_mem _ hf)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] at h
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, NNReal.abs_eq,
    mul_lt_mul_iff_right₀ (by exact_mod_cast hc0)] at h
  rw [NNReal.dist_eq, coe_testAgainstNN_eq_integral, coe_testAgainstNN_eq_integral]
  exact h

end Incognita.ProbabilityMeasure
