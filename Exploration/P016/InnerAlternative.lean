/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Gain
public import Incognita.P013.StrictAlternatives
public import Incognita.TransferBandits.CriticalArm

/-! # P016: an alternative that keeps the source law, for a ceiling above `μ⋆` (draft)

A step of the proof of [INC-P016, Theorem `thm:main`], used by `SamplePathLowerBound`. A later proof
pull request moves it to `Incognita/P016/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Exploration.P016

/-- The mixture `(1 - s) Q + s R` is a law on `[0, 1]`; its integrals are the mixtures of the
integrals, and it raises a divergence `KL(P, Q)` by at most `-log (1 - s)`. -/
lemma exists_mix_laws {Q R : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
    (hR : R ∈ unitIntervalLaws) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ S ∈ unitIntervalLaws,
      (∀ f ∈ unitTvClass, ∫ x, f x ∂(S : Measure ℝ) =
        (1 - s) * ∫ x, f x ∂(Q : Measure ℝ) + s * ∫ x, f x ∂(R : Measure ℝ)) ∧
      ∀ P : ProbabilityMeasure ℝ, klDiv (P : Measure ℝ) S ≤
        klDiv (P : Measure ℝ) Q + ENNReal.ofReal (-Real.log (1 - s)) := by
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  obtain ⟨S, hS⟩ : ∃ S : Measure ℝ, S = ENNReal.ofReal (1 - s) • (Q : Measure ℝ) +
      ENNReal.ofReal s • (R : Measure ℝ) + ENNReal.ofReal 0 • Measure.dirac 1 := ⟨_, rfl⟩
  obtain ⟨hp, hsupp, hint⟩ := P013.mix_dirac_one hQ hR hs1.le hs.1.le le_rfl (by ring) hS
  refine ⟨⟨S, hp⟩, mem_unitIntervalLaws_iff.2 hsupp, fun f hf ↦ ?_, fun P ↦ ?_⟩
  · exact (hint f hf).trans (by ring)
  · have h := klDiv_le_add_ofReal_neg_log_of_smul_le (μ := (P : Measure ℝ)) (ν := (Q : Measure ℝ))
      (Q := S) (c := (1 - s).toNNReal) (Real.toNNReal_pos.2 hs1)
      (by rw [hS, add_assoc]; exact Measure.le_add_right le_rfl)
    rwa [Real.coe_toNNReal _ hs1.le] at h

/-- The distance to a law is convex along the mixtures of `exists_mix_laws`. -/
lemma unitIpm_mix_le {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Q R S P : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hR : R ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ f ∈ unitTvClass, ∫ x, f x ∂(S : Measure ℝ) =
      (1 - s) * ∫ x, f x ∂(Q : Measure ℝ) + s * ∫ x, f x ∂(R : Measure ℝ)) :
    unitIpm 𝓕 S P ≤ (1 - s) * unitIpm 𝓕 Q P + s * unitIpm 𝓕 R P := by
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have hsub := P013.subset_unitTvClass h𝓕
  have h0 : ∀ Q : ProbabilityMeasure ℝ, 0 ≤ unitIpm 𝓕 Q P := fun Q ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  refine Real.iSup_le (fun f ↦ ?_)
    (add_nonneg (mul_nonneg hs1.le (h0 Q)) (mul_nonneg hs.1.le (h0 R)))
  have h1 := P013.abs_integral_sub_le_unitIpm hsub hQ hP f.property
  have h2 := P013.abs_integral_sub_le_unitIpm hsub hR hP f.property
  rw [hint _ (hsub f.property)]
  calc |(1 - s) * ∫ x, (f : ℝ → ℝ) x ∂(Q : Measure ℝ) + s * ∫ x, (f : ℝ → ℝ) x ∂(R : Measure ℝ) -
        ∫ x, (f : ℝ → ℝ) x ∂(P : Measure ℝ)|
      = |(1 - s) * (∫ x, (f : ℝ → ℝ) x ∂(Q : Measure ℝ) - ∫ x, (f : ℝ → ℝ) x ∂(P : Measure ℝ)) +
          s * (∫ x, (f : ℝ → ℝ) x ∂(R : Measure ℝ) - ∫ x, (f : ℝ → ℝ) x ∂(P : Measure ℝ))| := by
        congr 1
        ring
    _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hs1, abs_of_pos hs.1]
        gcongr
        exact hs.1.le

/-- [INC-P016, proof of Theorem `thm:main`, Step 4] **An alternative that keeps the source law.** If
the ceiling of the arm is above `μ⋆ = μ` and `𝒦^∞_a < b`, some law `R` of mean above `μ`, strictly
inside the drift bound of `P' = ν'_a`, has `KL(ν_a, R) < b`. -/
lemma exists_inner_alternative {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ}
    (hl : 0 < l) (P : ProbabilityMeasure ℝ) {P' : ProbabilityMeasure ℝ}
    (hP' : P' ∈ unitIntervalLaws) {μ : ℝ} (hμ0 : 0 ≤ μ) (hceil : μ < unitCeiling 𝓕 l P')
    {b : ℝ≥0∞} (hb : unitLimitKinf 𝓕 l (P : Measure ℝ) P' μ < b) :
    ∃ R ∈ unitIntervalLaws, μ < (R : Measure ℝ)[id] ∧ unitIpm 𝓕 R P' < l ∧
      klDiv (P : Measure ℝ) R < b := by
  obtain ⟨Q₀, ⟨hQ₀, hQ₀d, hQ₀μ⟩, hQ₀b⟩ := by
    simpa only [unitLimitKinf, iInf_lt_iff, exists_prop] using hb
  have hne : ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
      {Q | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P' ≤ l}).Nonempty :=
    ⟨_, P', ⟨hP', (unitIpm_self 𝓕 _).trans_le hl.le⟩, rfl⟩
  obtain ⟨_, ⟨Q, ⟨hQ, hQd⟩, rfl⟩, hQμ⟩ := exists_lt_of_lt_csSup hne hceil
  dsimp only at hQμ
  have hQ1 := (integral_id_mem_Icc_of_ae_mem_Icc (mem_unitIntervalLaws_iff.1 hQ)).2
  have hP'0 := (integral_id_mem_Icc_of_ae_mem_Icc (mem_unitIntervalLaws_iff.1 hP')).1
  -- a law of mean above `μ` strictly inside the drift bound
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((Q : Measure ℝ)[id] - μ) / 2 := ⟨_, rfl⟩
  have ht0 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨Q₁, hQ₁, hint₁, -⟩ := exists_mix_laws hQ hP' ht0
  have hQ₁μ : μ < (Q₁ : Measure ℝ)[id] := by
    rw [hint₁ id id_mem_unitTvClass]
    nlinarith [mul_nonneg ht0.1.le hP'0, mul_nonneg ht0.1.le (sub_nonneg.2 hQ1)]
  have hQ₁d : unitIpm 𝓕 Q₁ P' < l := by
    refine (unitIpm_mix_le h𝓕 hQ hP' hP' ht0 hint₁).trans_lt ?_
    rw [unitIpm_self, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hQd (sub_pos.2 ht0.2).le, mul_pos ht0.1 hl]
  -- a mixture with a small mass of `Q₁`
  have hlim : Tendsto (fun s : ℝ ↦ klDiv (P : Measure ℝ) Q₀ + ENNReal.ofReal (-Real.log (1 - s)))
      (𝓝[>] 0) (𝓝 (klDiv (P : Measure ℝ) Q₀ + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h : ContinuousAt (fun s : ℝ ↦ ENNReal.ofReal (-Real.log (1 - s))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (ContinuousAt.neg (ContinuousAt.log (by fun_prop) (by simp)))
    simpa [ContinuousAt] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [add_zero] at hlim
  obtain ⟨s, hsb, hs⟩ := ((hlim.eventually_lt_const hQ₀b).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨R, hR, hint, hdiv⟩ := exists_mix_laws hQ₀ hQ₁ hs
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  refine ⟨R, hR, ?_, ?_, (hdiv P).trans_lt hsb⟩
  · rw [hint id id_mem_unitTvClass]
    nlinarith [mul_le_mul_of_nonneg_left hQ₀μ hs1.le, mul_lt_mul_of_pos_left hQ₁μ hs.1]
  · refine (unitIpm_mix_le h𝓕 hQ₀ hQ₁ hP' hs hint).trans_lt ?_
    nlinarith [mul_le_mul_of_nonneg_left hQ₀d hs1.le, mul_lt_mul_of_pos_left hQ₁d hs.1]

end Incognita.Exploration.P016
