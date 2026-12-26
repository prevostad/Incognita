/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.PathMeasure

/-! # P015, `lem:family`: regularity of the family on a compact set of means

Proof of the frozen statement `Incognita.Statements.P015.family_regularity` [INC-P015, Lemma
`lem:family`]. The natural parameter `θ` is Lipschitz on `J` (`exists_natParam_regularity`), and the
variances of the laws are bounded there (`exists_iteratedDeriv_two_cgf_le`). The lower bound of (i)
is LMLExplore's comparison with the Gaussian divergence, `Measure.sq_div_le_expFamilyDiv`; (iv)
follows from the three-point identity `expFamilyDiv_eq_add`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

namespace Incognita.P015

/-- **The three-point identity**: `kl(m, m') = kl(m, q) + kl(q, m') + (m - q) (θ(q) - θ(m'))`. -/
lemma expFamilyDiv_eq_add (ρ : Measure ℝ) (m q m' : ℝ) :
    ρ.expFamilyDiv id m m' = ρ.expFamilyDiv id m q + ρ.expFamilyDiv id q m' +
      (m - q) * (ρ.natParam id q - ρ.natParam id m') := by
  simp only [Measure.expFamilyDiv_def]
  ring

/-- The variances of the laws whose means are in the compact interval `J` are bounded. -/
lemma exists_iteratedDeriv_two_cgf_le {ρ : Measure ℝ} {j₀ j₁ : ℝ} (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) :
    ∃ C : ℝ, ∀ m ∈ Set.Icc j₀ j₁, iteratedDeriv 2 (cgf id ρ) (ρ.natParam id m) ≤ C := by
  have hψ2 : ContinuousOn (iteratedDeriv 2 (cgf id ρ)) (interior (integrableExpSet id ρ)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf.iterated_deriv 2).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ2.comp ((Measure.continuousOn_natParam (not_ae_eq_const_of_Icc_subset hj hJ)).mono hJ)
      fun m hm ↦ Measure.natParam_mem_interior_integrableExpSet (hJ hm))
  exact ⟨C, fun m hm ↦ (le_abs_self _).trans (hC m hm)⟩

/-- **The log-likelihood ratio of two laws of the family under a third one** [INC-P015, Lemma
`lem:family`(iii)]: it is square integrable, with mean `kl(r, m') - kl(r, m)` and variance
`(θ(m) - θ(m'))² ψ''(θ(r))`. -/
lemma llr_expFamily_natParam {ρ : Measure ℝ} [NeZero ρ] {r m m' : ℝ}
    (hr : r ∈ ρ.expFamilyMeans id) (hm : m ∈ ρ.expFamilyMeans id) (hm' : m' ∈ ρ.expFamilyMeans id) :
    MemLp (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m'))) 2
        (ρ.expFamily id (ρ.natParam id r)) ∧
      ∫ y, llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')) y
        ∂(ρ.expFamily id (ρ.natParam id r)) =
          ρ.expFamilyDiv id r m' - ρ.expFamilyDiv id r m ∧
      variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
        (ρ.expFamily id (ρ.natParam id r)) =
          (ρ.natParam id m - ρ.natParam id m') ^ 2 *
            iteratedDeriv 2 (cgf id ρ) (ρ.natParam id r) := by
  have hmem : ∀ {y}, y ∈ ρ.expFamilyMeans id →
      ρ.natParam id y ∈ interior (integrableExpSet id ρ) := fun hy ↦
    Measure.natParam_mem_interior_integrableExpSet hy
  set θ := ρ.natParam id
  set P := ρ.expFamily id (θ r) with hP
  have : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_expFamily (interior_subset (hmem hr))
  have hae : llr (ρ.expFamily id (θ m)) (ρ.expFamily id (θ m')) =ᵐ[P]
      fun y ↦ (θ m - θ m') * id y + (cgf id ρ (θ m') - cgf id ρ (θ m)) :=
    ((Measure.expFamily_absolutelyContinuous_expFamily (θ r) (interior_subset (hmem hm))).ae_eq
      (Measure.llr_expFamily (interior_subset (hmem hm')))).trans
        (.of_forall fun y ↦ add_sub_assoc _ _ _)
  have hL : MemLp id 2 P := Measure.memLp_expFamily (hmem hr) 2
  have hint : Integrable id P := Measure.integrable_expFamily (hmem hr)
  refine ⟨(memLp_congr_ae hae).2 ((hL.const_mul _).add (memLp_const _)), ?_, ?_⟩
  · rw [integral_congr_ae hae, integral_add (hint.const_mul _) (integrable_const _),
      integral_const_mul, Measure.integral_expFamily_natParam hr, integral_const, probReal_univ,
      one_smul, Measure.expFamilyDiv_def, Measure.expFamilyDiv_def]
    ring
  · rw [variance_congr hae, variance_add_const (hL.const_mul _).aestronglyMeasurable,
      variance_const_mul, Measure.variance_expFamily (hmem hr)]

/-- [INC-P015, Lemma `lem:family`] Regularity of the exponential family on the compact interval `J`
of means: (i) the divergence is of the order of `(m - m')²`; (ii) it is Lipschitz in its second
argument; (iii) the log-likelihood ratio of two laws has under a third one the mean
`kl(r, m') - kl(r, m)` and a variance of at most `C (m - m')²`; (iv) for `m < m'` the divergence
`kl(m + h, m')` decreases at least linearly in `h`, up to `C h²`. -/
theorem family_regularity
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      (C⁻¹ * (m - m') ^ 2 ≤ ρ.expFamilyDiv id m m' ∧
        ρ.expFamilyDiv id m m' ≤ C * (m - m') ^ 2) ∧
      |ρ.expFamilyDiv id r m - ρ.expFamilyDiv id r m'| ≤ C * |m - m'| ∧
      (MemLp (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m'))) 2
          (ρ.expFamily id (ρ.natParam id r)) ∧
        ∫ y, llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')) y
          ∂(ρ.expFamily id (ρ.natParam id r)) =
            ρ.expFamilyDiv id r m' - ρ.expFamilyDiv id r m ∧
        variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
          (ρ.expFamily id (ρ.natParam id r)) ≤ C * (m - m') ^ 2) ∧
      (m < m' → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc 0 (m' - m),
        ρ.expFamilyDiv id (m + h) m' ≤ ρ.expFamilyDiv id m m' - δ * h + C * h ^ 2) := by
  have hT := not_ae_eq_const_of_Icc_subset hj hJ
  have := neZero_of_Icc_subset hj hJ
  obtain ⟨C₁, hC₁, -, -, hlip, -⟩ := exists_natParam_regularity hj hJ
  obtain ⟨C₂, hvar⟩ := exists_iteratedDeriv_two_cgf_le hj hJ
  set θ := ρ.natParam id with hθ
  set B := max C₂ 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hD : 0 < j₁ - j₀ := sub_pos.2 hj
  have hC0 : 0 < C₁ := by linarith
  -- the upper bound on the divergence
  have hup : ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      ρ.expFamilyDiv id m m' ≤ C₁ * (m - m') ^ 2 := fun m hm m' hm' ↦ by
    have h := expFamilyDiv_sub_le (r := m) (hJ hm') (hJ hm)
    rw [Measure.expFamilyDiv_self, sub_zero] at h
    calc _ ≤ |m' - m| * |θ m' - θ m| := h.trans ((le_abs_self _).trans_eq (abs_mul _ _))
      _ ≤ |m' - m| * (C₁ * |m' - m|) := by gcongr; exact hlip m' hm' m hm
      _ = C₁ * (m - m') ^ 2 := by rw [mul_left_comm, abs_mul_abs_self]; ring
  -- the lower bound, from the bound on the variances
  have hlow : ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      (2 * B)⁻¹ * (m - m') ^ 2 ≤ ρ.expFamilyDiv id m m' := fun m hm m' hm' ↦ by
    rw [inv_mul_eq_div]
    refine Measure.sq_div_le_expFamilyDiv hT (hJ hm) (hJ hm') fun y hy ↦ ?_
    have hyJ := Set.ordConnected_Icc.uIcc_subset hm hm' (Set.Ioo_subset_Icc_self hy)
    rw [Measure.variance_expFamily (Measure.natParam_mem_interior_integrableExpSet (hJ hyJ))]
    exact (hvar y hyJ).trans (le_max_left _ _)
  set C := max (max C₁ (2 * B)) (max (C₁ * (j₁ - j₀)) (C₁ ^ 2 * B)) with hC
  have hCa : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCb : 2 * B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCc : C₁ * (j₁ - j₀) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCd : C₁ ^ 2 * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hlip2 : ∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      ρ.expFamilyDiv id r m - ρ.expFamilyDiv id r m' ≤ C * |m - m'| := fun r hr m hm m' hm' ↦ by
    have h1 : |m - r| ≤ j₁ - j₀ :=
      abs_sub_le_iff.2 ⟨by linarith [hm.2, hr.1], by linarith [hr.2, hm.1]⟩
    calc _ ≤ |m - r| * |θ m - θ m'| :=
          (expFamilyDiv_sub_le (hJ hm) (hJ hm')).trans ((le_abs_self _).trans_eq (abs_mul _ _))
      _ ≤ (j₁ - j₀) * (C₁ * |m - m'|) := by gcongr; exact hlip m hm m' hm'
      _ = C₁ * (j₁ - j₀) * |m - m'| := by ring
      _ ≤ C * |m - m'| := by gcongr
  refine ⟨C, hC₁.le.trans hCa, fun r hr m hm m' hm' ↦ ⟨⟨?_, ?_⟩, ?_, ?_, fun hmm ↦ ?_⟩⟩
  · exact le_trans (by gcongr) (hlow m hm m' hm')
  · exact (hup m hm m' hm').trans (by gcongr)
  · exact abs_sub_le_iff.2 ⟨hlip2 r hr m hm m' hm', abs_sub_comm m m' ▸ hlip2 r hr m' hm' m hm⟩
  · obtain ⟨h1, h2, h3⟩ := llr_expFamily_natParam (hJ hr) (hJ hm) (hJ hm')
    refine ⟨h1, h2, h3.trans_le ?_⟩
    have h4 : (θ m - θ m') ^ 2 ≤ C₁ ^ 2 * (m - m') ^ 2 := by
      rw [← sq_abs, ← sq_abs (m - m'), ← mul_pow]
      gcongr
      exact hlip m hm m' hm'
    calc _ ≤ C₁ ^ 2 * (m - m') ^ 2 * B :=
          mul_le_mul h4 ((hvar r hr).trans (le_max_left _ _))
            (iteratedDeriv_two_cgf_pos hT
              (Measure.natParam_mem_interior_integrableExpSet (hJ hr))).le (by positivity)
      _ = C₁ ^ 2 * B * (m - m') ^ 2 := by ring
      _ ≤ C * (m - m') ^ 2 := by gcongr
  · refine ⟨θ m' - θ m, sub_pos.2 (Measure.strictMonoOn_natParam hT (hJ hm) (hJ hm') hmm),
      fun h hh ↦ ?_⟩
    have h1 := hup (m + h) ⟨by linarith [hm.1, hh.1], by linarith [hm'.2, hh.2]⟩ m hm
    rw [add_sub_cancel_left] at h1
    have h2 : C₁ * h ^ 2 ≤ C * h ^ 2 := by gcongr
    rw [expFamilyDiv_eq_add ρ (m + h) m m', add_sub_cancel_left]
    linarith

end Incognita.P015
