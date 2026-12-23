/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.HatFunctions
public import Incognita.P013.Projection

/-! # P013: a strict loss on the grid

[INC-P013, Lemma `lem:strict-loss`]. For a point `x` strictly inside the cell `[u, v]` of the grid,
the divergence of the rounded law of `δ_x` to the laws on the grid of mean at least `μ₁` is less
than `𝒦_inf(δ_x, μ₁)`.

The law `p δ_y + (1 - p) δ_1` with `p = (1 - μ₁) / (1 - y)` has mean `μ₁` and is at divergence at
most `log ((1 - y) / (1 - μ₁))` of `δ_y` (`exists_competitor_dirac`); it gives `𝒦_inf(δ_x, μ₁)` at
`y = x`. The competitor of the paper on the grid is the mixture of those at `y = u` and `y = v` with
the weights `1 - θ` and `θ` of the rounded law, and its cost is bounded by joint convexity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

/-- [INC-P013, proof of Lemma `lem:strict-loss`] The competitor `p δ_y + (1 - p) δ_1` of mean `μ₁`,
with `p = (1 - μ₁) / (1 - y)`. -/
lemma exists_competitor_dirac {y μ₁ : ℝ} (hy : y ∈ Set.Icc 0 μ₁) (hμ₁ : μ₁ < 1) :
    ∃ Q ∈ unitIntervalLaws, (Q : Measure ℝ)[id] = μ₁ ∧ (Q : Measure ℝ) {y, 1}ᶜ = 0 ∧
      klDiv (Measure.dirac y) Q ≤ ENNReal.ofReal (Real.log ((1 - y) / (1 - μ₁))) := by
  have h1y : 0 < 1 - y := by linarith [hy.2]
  have h1μ : 0 < 1 - μ₁ := by linarith
  set p : ℝ≥0 := ⟨(1 - μ₁) / (1 - y), (div_pos h1μ h1y).le⟩ with hp
  have hpr : (p : ℝ) = (1 - μ₁) / (1 - y) := rfl
  have hp0 : 0 < p := NNReal.coe_pos.1 (div_pos h1μ h1y)
  have hp1 : p ≤ 1 := NNReal.coe_le_coe.1 ((div_le_one h1y).2 (by linarith [hy.2]))
  have hyI : diracProba y ∈ unitIntervalLaws :=
    mem_unitIntervalLaws_iff.2 ((ae_dirac_iff measurableSet_Icc).2 ⟨hy.1, by linarith⟩)
  obtain ⟨Q, hQ, hQe, hQm⟩ := exists_mem_unitIntervalLaws_mix hyI
    diracProba_one_mem_unitIntervalLaws (add_tsub_cancel_of_le hp1)
  change (Q : Measure ℝ) = p • Measure.dirac y + (1 - p) • Measure.dirac 1 at hQe
  change (Q : Measure ℝ)[id] = (p : ℝ) * (Measure.dirac y)[id] +
    ((1 - p : ℝ≥0) : ℝ) * (Measure.dirac (1 : ℝ))[id] at hQm
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · rw [hQm, integral_dirac, integral_dirac, NNReal.coe_sub hp1, hpr, NNReal.coe_one, id, id]
    field_simp
    ring
  · rw [hQe]
    simp
  · refine (klDiv_le_ofReal_neg_log_of_smul_le hp0
      (hQe ▸ Measure.le_add_right le_rfl)).trans_eq ?_
    rw [hpr, ← Real.log_inv, inv_div]

/-- [INC-P013, proof of Proposition `prop:dirac`] A law `Q` on `[0, 1]` has mass at most
`(1 - m(Q)) / (1 - x)` on `[0, x]`. -/
lemma measureReal_Iic_le {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) {x : ℝ}
    (hx : x < 1) : (Q : Measure ℝ).real (Set.Iic x) ≤ (1 - (Q : Measure ℝ)[id]) / (1 - x) := by
  have hid := integrable_id_of_mem_unitIntervalLaws hQ
  rw [le_div_iff₀ (sub_pos.2 hx)]
  calc (Q : Measure ℝ).real (Set.Iic x) * (1 - x)
      = ∫ y, (Set.Iic x).indicator (fun _ ↦ 1 - x) y ∂(Q : Measure ℝ) := by
        rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul]
    _ ≤ ∫ y, (1 - id y) ∂(Q : Measure ℝ) := by
        refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iic)
          ((integrable_const _).sub hid) ((mem_unitIntervalLaws_iff.1 hQ).mono fun y hy ↦ ?_)
        exact Set.indicator_apply_le' (fun h ↦ sub_le_sub_left (Set.mem_Iic.1 h) 1)
          (fun _ ↦ sub_nonneg.2 hy.2)
    _ = 1 - (Q : Measure ℝ)[id] := by
        rw [integral_sub (integrable_const _) hid, integral_const, probReal_univ, one_smul]

/-- [INC-P013, proofs of Lemma `lem:empty` and Proposition `prop:dirac`] Data processing for the
indicator of an event `A` of `P`-probability `1`: if `Q(A) ≤ r`, then `KL(P, Q) ≥ log (1 / r)`. -/
lemma ofReal_neg_log_le_klDiv {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} (hA : MeasurableSet A) (hPA : P.real A = 1) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hQA : Q.real A ≤ r) : ENNReal.ofReal (-Real.log r) ≤ klDiv P Q := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  calc ENNReal.ofReal (-Real.log r) = LMLExplore.klBer 1 r := by
        rw [LMLExplore.klBer_eq_ofReal_klBerReal h1 hr' ((LMLExplore.klBer_ne_top_iff h1 hr').2
          ⟨fun h ↦ absurd h hr.1.ne', fun _ ↦ rfl⟩), InformationTheory.klBerReal_one_left]
    _ ≤ LMLExplore.klBer 1 (Q.real A) := (LMLExplore.strictAntiOn_klBer h1).antitoneOn
        ⟨measureReal_nonneg, measureReal_le_one⟩ hr' hQA
    _ = LMLExplore.klBer (P.real A) (Q.real A) := by rw [hPA]
    _ ≤ klDiv P Q := LMLExplore.klBer_measureReal_le_klDiv hA

/-- [INC-P013, Lemma `lem:strict-loss`], the value of `𝒦_inf(δ_x, μ₁)`. -/
lemma kInfUpper_diracProba {x μ₁ : ℝ} (hx : x ∈ Set.Icc 0 μ₁) (hμ₁ : μ₁ < 1) :
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
      (diracProba x) μ₁ = ENNReal.ofReal (Real.log ((1 - x) / (1 - μ₁))) := by
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1μ : 0 < 1 - μ₁ := by linarith
  refine le_antisymm ?_ (le_kInfUpper_iff.2 fun Q hQ hQμ ↦ ?_)
  · obtain ⟨Q, hQ, hQm, -, hQK⟩ := exists_competitor_dirac hx hμ₁
    exact (kInfUpper_le hQ hQm.ge).trans hQK
  -- the mass at `x` of a law of mean at least `μ₁`
  have hmass : (Q : Measure ℝ).real {x} ≤ (1 - μ₁) / (1 - x) :=
    (measureReal_mono (Set.singleton_subset_iff.2 Set.self_mem_Iic)).trans
      ((measureReal_Iic_le hQ (by linarith)).trans (by gcongr))
  rw [← inv_div, Real.log_inv]
  exact ofReal_neg_log_le_klDiv (P := Measure.dirac x) (measurableSet_singleton x) (by simp)
    ⟨div_pos h1μ h1x, (div_le_one h1x).2 (by linarith [hx.2])⟩ hmass

/-- [INC-P013, sec:proof-fixed-grid] The rounded law of a point of a cell:
`δ_x ρ_M = (1 - θ) δ_u + θ δ_v`. -/
lemma roundLaw_dirac_eq {M i : ℕ} (hi : i < M) {a b : ℝ≥0} (hab : a + b = 1) :
    roundLaw M (Measure.dirac (((i : ℝ) + b) / M)) =
      a • Measure.dirac ((i : ℝ) / M) + b • Measure.dirac (((i : ℝ) + 1) / M) := by
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have := isProbabilityMeasure_roundLaw M (Measure.dirac (((i : ℝ) + b) / M))
  refine Measure.ext fun s hs ↦ (measureReal_eq_measureReal_iff).1 ?_
  have h := integral_roundLaw_dirac_div (f := s.indicator (1 : ℝ → ℝ))
    (measurable_one.indicator hs) hi (θ := (b : ℝ)) ⟨b.coe_nonneg, by linarith [a.coe_nonneg]⟩
  rw [← integral_indicator_one hs, h, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, show 1 - (b : ℝ) = a by linarith]
  by_cases h1 : (i : ℝ) / M ∈ s <;> by_cases h2 : ((i : ℝ) + 1) / M ∈ s <;>
    simp [measureReal_def, Measure.dirac_apply' _ hs, h1, h2]

/-- [INC-P013, Lemma `lem:strict-loss`] Rounding `δ_x`, for `x` strictly inside a cell of the grid,
strictly decreases the divergence to the laws of mean at least `μ₁`. -/
theorem grid_strict_loss {M j : ℕ} (hj : j + 2 ≤ M) {u v x θ μ₁ : ℝ} (hu : u = (j : ℝ) / M)
    (hv : v = ((j : ℝ) + 1) / M) (hx : x ∈ Set.Ioo u v) (hμ₁ : μ₁ ∈ Set.Ico v 1)
    (hθ : θ = (M : ℝ) * x - j) :
    unitGridKs M (Measure.dirac x) μ₁ ≤ ENNReal.ofReal
      ((1 - θ) * Real.log ((1 - u) / (1 - μ₁)) + θ * Real.log ((1 - v) / (1 - μ₁))) ∧
    (1 - θ) * Real.log ((1 - u) / (1 - μ₁)) + θ * Real.log ((1 - v) / (1 - μ₁)) <
      Real.log ((1 - x) / (1 - μ₁)) ∧
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
      (diracProba x) μ₁ = ENNReal.ofReal (Real.log ((1 - x) / (1 - μ₁))) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hu0 : 0 ≤ u := hu ▸ by positivity
  have h1μ : 0 < 1 - μ₁ := by linarith [hμ₁.2]
  have hx1 := hx.1
  have hx2 := hx.2
  have hv1 := hμ₁.1
  have hθ0 : 0 < θ := by
    rw [hu, div_lt_iff₀' hM] at hx1
    linarith
  have hθ1 : θ < 1 := by
    rw [hv, lt_div_iff₀' hM] at hx2
    linarith
  have hxθ : x = ((j : ℝ) + θ) / M := by rw [hθ]; field_simp; ring
  have hxuv : (1 - θ) * (1 - u) + θ * (1 - v) = 1 - x := by
    rw [hxθ, hu, hv]; field_simp; ring
  refine ⟨?_, ?_, kInfUpper_diracProba ⟨by linarith, by linarith⟩ hμ₁.2⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = 1 - θ := ⟨⟨1 - θ, by linarith⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ) = θ := ⟨⟨θ, hθ0.le⟩, rfl⟩
    have hab : a + b = 1 := NNReal.coe_injective (by
      rw [NNReal.coe_add, ha, hb, sub_add_cancel, NNReal.coe_one])
    obtain ⟨Q, hQ, hQm, hQc, hQK⟩ := exists_competitor_dirac ⟨hu0, by linarith⟩ hμ₁.2
    obtain ⟨R, hR, hRm, hRc, hRK⟩ := exists_competitor_dirac ⟨by linarith, hv1⟩ hμ₁.2
    obtain ⟨S, -, hSe, hSm⟩ := exists_mem_unitIntervalLaws_mix hQ hR hab
    have hgrid : ∀ i : ℕ, i ≤ M → (i : ℝ) / M ∈ unitGrid M := fun i hi ↦
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    have h1 : (1 : ℝ) ∈ unitGrid M := by simpa [hM.ne'] using hgrid M le_rfl
    have hum : u ∈ unitGrid M := hu ▸ hgrid j (by omega)
    have hvm : v ∈ unitGrid M := by
      rw [hv]
      exact_mod_cast hgrid (j + 1) (by omega)
    have hSc : (S : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 := by
      rw [hSe, add_apply, smul_apply, smul_apply,
        measure_mono_null (Set.compl_subset_compl.2 (Set.pair_subset hum h1)) hQc,
        measure_mono_null (Set.compl_subset_compl.2 (Set.pair_subset hvm h1)) hRc]
      simp
    rw [unitGridKs_eq_iInf]
    have hSμ : μ₁ ≤ (S : Measure ℝ)[id] := by
      rw [hSm, hQm, hRm, ← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
    refine (iInf₂_le S ⟨hSc, hSμ⟩).trans ?_
    have hr : roundLaw M (Measure.dirac x) = a • Measure.dirac u + b • Measure.dirac v := by
      rw [hxθ, hu, hv, ← hb]
      exact roundLaw_dirac_eq (by omega) hab
    have hlog : ∀ y : ℝ, y ≤ μ₁ → 0 ≤ Real.log ((1 - y) / (1 - μ₁)) := fun y hy ↦
      Real.log_nonneg ((one_le_div h1μ).2 (by linarith))
    rw [hr, hSe, ENNReal.ofReal_add (mul_nonneg (by linarith) (hlog u (by linarith)))
      (mul_nonneg hθ0.le (hlog v hv1)), ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_mul hθ0.le, ← ha, ← hb, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    exact (TauCeti.klDiv_smul_add_smul_smul_add_smul_le _ _).trans (by gcongr)
  · -- strict concavity of the logarithm
    have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (by linarith : 0 < 1 - u))
      (Set.mem_Ioi.2 (by linarith : 0 < 1 - v)) (by linarith) (sub_pos.2 hθ1) hθ0
      (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, hxuv] at h
    rw [Real.log_div (by linarith) h1μ.ne', Real.log_div (by linarith) h1μ.ne',
      Real.log_div (by linarith) h1μ.ne']
    linarith

end Incognita.P013
