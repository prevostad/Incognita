/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Criteria
public import Incognita.P002.Order
public import Incognita.TransferBandits.LawDriftLR

/-! # P002: `W₁` gains nothing without drift

Proof of [INC-P002, prop:w1] (`w1_no_gain`): when `ν'_a = ν_a`, the two projections `Q⋆` (level
`μ⋆`) and `Q'⋆` (level `μ⋆ - L_a`) of the same law are in likelihood-ratio order
(`apply_mul_apply_le_of_isKLProj`), so `W₁(Q⋆, Q'⋆) ≤ m(Q⋆) - m(Q'⋆) ≤ L_a`
(`ipm_w1Class_le_of_lr`), and `criteria_gain_over_mean` gives `D^W₁_a(c) = D^mean_a(c)` for
`c > 0` with `c K'_0 < 1`; the cases `c = 0` and `c K'_0 ≥ 1` are those of `bernoulli_no_gain`.

The hypothesis `K ≥ 2` (`hK`) is only passed on to `order_le_mean` and `criteria_gain_over_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, prop:w1] Without drift on arm `a`, `W₁` has the constant of the mean gap. -/
theorem w1_no_gain
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    (hsame : ν' a = ν a) :
    ∀ c : ℝ, 0 ≤ c → armConstant (w1Class S) L ν ν' a c = armConstant (meanClass S) L ν ν' a c := by
  intro c hc
  have := hν.1
  have := hν'.1
  set μ := bestMean ν
  set r := lawVec S (ν a) with hr_def
  have hr : r ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hr' : lawVec S (ν' a) = r := by rw [hr_def, hsame]
  have hLa := hL a
  set b := S.max' hSne
  set y₁ : S := ⟨b, S.max'_mem hSne⟩
  have hy₁ : (y₁ : ℝ) = b := rfl
  have hSb : ∀ y ∈ S, y ≤ b := fun y hy ↦ S.le_max' y hy
  have hrμ : vecMean r < μ := by rw [hr_def, ← integral_id_eq_vecMean (hν.2 a)]; exact ha
  have hν'a : (ν' a)[id] ≤ μ + L a := by rw [hsame]; linarith
  have h𝓕 : IsTestClass (w1Class S) := w1Class_isTestClass
  have hM : HasMeanProperty (w1Class S) := fun q _ q' _ ↦ abs_vecMean_sub_le_ipm_w1Class hS q q'
  have hle := order_le_mean hK hS hS2 hSne hL hν hν' ha hmax h𝓕 hM c hc
  obtain ⟨Q, hQ⟩ := exists_isKLProj hr (y₁ := y₁) hmax.le
  obtain ⟨Q', hQ'⟩ := exists_isKLProj hr (y₁ := y₁) (ℓ := μ - L a) (by linarith)
  have hKfin : vecKs S r μ ≠ ∞ := vecKs_ne_top hy₁ hr hmax
  have hK'fin : vecKs S r (μ - L a) ≠ ∞ := vecKs_ne_top hy₁ hr (by linarith)
  rcases hc.eq_or_lt with rfl | hcpos
  · -- `c = 0`: both programmes equal `x K_0`
    have hprog : ∀ x : ℝ, programme (w1Class S) (L a) r (lawVec S (ν' a)) μ x 0 =
        programme (meanClass S) (L a) r (lawVec S (ν' a)) μ x 0 := by
      intro x
      have hpm := programme_meanClass hr (hr' ▸ hr) hLa.le
        (by rw [← integral_id_eq_vecMean (hν.2 a)]; exact ha.le)
        (by rw [← integral_id_eq_vecMean (hν'.2 a)]; exact hν'a) hKfin (hr' ▸ hK'fin) x 0
      rw [hpm, ENNReal.ofReal_zero, zero_mul, add_zero]
      refine le_antisymm ?_ (mul_vecKs_le_programme _ _ _ _ _ _ _)
      have hpair : (Q, Q) ∈ altPairs (w1Class S) (L a) μ :=
        ⟨hQ.1, hQ.1, hQ.2.1, by rw [ipm_self]; exact hLa.le⟩
      have h1 := programme_le (r := r) (r' := lawVec S (ν' a)) x 0 hpair
      rwa [ENNReal.ofReal_zero, zero_mul, add_zero, ← vecKs_eq_of_isKLProj hQ] at h1
    change sInf {x | 0 < x ∧ 1 ≤ programme (w1Class S) (L a) r (lawVec S (ν' a)) μ x 0} =
      sInf {x | 0 < x ∧ 1 ≤ programme (meanClass S) (L a) r (lawVec S (ν' a)) μ x 0}
    simp only [hprog]
  · by_cases hcK : ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (μ - L a) < 1
    · refine le_antisymm hle (not_lt.1 ?_)
      rw [criteria_gain_over_mean hK hS hS2 hSne hL hν hν' ha hmax h𝓕 hM hν'a hcpos hcK Q Q' hQ
        (hr' ▸ hQ')]
      have hmQ : vecMean Q = μ := vecMean_eq_of_isKLProj hr hQ (vecKs_pos hS hr hrμ) hKfin
      have hW := ipm_w1Class_le_of_lr hQ.1 hQ'.1
        (apply_mul_apply_le_of_isKLProj hS hSb hy₁ hr hLa hrμ hmax hQ hQ')
      exact not_lt.2 (by linarith [hQ'.2.1])
    · have hm0 : armConstant (meanClass S) L ν ν' a c = 0 := by
        have h := order_mean hK hS hS2 hSne hL hν hν' ha hmax hν'a c hcpos.le
        rw [tsub_eq_zero_of_le (not_lt.1 hcK), ENNReal.zero_div, ENNReal.ofReal_eq_zero] at h
        exact le_antisymm h (driftConstant_nonneg _ _ _ _ _ _)
      exact le_antisymm hle (hm0.le.trans (driftConstant_nonneg _ _ _ _ _ _))

end Incognita.P002
