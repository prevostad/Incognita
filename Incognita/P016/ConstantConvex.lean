/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.Alternative
public import Incognita.P013.Gain

/-! # P016, lem:convex: the constant is convex

Proof of `Incognita.Statements.P016.constant_convex` [INC-P016, Lemma `lem:convex`], following the
paper: the programme `J_a` is jointly concave in the two weights
(`le_unitProgramme_convexComb`), and it exceeds `1` beyond `D_a(c)`
(`Incognita.P013.one_lt_unitProgramme`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- [INC-P016, proof of Lemma `lem:convex`] The programme `J_a` is concave in the pair of weights
`(x, c)` on `[0, ∞)²`, with values in `ℝ≥0∞`: it is an infimum of functions linear in `(x, c)`.
`Incognita.P013.le_unitProgramme_add` is the case `c = c'`. -/
lemma le_unitProgramme_convexComb (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ : ℝ)
    {s t x y c c' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hc' : 0 ≤ c') :
    ENNReal.ofReal s * unitProgramme 𝓕 l P P' μ x c +
        ENNReal.ofReal t * unitProgramme 𝓕 l P P' μ y c' ≤
      unitProgramme 𝓕 l P P' μ (s * x + t * y) (s * c + t * c') := by
  refine le_iInf₂ fun p hp ↦ ?_
  calc _ ≤ ENNReal.ofReal s * (ENNReal.ofReal x * klDiv P p.1 + ENNReal.ofReal c * klDiv P' p.2) +
        ENNReal.ofReal t * (ENNReal.ofReal y * klDiv P p.1 + ENNReal.ofReal c' * klDiv P' p.2) := by
        gcongr <;> exact iInf₂_le p hp
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hs,
          ENNReal.ofReal_mul ht, ENNReal.ofReal_mul hs, ENNReal.ofReal_mul ht]
        ring

/-- [INC-P016, Lemma `lem:convex`] For a suboptimal arm `a`, the constant `c ↦ D_a(c)` is convex on
`[0, ∞)`. The hypotheses `_hK`, `_h𝓕`, `_hL`, `_hν'` and `[MeasurableSingletonClass α]` are not used
(frozen type). -/
@[nolint unusedArguments]
theorem constant_convex {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (_h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (_hν' : ν' ∈ unitBandits α)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    ConvexOn ℝ (Set.Ici 0) (unitArmConstant 𝓕 L ν ν' a) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have : Nonempty α := ⟨a⟩
  obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a := ⟨⟨ν a, inferInstance⟩, rfl⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hcross : ∀ {c x : ℝ}, unitArmConstant 𝓕 L ν ν' a c < x →
      0 < x ∧ 1 ≤ unitProgramme 𝓕 (L a) (ν a) (ν' a) (bestMean ν) x c := fun {c x} hx ↦ by
    refine ⟨lt_of_le_of_lt (Real.sInf_nonneg fun _ (h : _ ∧ _) ↦ h.1.le) hx, ?_⟩
    rw [unitArmConstant, ← hP] at hx
    rw [← hP]
    exact (P013.one_lt_unitProgramme 𝓕 (L a) (ν' a) hPm (hP ▸ ha) (P008.bestMean_le_one hν) hx).le
  refine ⟨convex_Ici 0, fun c hc c' hc' s t hs ht hst ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨hx, h1⟩ := hcross (lt_add_of_pos_right (unitArmConstant 𝓕 L ν ν' a c) hε)
  obtain ⟨hy, h2⟩ := hcross (lt_add_of_pos_right (unitArmConstant 𝓕 L ν ν' a c') hε)
  simp only [smul_eq_mul]
  have hle : 1 ≤ unitProgramme 𝓕 (L a) (ν a) (ν' a) (bestMean ν)
      (s * (unitArmConstant 𝓕 L ν ν' a c + ε) + t * (unitArmConstant 𝓕 L ν ν' a c' + ε))
      (s * c + t * c') := by
    refine le_trans ?_ (le_unitProgramme_convexComb 𝓕 _ _ _ _ hs ht hx.le hy.le hc hc')
    calc (1 : ℝ≥0∞) = ENNReal.ofReal s * 1 + ENNReal.ofReal t * 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]
      _ ≤ _ := by gcongr
  have heq : s * (unitArmConstant 𝓕 L ν ν' a c + ε) + t * (unitArmConstant 𝓕 L ν ν' a c' + ε) =
      s * unitArmConstant 𝓕 L ν ν' a c + t * unitArmConstant 𝓕 L ν ν' a c' + ε := by
    linear_combination ε * hst
  rw [heq] at hle
  refine P013.unitDriftConstant_le ?_ hle
  rw [← heq]
  rcases hs.eq_or_lt with h | h
  · rw [← h] at hst ⊢
    rw [zero_add] at hst
    rw [hst]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)

end Incognita.P016
