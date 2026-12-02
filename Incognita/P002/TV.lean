/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Criteria
public import Incognita.TransferBandits.LawDriftTV
public import Incognita.TransferBandits.LawDriftTilt

/-! # P002: the total variation between the projections and strict gain

Proofs of [INC-P002, prop:tv (a)] (`tv_projections`), [INC-P002, prop:tv (b)]
(`tv_strict_gain`) and [INC-P002, prop:tv (c)] (`tv_strict_gain_self`).

For `tv_projections`: when `K'_0 > 0` the projection `Q'⋆` has mean exactly `μ⋆ - L_a`, so the
projections are `L_a` apart in mean, and the total variation is at least `L_a / (x_max - x_min)`,
with equality only if `Q⋆` and `Q'⋆` agree strictly inside `(x_min, x_max)`. For `tv_strict_gain`:
either `x_max - x_min < 1` or an interior discrepancy makes `TV(Q⋆, Q'⋆) > L_a`, and
`criteria_gain_over_mean` gives `D^TV_a(c) < D^mean_a(c)`. For `tv_strict_gain_self`: both
projections are tilts of `ν_a` (`exists_mul_eq_of_isKLProj`), with parameters `λ` at `μ⋆` and
`λ'` at `μ⋆ - L_a`; equal values at two distinct atoms of `ν_a` would force `λ = λ'` and then
`λ' L_a = 0`, so the projections differ at one of the two interior atoms, and `tv_strict_gain`
applies.

The hypotheses `K ≥ 2` (`_hK`), `S ⊆ [0,1]` (`_hS`), the target instance being carried by `S`
(`_hν`) and `μ_a < μ⋆` (`_ha`) are not used in `tv_projections`; `K ≥ 2` (`_hK`) is not used in
`tv_strict_gain` nor in `tv_strict_gain_self`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, prop:tv (a)] If `K'_0 > 0`, then `L_a / (x_max - x_min) ≤ TV(Q⋆, Q'⋆)`, and equality
forces `Q⋆(y) = Q'⋆(y)` at every `y` of `S` other than `x_min` and `x_max`. -/
theorem tv_projections
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (_hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (_ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    (hK'0 : 0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a)) :
    ∀ Q Q' : S → ℝ, IsKLProj (lawVec S (ν a)) (bestMean ν) Q →
      IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' →
      L a / (S.max' hSne - S.min' hSne) ≤ ipm (tvClass S) Q Q' ∧
        (ipm (tvClass S) Q Q' = L a / (S.max' hSne - S.min' hSne) →
          ∀ y : S, (y : ℝ) ≠ S.min' hSne → (y : ℝ) ≠ S.max' hSne → Q y = Q' y) := by
  intro Q Q' hQ hQ'
  have := hν'.1
  have hr' := lawVec_mem_probVecs (hν'.2 a)
  have hy₁ : ((⟨S.max' hSne, S.max'_mem hSne⟩ : S) : ℝ) = S.max' hSne := rfl
  have hm' := vecMean_eq_of_isKLProj hr' hQ' hK'0
    (vecKs_ne_top hy₁ hr' (by linarith [hL a]))
  have hSI : ∀ y ∈ S, y ∈ Set.Icc (S.min' hSne) (S.max' hSne) :=
    fun y hy ↦ ⟨S.min'_le y hy, S.le_max' y hy⟩
  have hw : 0 < S.max' hSne - S.min' hSne := sub_pos.2 (S.min'_lt_max'_of_card (by omega))
  have hgap : L a ≤ vecMean Q - vecMean Q' := by rw [hm']; linarith [hQ.2.1]
  have hle := vecMean_sub_le_mul_ipm_tvClass hSI hQ.1 hQ'.1
  refine ⟨(div_le_iff₀ hw).2 (by rw [mul_comm]; linarith), fun heq y hy₀ hy₁ ↦ ?_⟩
  have hTV : (S.max' hSne - S.min' hSne) * ipm (tvClass S) Q Q' = L a := by
    rw [heq]
    field_simp
  exact eq_of_vecMean_sub_eq_mul_ipm_tvClass hSI hQ.1 hQ'.1 (le_antisymm hle (by linarith))
    hy₀ hy₁

/-- [INC-P002, prop:tv (b)] Total variation beats the mean as soon as `x_max - x_min < 1` or the
projections differ at an interior atom. -/
theorem tv_strict_gain
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    (hK'0 : 0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a)) :
    ∀ Q Q' : S → ℝ, IsKLProj (lawVec S (ν a)) (bestMean ν) Q →
      IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' →
      (S.max' hSne - S.min' hSne < 1 ∨
        ∃ y : S, S.min' hSne < y ∧ (y : ℝ) < S.max' hSne ∧ Q y ≠ Q' y) →
      ∀ c : ℝ, 0 < c → ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 →
        armConstant (tvClass S) L ν ν' a c < armConstant (meanClass S) L ν ν' a c := by
  intro Q Q' hQ hQ' hcond c hc hcK
  have := hν'.1
  have hν'a : (ν' a)[id] ≤ bestMean ν + L a := by
    have hlt : vecMean (lawVec S (ν' a)) < bestMean ν - L a := by
      by_contra hge
      exact hK'0.ne' (vecKs_eq_zero (lawVec_mem_probVecs (hν'.2 a)) (not_lt.1 hge))
    rw [integral_id_eq_vecMean (hν'.2 a)]
    linarith [hL a]
  rw [criteria_gain_over_mean hK hS hS2 hSne hL hν hν' ha hmax tvClass_isTestClass
    (hasMeanProperty_tvClass hS) hν'a hc hcK Q Q' hQ hQ']
  obtain ⟨hle, heq⟩ := tv_projections hK hS hS2 hSne hL hν hν' ha hmax hK'0 Q Q' hQ hQ'
  have hw0 : 0 < S.max' hSne - S.min' hSne := sub_pos.2 (S.min'_lt_max'_of_card (by omega))
  have hw1 : S.max' hSne - S.min' hSne ≤ 1 := by
    linarith [(hS _ (S.max'_mem hSne)).2, (hS _ (S.min'_mem hSne)).1]
  rcases hcond with hwlt | ⟨y, hy0, hy1, hyne⟩
  · exact ((lt_div_iff₀ hw0).2 (by nlinarith [hL a])).trans_le hle
  · have hdiv : L a ≤ L a / (S.max' hSne - S.min' hSne) :=
      (le_div_iff₀ hw0).2 (by nlinarith [hL a])
    refine hdiv.trans_lt (lt_of_le_of_ne hle fun h ↦ hyne (heq h.symm y hy0.ne' hy1.ne))

/-- [INC-P002, prop:tv (c)] Without drift, total variation beats the mean as soon as `ν_a` charges
two interior points. -/
theorem tv_strict_gain_self
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    (hK'0 : 0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a))
    (hsame : ν' a = ν a)
    (htwo : ∃ y z : ℝ, y ≠ z ∧ S.min' hSne < y ∧ y < S.max' hSne ∧
      S.min' hSne < z ∧ z < S.max' hSne ∧ 0 < ν a {y} ∧ 0 < ν a {z}) :
    ∀ c : ℝ, 0 < c → ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 →
      armConstant (tvClass S) L ν ν' a c < armConstant (meanClass S) L ν ν' a c := by
  intro c hc hcK
  have := hν.1
  set μ := bestMean ν
  set r := lawVec S (ν a) with hr_def
  have hr : r ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hr' : lawVec S (ν' a) = r := by rw [hr_def, hsame]
  set b := S.max' hSne
  set y₁ : S := ⟨b, S.max'_mem hSne⟩
  have hy₁ : (y₁ : ℝ) = b := rfl
  have hSb : ∀ y ∈ S, y ≤ b := fun y hy ↦ S.le_max' y hy
  have hlt : vecMean r < μ - L a := by
    by_contra hge
    rw [hr'] at hK'0
    exact hK'0.ne' (vecKs_eq_zero hr (not_lt.1 hge))
  have hLa := hL a
  obtain ⟨Q, hQ⟩ := exists_isKLProj hr (y₁ := y₁) hmax.le
  obtain ⟨Q', hQ'⟩ := exists_isKLProj hr (y₁ := y₁) (ℓ := μ - L a) (by linarith)
  obtain ⟨t, ht, -, hQt⟩ := exists_mul_eq_of_isKLProj hS hSb hy₁ hr (by linarith) hmax hQ
  obtain ⟨t', ht', -, hQt'⟩ :=
    exists_mul_eq_of_isKLProj hS hSb hy₁ hr hlt (by linarith) hQ'
  -- an atom `y` of `ν_a` is a point of `S` with `r(y) > 0`
  have hatom : ∀ y : ℝ, 0 < ν a {y} → ∃ hy : y ∈ S, 0 < r ⟨y, hy⟩ := fun y hy ↦ by
    have hyS : y ∈ S := by
      by_contra hyS
      have hle : ν a {y} ≤ ν a (↑S : Set ℝ)ᶜ :=
        measure_mono (Set.singleton_subset_iff.2 (by simpa using hyS))
      rw [hν.2 a] at hle
      exact hy.ne' (le_antisymm hle zero_le)
    exact ⟨hyS, ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)⟩
  -- at an atom where the two projections agree, the two weights agree
  have hweq : ∀ x : S, 0 < r x → Q x = Q' x →
      t * ((x : ℝ) - μ) = t' * ((x : ℝ) - (μ - L a)) := fun x hx hQQ ↦ by
    have hQx : Q' x ≠ 0 := fun h0 ↦ by
      rw [← hQt x, hQQ, h0, zero_mul] at hx; exact lt_irrefl 0 hx
    have h := (hQt x).trans (hQt' x).symm
    rw [hQQ] at h
    linarith [mul_left_cancel₀ hQx h]
  obtain ⟨y, z, hyz, hy0, hy1, hz0, hz1, hνy, hνz⟩ := htwo
  obtain ⟨hyS, hry⟩ := hatom y hνy
  obtain ⟨hzS, hrz⟩ := hatom z hνz
  have hdiff : ∃ x : S, S.min' hSne < x ∧ (x : ℝ) < S.max' hSne ∧ Q x ≠ Q' x := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have h1 := hweq ⟨y, hyS⟩ hry (hall ⟨y, hyS⟩ hy0 hy1)
    have h2 := hweq ⟨z, hzS⟩ hrz (hall ⟨z, hzS⟩ hz0 hz1)
    simp only at h1 h2
    have htt : t = t' := by
      have hm : (t - t') * (y - z) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) hyz
    subst htt
    have : t * L a = 0 := by linear_combination -h1
    exact (mul_pos ht hLa).ne' this
  exact tv_strict_gain hK hS hS2 hSne hL hν hν' ha hmax hK'0 Q Q' hQ (hr' ▸ hQ')
    (Or.inr hdiff) c hc hcK

end Incognita.P002
