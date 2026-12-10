/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Criteria
public import Incognita.P002.Order

/-! # P002: Bernoulli laws gain nothing over the mean gap

Proof of [INC-P002, prop:bernoulli] (`bernoulli_no_gain`): when `{0, 1} ⊆ S` and `ν_a`, `ν'_a`
are carried by `{0, 1}`, their KL projections `Q⋆`, `Q'⋆` are also carried by `{0, 1}`
(`isKLProj_eq_zero_of_eq_zero`), where every IPM is bounded by the mean gap, so
`d(Q⋆, Q'⋆) ≤ L_a` and `D^d_a(c) = D^mean_a(c)` for every `c ≥ 0`.

The hypotheses `K ≥ 2` (`_hK`) and `|S| ≥ 2` (`_hS2`) are not used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- For two probability vectors on `S` carried by `{0, 1}`, every IPM is at most the mean gap. -/
private lemma ipm_le_abs_vecMean_sub_of_zero_one {S : Finset ℝ} {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {y₀ y₁ : S} (hy₀ : (y₀ : ℝ) = 0) (hy₁ : (y₁ : ℝ) = 1)
    {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S)
    (hq01 : ∀ y : S, (y : ℝ) ≠ 0 → (y : ℝ) ≠ 1 → q y = 0)
    (hq'01 : ∀ y : S, (y : ℝ) ≠ 0 → (y : ℝ) ≠ 1 → q' y = 0) :
    ipm 𝓕 q q' ≤ |vecMean q - vecMean q'| := by
  have hyne : y₀ ≠ y₁ := fun h ↦ by have := congrArg Subtype.val h; linarith
  have hsum2 : ∀ g : S → ℝ, (∀ y : S, y ≠ y₀ → y ≠ y₁ → g y = 0) →
      ∑ y : S, g y = g y₀ + g y₁ := fun g hg ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hyne.symm, Finset.mem_univ y₁⟩),
      Finset.sum_eq_zero fun z hz ↦ hg z
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz),
      add_zero]
  have hq01' : ∀ y : S, y ≠ y₀ → y ≠ y₁ → q y = 0 := fun y h0 h1 ↦
    hq01 y (fun h ↦ h0 (Subtype.ext (h.trans hy₀.symm)))
      (fun h ↦ h1 (Subtype.ext (h.trans hy₁.symm)))
  have hq'01' : ∀ y : S, y ≠ y₀ → y ≠ y₁ → q' y = 0 := fun y h0 h1 ↦
    hq'01 y (fun h ↦ h0 (Subtype.ext (h.trans hy₀.symm)))
      (fun h ↦ h1 (Subtype.ext (h.trans hy₁.symm)))
  have hmq : vecMean q = q y₁ := by
    rw [vecMean, hsum2 _ fun y h0 h1 ↦ by rw [hq01' y h0 h1, zero_mul], hy₀, hy₁]; ring
  have hmq' : vecMean q' = q' y₁ := by
    rw [vecMean, hsum2 _ fun y h0 h1 ↦ by rw [hq'01' y h0 h1, zero_mul], hy₀, hy₁]; ring
  have h1q : q y₀ + q y₁ = 1 := (hsum2 q hq01').symm.trans hq.2
  have h1q' : q' y₀ + q' y₁ = 1 := (hsum2 q' hq'01').symm.trans hq'.2
  have : Nonempty 𝓕 := h𝓕.1.to_subtype
  refine ciSup_le fun f ↦ ?_
  have hsf : ∑ y : S, (f : S → ℝ) y * (q y - q' y) =
      ((f : S → ℝ) y₁ - (f : S → ℝ) y₀) * (q y₁ - q' y₁) := by
    rw [hsum2 _ fun y h0 h1 ↦ by rw [hq01' y h0 h1, hq'01' y h0 h1, sub_self, mul_zero]]
    linear_combination (f : S → ℝ) y₀ * (h1q - h1q')
  have hf1 : |(f : S → ℝ) y₁ - (f : S → ℝ) y₀| ≤ 1 := by
    have h0 := h𝓕.2 f f.property y₀
    have h1 := h𝓕.2 f f.property y₁
    exact abs_le.2 ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
  rw [hsf, abs_mul, hmq, hmq']
  exact mul_le_of_le_one_left (abs_nonneg _) hf1

/-- [INC-P002, prop:bernoulli] For laws carried by `{0, 1}`, every distance with the mean property
has the constant of the mean gap. -/
theorem bernoulli_no_gain
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    (hν'a : (ν' a)[id] ≤ bestMean ν + L a) (h01 : {0, 1} ⊆ S)
    (hνa : ν a ({0, 1} : Set ℝ)ᶜ = 0) (hν'a01 : ν' a ({0, 1} : Set ℝ)ᶜ = 0)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (hM : HasMeanProperty 𝓕) :
    ∀ c : ℝ, 0 ≤ c → armConstant (𝓕) L ν ν' a c = armConstant (meanClass S) L ν ν' a c := by
  intro c hc
  have := hν.1
  have := hν'.1
  have hr := lawVec_mem_probVecs (hν.2 a)
  have hr' := lawVec_mem_probVecs (hν'.2 a)
  have hle := order_le_mean hK hS hS2 hSne hL hν hν' ha hmax h𝓕 hM c hc
  have h1S : (1 : ℝ) ∈ S := h01 (by simp)
  have h0S : (0 : ℝ) ∈ S := h01 (by simp)
  set y₀ : S := ⟨0, h0S⟩
  set y₁ : S := ⟨1, h1S⟩
  have hmax1 : S.max' hSne = 1 :=
    le_antisymm (hS _ (S.max'_mem hSne)).2 (S.le_max' 1 h1S)
  have hμ1 : bestMean ν < 1 := hmax1 ▸ hmax
  obtain ⟨Q, hQ⟩ := exists_isKLProj hr (y₁ := y₁) hμ1.le
  obtain ⟨Q', hQ'⟩ := exists_isKLProj hr' (ℓ := bestMean ν - L a) (y₁ := y₁) (by
    change bestMean ν - L a ≤ 1; linarith [hL a])
  rcases hc.eq_or_lt with rfl | hcpos
  · -- `c = 0`: both programmes equal `x K_0`.
    have hprog : ∀ x : ℝ, programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x 0 =
        programme (meanClass S) (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x 0 := by
      intro x
      have hpm := programme_meanClass hr hr' (hL a).le
        (by rw [← integral_id_eq_vecMean (hν.2 a)]; exact ha.le)
        (by rw [← integral_id_eq_vecMean (hν'.2 a)]; exact hν'a)
        (vecKs_ne_top (b := 1) (y₁ := y₁) rfl hr hμ1)
        (vecKs_ne_top (b := 1) (y₁ := y₁) rfl hr' (by linarith [hL a])) x 0
      rw [hpm, ENNReal.ofReal_zero, zero_mul, add_zero]
      refine le_antisymm ?_ (mul_vecKs_le_programme _ _ _ _ _ _ _)
      have hpair : (Q, Q) ∈ altPairs 𝓕 (L a) (bestMean ν) :=
        ⟨hQ.1, hQ.1, hQ.2.1, by rw [ipm_self]; exact (hL a).le⟩
      have h1 := programme_le (r := lawVec S (ν a)) (r' := lawVec S (ν' a)) x 0 hpair
      rwa [ENNReal.ofReal_zero, zero_mul, add_zero, ← vecKs_eq_of_isKLProj hQ] at h1
    simp only [armConstant, driftConstant, hprog]
  · by_cases hcK : ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1
    · refine le_antisymm hle (not_lt.1 ?_)
      rw [criteria_gain_over_mean hK hS hS2 hSne hL hν hν' ha hmax h𝓕 hM hν'a hcpos hcK Q Q' hQ hQ']
      have hzero : ∀ {P : Measure ℝ}, P ({0, 1} : Set ℝ)ᶜ = 0 →
          ∀ y : S, (y : ℝ) ≠ 0 → (y : ℝ) ≠ 1 → lawVec S P y = 0 := fun hP y h0 h1 ↦ by
        have hsub : ({(y : ℝ)} : Set ℝ) ⊆ ({0, 1} : Set ℝ)ᶜ := by
          intro x hx; simp [Set.mem_singleton_iff.1 hx, h0, h1]
        rw [lawVec, measure_mono_null hsub hP, ENNReal.toReal_zero]
      have hKpos : 0 < vecKs S (lawVec S (ν a)) (bestMean ν) := vecKs_lawVec_pos hS hν ha
      have hKfin : vecKs S (lawVec S (ν a)) (bestMean ν) ≠ ∞ :=
        vecKs_ne_top (b := 1) (y₁ := y₁) rfl hr hμ1
      have hQ01 : ∀ y : S, (y : ℝ) ≠ 0 → (y : ℝ) ≠ 1 → Q y = 0 := fun y h0 h1 ↦
        isKLProj_eq_zero_of_eq_zero (fun z hz ↦ (hS z hz).2) (y₁ := y₁) rfl hr hQ hKpos hKfin
          (hzero hνa y h0 h1) (fun h ↦ h1 (congrArg Subtype.val h))
      have hmQ : vecMean Q = bestMean ν := vecMean_eq_of_isKLProj hr hQ hKpos hKfin
      have hQ'01 : (∀ y : S, (y : ℝ) ≠ 0 → (y : ℝ) ≠ 1 → Q' y = 0) ∧
          |vecMean Q - vecMean Q'| ≤ L a := by
        rcases eq_or_ne (vecKs S (lawVec S (ν' a)) (bestMean ν - L a)) 0 with h0 | hpos
        · have hge : bestMean ν - L a ≤ vecMean (lawVec S (ν' a)) := by
            by_contra hlt
            exact (vecKs_pos hS hr' (not_le.1 hlt)).ne' h0
          have hQ'eq : Q' = lawVec S (ν' a) := eq_of_isKLProj hS (fun z hz ↦ (hS z hz).2)
            (y₁ := y₁) rfl hr' (by linarith [hL a]) hQ' (isKLProj_self hr' hge)
          refine ⟨fun y hy0 hy1 ↦ hQ'eq ▸ hzero hν'a01 y hy0 hy1, ?_⟩
          rw [← integral_id_eq_vecMean (hν'.2 a)] at hge
          rw [hmQ, hQ'eq, ← integral_id_eq_vecMean (hν'.2 a)]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hK'fin : vecKs S (lawVec S (ν' a)) (bestMean ν - L a) ≠ ∞ :=
            vecKs_ne_top (b := 1) (y₁ := y₁) rfl hr' (by linarith [hL a])
          have hmQ' := vecMean_eq_of_isKLProj hr' hQ' (pos_iff_ne_zero.2 hpos) hK'fin
          refine ⟨fun y hy0 hy1 ↦ isKLProj_eq_zero_of_eq_zero (fun z hz ↦ (hS z hz).2)
            (y₁ := y₁) rfl hr' hQ' (pos_iff_ne_zero.2 hpos) hK'fin (hzero hν'a01 y hy0 hy1)
            (fun h ↦ hy1 (congrArg Subtype.val h)), ?_⟩
          rw [hmQ, hmQ', show bestMean ν - (bestMean ν - L a) = L a by ring, abs_of_pos (hL a)]
      exact not_lt.2 ((ipm_le_abs_vecMean_sub_of_zero_one h𝓕 (y₀ := y₀) (y₁ := y₁) rfl rfl
        hQ.1 hQ'.1 hQ01 hQ'01.1).trans hQ'01.2)
    · have hm0 : armConstant (meanClass S) L ν ν' a c = 0 := by
        have h := order_mean hK hS hS2 hSne hL hν hν' ha hmax hν'a c hcpos.le
        rw [tsub_eq_zero_of_le (not_lt.1 hcK), ENNReal.zero_div, ENNReal.ofReal_eq_zero] at h
        exact le_antisymm h (driftConstant_nonneg _ _ _ _ _ _)
      exact le_antisymm hle (hm0.le.trans (driftConstant_nonneg _ _ _ _ _ _))

end Incognita.P002
