/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf.Shift
public import Incognita.ForLML.InformationTheory.KullbackLeibler.Convex
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import Incognita.TransferBandits.Relations

/-! # P008: the constants and the alternative instance

Three lemmas of the proof of [INC-P008, Theorem `thm:main`], following the paper.

## Main statements

* `constants`: [INC-P008, Lemma `lem:constants`], the signs and finiteness of
  `𝒦_a = 𝒦_inf(ν_a, μ⋆)` and `𝒦'_a = 𝒦_inf(ν'_a, μ⋆ - L_a)`, from
  [INC-P006, Proposition `prop:kinf`].
* `window_alternative`: the frozen statement of [INC-P008, Lemma `lem:window`] (former name
  `exists_window`, a deprecated alias), a near-optimal law for `𝒦_inf(P, μ)` whose
  mean is in a window `(μ, μ + η)`: a mixture of `P` with a near-optimal law, by the convexity of
  the divergence in its second argument (`Incognita.klDiv_mix_le`).
* `exists_update`, `mem_of_update`, `mem_unitBandits_of_mem`: changing the arm `a` of a pair of a
  drift set.
* `exists_alternative`: [INC-P008, Lemma `lem:alternative`], the alternative pair, which changes
  the arm `a` only and stays in the drift set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits
  Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws integral_id_mem_Icc_of_mem_unitLaws klBer_le_dInf_unitLaws
  dInf_unitLaws_ne_top dInf_unitLaws_eq_top_of_one_le dInf_unitLaws_eq_zero_of_lt_integral
  dInf_unitLaws_le_ofReal_log mix_mem_unitLaws)

open scoped ENNReal

namespace Incognita.P008

variable {α : Type*} [Finite α] [MeasurableSpace α]

/-- The mean of each arm is at most the best mean. -/
lemma integral_id_le_bestMean (ν : Kernel α ℝ) (k : α) : (ν k)[id] ≤ bestMean ν :=
  le_ciSup (f := fun k ↦ (ν k)[id]) (Set.finite_range _).bddAbove k

omit [Finite α] in
/-- The best mean of an instance of `𝒫^K` with at least one arm is at most `1`. -/
lemma bestMean_le_one [Nonempty α] {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) : bestMean ν ≤ 1 :=
  ciSup_le fun k ↦ (integral_id_mem_Icc_of_mem_unitLaws
    (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν k)).2

omit [Finite α] in
/-- [INC-P008, Lemma `lem:constants`] Let `ν, ν' ∈ 𝒫^K`, `L > 0` and `a` a suboptimal arm of `ν`,
`𝒦_a = 𝒦_inf(ν_a, μ⋆)` and `𝒦'_a = 𝒦_inf(ν'_a, μ⋆ - L_a)`. Then `𝒦_a > 0`, `𝒦_a < ∞` if and only if
`μ⋆ < 1`, `𝒦'_a < ∞`, `𝒦'_a > 0` if `μ'_a < μ⋆ - L_a`, and `𝒦'_a = 0` if `μ'_a ≥ μ⋆ - L_a`. -/
lemma constants {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    {L : α → ℝ} (hL : ∀ k, 0 < L k) {a : α} (ha : (ν a)[id] < bestMean ν) :
    0 < dInf unitLaws (ν a) (bestMean ν) ∧
      (dInf unitLaws (ν a) (bestMean ν) < ⊤ ↔ bestMean ν < 1) ∧
      dInf unitLaws (ν' a) (bestMean ν - L a) ≠ ⊤ ∧
      ((ν' a)[id] < bestMean ν - L a → 0 < dInf unitLaws (ν' a) (bestMean ν - L a)) ∧
      (bestMean ν - L a ≤ (ν' a)[id] → dInf unitLaws (ν' a) (bestMean ν - L a) = 0) := by
  have : Nonempty α := ⟨a⟩
  have hPa := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a
  have hP'a := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν' a
  have h1 := bestMean_le_one hν
  have hlev : bestMean ν - L a < 1 := by linarith [hL a]
  -- `kl(p, μ) > 0` for `p < μ`, by Pinsker's inequality.
  have hpos : ∀ {P : Measure ℝ} {μ : ℝ}, P ∈ unitLaws → P[id] < μ → μ ≤ 1 →
      0 < dInf unitLaws P μ := fun {P μ} hP hpμ hμ1 ↦ by
    have hp := integral_id_mem_Icc_of_mem_unitLaws hP
    refine lt_of_lt_of_le ?_ ((LMLExplore.ofReal_two_mul_sq_le_klBer hp
      ⟨hp.1.trans hpμ.le, hμ1⟩).trans (klBer_le_dInf_unitLaws hP hpμ.le))
    exact ENNReal.ofReal_pos.2 (by nlinarith [sub_pos.2 hpμ])
  refine ⟨hpos hPa ha h1, ⟨fun h ↦ ?_, fun h ↦ (dInf_unitLaws_ne_top hPa h).lt_top⟩,
    dInf_unitLaws_ne_top hP'a hlev, fun h ↦ hpos hP'a h hlev.le, fun h ↦ ?_⟩
  · by_contra h'
    exact h.ne (dInf_unitLaws_eq_top_of_one_le _ (not_lt.1 h'))
  · rcases h.lt_or_eq with h | h
    · exact dInf_unitLaws_eq_zero_of_lt_integral hP'a h
    · refine nonpos_iff_eq_zero.1 ((dInf_unitLaws_le_ofReal_log hP'a h.ge hlev).trans ?_)
      rw [h, div_self (by linarith), Real.log_one, ENNReal.ofReal_zero]

/-- [INC-P008, Lemma `lem:window`] Let `P` be a law on `[0, 1]` and `m(P) ≤ μ < 1`, `η > 0`,
`ε > 0`. There is a law `Q` on `[0, 1]` with `μ < m(Q) < μ + η` and
`KL(P, Q) ≤ 𝒦_inf(P, μ) + ε`. -/
theorem window_alternative {P : Measure ℝ} (hP : P ∈ Incognita.BatchedBandits.unitLaws)
    {μ : ℝ} (hPμ : P[id] ≤ μ) (hμ : μ < 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ Q ∈ Incognita.BatchedBandits.unitLaws, μ < Q[id] ∧ Q[id] < μ + η ∧
      klDiv P Q ≤ dInf Incognita.BatchedBandits.unitLaws P μ + ENNReal.ofReal ε := by
  -- Step 1: a near-optimal law `Q₀`.
  have hfin := dInf_unitLaws_ne_top hP hμ
  obtain ⟨Q₀, hQ₀, hμQ₀, hKL⟩ := dInf_lt_iff.1 (ENNReal.lt_add_right hfin
    (ENNReal.ofReal_pos.2 hε).ne')
  rcases lt_or_ge Q₀[id] (μ + η) with h | h
  · exact ⟨Q₀, hQ₀, hμQ₀, h, hKL.le⟩
  -- Step 2: the mixture `(1 - t) P + t Q₀`, of mean `μ + η / 2`.
  set t := (μ + η / 2 - P[id]) / (Q₀[id] - P[id]) with ht
  have hden : 0 < Q₀[id] - P[id] := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
  obtain ⟨hQ, hmean⟩ := mix_mem_unitLaws hP hQ₀ ht0 ht1
  have hmean' : (ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q₀)[id] = μ + η / 2 := by
    rw [hmean]
    have : t * (Q₀[id] - P[id]) = μ + η / 2 - P[id] := by
      rw [ht]; field_simp
    linarith
  -- Step 3: the divergence, by convexity.
  have := hP.1
  have := hQ₀.1
  refine ⟨_, hQ, by rw [hmean']; linarith, by rw [hmean']; linarith, ?_⟩
  exact (klDiv_mix_le ht0 ht1).trans hKL.le

@[deprecated (since := "2026-12-09")]
alias exists_window := window_alternative

omit [Finite α] in
/-- Changing the law of one arm of an instance of `𝒫^K` into a law on `[0, 1]` gives an instance of
`𝒫^K`. -/
lemma exists_update [Countable α] [MeasurableSingletonClass α] {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (a : α) {Q : Measure ℝ} (hQ : Q ∈ unitLaws) :
    ∃ ν₂ : Kernel α ℝ, ν₂ ∈ unitBandits α ∧ ν₂ a = Q ∧ ∀ k, k ≠ a → ν₂ k = ν k := by
  classical
  set ν₂ : Kernel α ℝ := Kernel.ofFunOfCountable (Function.update (fun k ↦ ν k) a Q) with hν₂
  have h₂a : ν₂ a = Q := by rw [hν₂]; exact Function.update_self _ _ _
  have h₂k : ∀ k, k ≠ a → ν₂ k = ν k := fun k hk ↦ by
    rw [hν₂]; exact Function.update_of_ne hk _ _
  refine ⟨ν₂, Relations.mem_unitBandits_iff_forall_mem_unitLaws.2 fun k ↦ ?_, h₂a, h₂k⟩
  by_cases hk : k = a
  · rw [hk, h₂a]; exact hQ
  · rw [h₂k k hk]; exact Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν k

omit [Finite α] in
/-- A pair `(ν₂, ν₂')` of `𝒫^K` that agrees with `(ν, ν') ∈ ℐ` outside the arm `a` is in `ℐ`, for
`ℐ` one of the four drift sets, as soon as the constraint of `ℐ` holds at `a`: (G1)
`m(ν₂_a) - m(ν₂'_a) < L_a`, and (G2) `m(ν₂'_a) - m(ν₂_a) < L_a` if `ℐ` is two-sided
[INC-P008, proof of Lemma `lem:alternative`, Setting]. -/
lemma mem_of_update {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {ν ν' ν₂ ν₂' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (hν₂ : ν₂ ∈ unitBandits α)
    (hν₂' : ν₂' ∈ unitBandits α) {a : α} (hdiff : ∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k)
    (hG1 : (ν₂ a)[id] - (ν₂' a)[id] < L a)
    (hG2 : I = meanBand L ∨ I = strictMeanBand L → (ν₂' a)[id] - (ν₂ a)[id] < L a) :
    (ν₂, ν₂') ∈ I := by
  rcases hI with rfl | rfl | rfl | rfl
  · refine ⟨hν₂, hν₂', fun k ↦ ?_⟩
    by_cases hk : k = a
    · rw [hk]; exact (abs_sub_lt_iff.2 ⟨hG1, hG2 (Or.inl rfl)⟩).le
    · rw [(hdiff k hk).1, (hdiff k hk).2]; exact hνν'.2.2 k
  · refine ⟨hν₂, hν₂', fun k ↦ ?_⟩
    by_cases hk : k = a
    · rw [hk]; exact abs_sub_lt_iff.2 ⟨hG1, hG2 (Or.inr rfl)⟩
    · rw [(hdiff k hk).1, (hdiff k hk).2]; exact hνν'.2.2 k
  · refine ⟨hν₂, hν₂', fun k ↦ ?_⟩
    by_cases hk : k = a
    · rw [hk]; exact hG1.le
    · rw [(hdiff k hk).1, (hdiff k hk).2]; exact hνν'.2.2 k
  · refine ⟨hν₂, hν₂', fun k ↦ ?_⟩
    by_cases hk : k = a
    · rw [hk]; exact hG1
    · rw [(hdiff k hk).1, (hdiff k hk).2]; exact hνν'.2.2 k

omit [Finite α] in
/-- The two instances of a pair of a drift set are in `𝒫^K`. -/
lemma mem_unitBandits_of_mem {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) : ν ∈ unitBandits α ∧ ν' ∈ unitBandits α := by
  rcases hI with rfl | rfl | rfl | rfl <;> exact ⟨hνν'.1, hνν'.2.1⟩

/-- [INC-P008, Lemma `lem:alternative`] Let `L > 0`, `ℐ` one of the four drift sets,
`(ν, ν') ∈ ℐ` with `μ⋆ < 1`, `a` a suboptimal arm and `ε > 0`. There is a pair `(ν₂, ν₂')` that
agrees with `(ν, ν')` outside `a` and such that: (a) `(ν₂, ν₂') ∈ ℐ`; (b) `m(ν₂_a) > μ⋆`, hence
every arm `k ≠ a` is suboptimal for `ν₂`; (c) `KL(ν_a, ν₂_a) ≤ 𝒦_inf(ν_a, μ⋆) + ε` and
`KL(ν'_a, ν₂'_a) ≤ 𝒦_inf(ν'_a, μ⋆ - L_a) + ε`; (d) if `μ'_a > μ⋆ - L_a`, then `ν₂'_a = ν'_a`.
The two cases of the paper: `Q' = ν'_a` and a window for `Q` when `μ'_a > μ⋆ - L_a`; otherwise
first a window for `Q'` below `μ⋆`, then a window for `Q`. -/
lemma exists_alternative [MeasurableSingletonClass α] {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (h1 : bestMean ν < 1) {a : α}
    (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₂ ν₂' : Kernel α ℝ, (ν₂, ν₂') ∈ I ∧ (∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k) ∧
      bestMean ν < (ν₂ a)[id] ∧ (∀ k, k ≠ a → (ν₂ k)[id] < (ν₂ a)[id]) ∧
      klDiv (ν a) (ν₂ a) ≤ dInf unitLaws (ν a) (bestMean ν) + ENNReal.ofReal ε ∧
      klDiv (ν' a) (ν₂' a) ≤ dInf unitLaws (ν' a) (bestMean ν - L a) + ENNReal.ofReal ε ∧
      (bestMean ν - L a < (ν' a)[id] → ν₂' a = ν' a) := by
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have hPa := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a
  have hP'a := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν' a
  -- The two-sided constraint of `(ν, ν')` at `a`.
  have htwo : I = meanBand L ∨ I = strictMeanBand L → (ν' a)[id] - (ν a)[id] ≤ L a := by
    rintro (rfl | rfl)
    · exact (abs_sub_le_iff.1 (hνν'.2.2 a)).2
    · exact (abs_sub_lt_iff.1 (hνν'.2.2 a)).2.le
  -- It suffices to find the two laws `Q = ν₂_a`, `Q' = ν₂'_a`.
  suffices key : ∃ Q ∈ unitLaws, ∃ Q' ∈ unitLaws, bestMean ν < Q[id] ∧
      klDiv (ν a) Q ≤ dInf unitLaws (ν a) (bestMean ν) + ENNReal.ofReal ε ∧
      klDiv (ν' a) Q' ≤ dInf unitLaws (ν' a) (bestMean ν - L a) + ENNReal.ofReal ε ∧
      Q[id] - Q'[id] < L a ∧ (I = meanBand L ∨ I = strictMeanBand L → Q'[id] - Q[id] < L a) ∧
      (bestMean ν - L a < (ν' a)[id] → Q' = ν' a) by
    obtain ⟨Q, hQ, Q', hQ', hmQ, hKL, hKL', hG1, hG2, hd⟩ := key
    obtain ⟨ν₂, hν₂, h₂a, h₂k⟩ := exists_update hν a hQ
    obtain ⟨ν₂', hν₂', h₂'a, h₂'k⟩ := exists_update hν' a hQ'
    have hdiff : ∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k := fun k hk ↦ ⟨h₂k k hk, h₂'k k hk⟩
    refine ⟨ν₂, ν₂', mem_of_update hI hνν' hν₂ hν₂' hdiff (by rwa [h₂a, h₂'a])
      (by rwa [h₂a, h₂'a]), hdiff, by rwa [h₂a], fun k hk ↦ ?_, by rwa [h₂a], by rwa [h₂'a],
      by rwa [h₂'a]⟩
    rw [h₂k k hk, h₂a]
    exact (integral_id_le_bestMean ν k).trans_lt hmQ
  rcases lt_or_ge (bestMean ν - L a) (ν' a)[id] with hgt | hle
  · -- Case 1: `μ'_a > μ⋆ - L_a`: `Q' = ν'_a`, and a window of width `μ'_a + L_a - μ⋆` for `Q`.
    obtain ⟨Q, hQ, hmQ, hmQ', hKL⟩ := window_alternative hPa ha.le h1
      (η := (ν' a)[id] + L a - bestMean ν) (by linarith) hε
    have := hP'a.1
    refine ⟨Q, hQ, ν' a, hP'a, hmQ, hKL, by rw [klDiv_self]; exact zero_le, by linarith,
      fun h ↦ by linarith [htwo h], fun _ ↦ rfl⟩
  · -- Case 2: `μ'_a ≤ λ = μ⋆ - L_a`: a window `(λ, μ⋆)` for `Q'`, then `(μ⋆, m(Q') + L_a)` for `Q`.
    obtain ⟨Q', hQ', hmQ', hmQ'', hKL'⟩ := window_alternative hP'a hle (by linarith [hL a])
      (η := L a) (hL a) hε
    obtain ⟨Q, hQ, hmQ, hmQ2, hKL⟩ := window_alternative hPa ha.le h1
      (η := Q'[id] - (bestMean ν - L a)) (by linarith) hε
    exact ⟨Q, hQ, Q', hQ', hmQ, hKL, hKL', by linarith, fun _ ↦ by linarith,
      fun h ↦ absurd h (not_lt.2 hle)⟩

end Incognita.P008
