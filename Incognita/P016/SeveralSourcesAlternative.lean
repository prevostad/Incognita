/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.Alternative
public import Incognita.P013.Projection
public import Incognita.P016.StrictAlternatives
public import Incognita.TransferBandits.SeveralSources

/-! # P016, lem:alt-several: an alternative for all sources

Proof of `Incognita.Statements.P016.several_sources_alternative` [INC-P016, Lemma
`lem:alt-several`], following the paper: the source laws first, then the target law.

* `dInf_unitLaws_eq_kInfUpper`: the two forms of `𝒦_inf` on `[0, 1]`, over the laws of mean `> μ`
  (LMLExplore's `dInf`, used by [INC-P008, Lemma `lem:window`]) and of mean `≥ μ` (LMLExplore's
  `kInfUpper`, used by the frozen statement), are equal for `μ < 1`.
* `exists_unitBandits_eq`: an instance on `[0, 1]` with given laws.
* `exists_band_of_severalSourceClass`: the four classes of def:drift at once.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open LMLExplore.Bandits LMLExplore.Identification Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.P016

/-- For `μ < 1`, the infimum of `KL(P, Q)` over the laws `Q` on `[0, 1]` of mean `> μ` is the one
over the laws of mean `≥ μ`: a minimiser of the latter, mixed with `δ_1`, has a mean above `μ`. -/
lemma dInf_unitLaws_eq_kInfUpper (P : ProbabilityMeasure ℝ) {μ : ℝ} (hμ : μ < 1) :
    dInf unitLaws (P : Measure ℝ) μ = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_)
    (BatchedBandits.Relations.kInfUpper_unitIntervalLaws_le_dInf_unitLaws P μ)
  obtain ⟨Q, hQ, hQμ, hKL⟩ := P013.exists_klDiv_eq_kInfUpper P hμ.le
  obtain ⟨Qt, hQt, hint, hdiv⟩ := exists_mix_dirac_one hQ (NNReal.coe_pos.2 hη)
  have he0 := Real.exp_pos (-η)
  have he1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (NNReal.coe_pos.2 hη))
  refine (dInf_le (Q := (Qt : Measure ℝ))
    (show _ ∈ unitLaws from ⟨inferInstance, mem_unitIntervalLaws_iff.1 hQt⟩) ?_).trans
    ((hdiv P).trans_eq (by rw [hKL, ENNReal.ofReal_coe_nnreal]))
  rw [hint id id_mem_unitTvClass, id]
  nlinarith [mul_le_mul_of_nonneg_left hQμ he0.le, mul_pos (sub_pos.2 he1) (sub_pos.2 hμ)]

/-- For any laws on `[0, 1]` indexed by a countable set, there is an instance with these laws. -/
lemma exists_unitBandits_eq {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ι → Measure ℝ} (hf : ∀ j, f j ∈ unitLaws) :
    ∃ ν ∈ unitBandits ι, ∀ j, ν j = f j :=
  ⟨Kernel.ofFunOfCountable f, Relations.mem_unitBandits_iff_forall_mem_unitLaws.2 hf,
    fun _ ↦ rfl⟩

/-- Each of the four classes of [INC-P016, def:drift] is `severalSourceClass B L` for a drift set
`B` which, for all bounds, is the corresponding one of the four drift sets of one source. -/
lemma exists_band_of_severalSourceClass {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {L : α × β → ℝ} {I : Set (Kernel α ℝ × Kernel (α × β) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L) :
    ∃ B : (α → ℝ) → Set (Kernel α ℝ × Kernel α ℝ), I = severalSourceClass B L ∧
      ∀ l, B l = meanBand l ∨ B l = strictMeanBand l ∨ B l = oneSidedMeanBand l ∨
        B l = strictOneSidedMeanBand l := by
  rcases hI with h | h | h | h
  exacts [⟨_, h, fun _ ↦ .inl rfl⟩, ⟨_, h, fun _ ↦ .inr (.inl rfl)⟩,
    ⟨_, h, fun _ ↦ .inr (.inr (.inl rfl))⟩, ⟨_, h, fun _ ↦ .inr (.inr (.inr rfl))⟩]

/-- [INC-P016, Lemma `lem:alt-several`] If `μ⋆ < 1`, an instance of the class that differs from
`(ν, ν')` only at the suboptimal arm `a` makes `a` the best arm, at a cost of at most `𝒦_a + η` for
the target law and `𝒦^{(i)}_a + η` for the source `i`, whose law is unchanged if
`m(ν^{(i)}_a) > μ⋆ - L^{(i)}_a`. The hypothesis `_hK` is not used. -/
theorem several_sources_alternative {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    {L : α × Fin m → ℝ} (hL : ∀ j, 0 < L j) {I : Set (Kernel α ℝ × Kernel (α × Fin m) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin m) ℝ} (hνν' : (ν, ν') ∈ I) {a : α}
    (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a)
    {P' : Fin m → ProbabilityMeasure ℝ} (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i))
    (hμ : bestMean ν < 1) {η : ℝ} (hη : 0 < η) :
    ∃ (νt : Kernel α ℝ) (νt' : Kernel (α × Fin m) ℝ), (νt, νt') ∈ I ∧
      (∀ k, k ≠ a → νt k = ν k) ∧ (∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i)) ∧
      bestMean ν < (νt a)[id] ∧
      klDiv (ν a) (νt a) ≤ kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν) + ENNReal.ofReal η ∧
      ∀ i, klDiv (ν' (a, i)) (νt' (a, i)) ≤
          kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
            (P' i) (bestMean ν - L (a, i)) + ENNReal.ofReal η ∧
        (bestMean ν - L (a, i) < (ν' (a, i))[id] → νt' (a, i) = ν' (a, i)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨B, rfl, hB⟩ := exists_band_of_severalSourceClass hI
  have hsub : ∀ i, ν ∈ unitBandits α ∧ ν'.sectL i ∈ unitBandits α := fun i ↦
    P008.mem_unitBandits_of_mem (hB _) (hνν' i)
  have hν := (hsub (Classical.arbitrary _)).1
  have hPa := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a
  have hsrc : ∀ j, ν' j ∈ unitLaws := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1
    (mem_unitBandits_prod_iff.2 fun i ↦ (hsub i).2)
  -- Step 1: the source laws
  have hS : ∀ i, ∃ Q' ∈ unitLaws, bestMean ν - L (a, i) < Q'[id] ∧
      klDiv (ν' (a, i)) Q' ≤ dInf unitLaws (ν' (a, i)) (bestMean ν - L (a, i)) +
        ENNReal.ofReal η ∧
      (bestMean ν - L (a, i) < (ν' (a, i))[id] → Q' = ν' (a, i)) ∧
      (Q' = ν' (a, i) ∨ Q'[id] < bestMean ν) := fun i ↦ by
    rcases lt_or_ge (bestMean ν - L (a, i)) (ν' (a, i))[id] with h | h
    · have := (hsrc (a, i)).1
      exact ⟨ν' (a, i), hsrc _, h, by rw [klDiv_self]; exact zero_le, fun _ ↦ rfl, .inl rfl⟩
    · obtain ⟨Q', hQ', h1, h2, h3⟩ := P008.window_alternative (hsrc (a, i)) h
        (by linarith [hL (a, i)]) (hL (a, i)) hη
      exact ⟨Q', hQ', h1, h3, fun h' ↦ absurd h' h.not_gt, .inr (by linarith)⟩
  choose Q' hQ' hQ'μ hQ'KL hQ'eq hQ'or using hS
  -- Step 2: the target law
  obtain ⟨Q, hQ, hQμ, hQη, hQKL⟩ := P008.window_alternative hPa ha.le hμ
    (η := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (Q' i)[id] + L (a, i) - bestMean ν)
    ((Finset.lt_inf'_iff _).2 fun i _ ↦ by linarith [hQ'μ i]) hη
  have hQlt : ∀ i, Q[id] - (Q' i)[id] < L (a, i) := fun i ↦ by
    have := Finset.inf'_le (fun i ↦ (Q' i)[id] + L (a, i) - bestMean ν) (Finset.mem_univ i)
    linarith
  obtain ⟨νt, hνt, hνta, hνtk⟩ := P008.exists_update hν a hQ
  obtain ⟨νt', hνt', hνt'j⟩ := exists_unitBandits_eq
    (f := fun j : α × Fin m ↦ if j.1 = a then Q' j.2 else ν' j)
    (fun j ↦ by split_ifs; exacts [hQ' _, hsrc j])
  have hνt'a : ∀ i, νt' (a, i) = Q' i := fun i ↦ (hνt'j _).trans (ite_eq_left rfl)
  have hνt'k : ∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i) := fun k hk i ↦
    (hνt'j _).trans (ite_eq_right hk)
  -- Step 3: the drift conditions
  refine ⟨νt, νt', fun i ↦ ?_, hνtk, hνt'k, by rwa [hνta], ?_, fun i ↦ ?_⟩
  · refine P008.mem_of_update (hB _) (hνν' i) hνt (mem_unitBandits_prod_iff.1 hνt' i) (a := a)
      (fun k hk ↦ ⟨hνtk k hk, by simpa only [Kernel.sectL_apply] using hνt'k k hk i⟩) ?_
      fun htwo ↦ ?_
    · simpa only [Kernel.sectL_apply, hνta, hνt'a] using hQlt i
    · simp only [Kernel.sectL_apply, hνta, hνt'a]
      rcases hQ'or i with h | h
      · have h1 : (ν' (a, i))[id] - (ν a)[id] ≤ L (a, i) := by
          have hmem := hνν' i
          rcases htwo with h2 | h2 <;> rw [h2] at hmem
          · exact (abs_sub_le_iff.1 (hmem.2.2 a)).2
          · exact (abs_sub_lt_iff.1 (hmem.2.2 a)).2.le
        rw [h]
        linarith
      · linarith [hL (a, i)]
  · rwa [hνta, ← dInf_unitLaws_eq_kInfUpper P hμ, hP]
  · rw [hνt'a, ← dInf_unitLaws_eq_kInfUpper (P' i) (by linarith [hL (a, i)]), hP']
    exact ⟨hQ'KL i, hQ'eq i⟩

end Incognita.P016
