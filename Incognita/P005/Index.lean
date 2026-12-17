/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Mixture
public import Incognita.P005.ValueAtInfinity
public import Incognita.StochasticBandits.KLUCBKurt

/-! # P005, `lem:index`(ii)–(iii): the index of an arm when `N 𝒦_∞(κ)` is below the threshold

Proofs of the frozen statements `Incognita.Statements.P005.klucbKurtIndex_eq_top` and
`Incognita.Statements.P005.klucbKurtIndex_const_rewards` ([INC-P005, Lemma `lem:index`(ii)–(iii)],
Step 5 of the paper's proof).

* The empirical law `P̂_a` of an arm pulled at least once is a probability measure with a finite
  fourth moment (`integrable_pow_four_empiricalLaw`), so `𝒦(P̂_a, μ) ≤ 𝒦_∞(κ)` for every `μ`
  (`kinf_le_kinfInfty`): when `N 𝒦_∞(κ) ≤ g`, every real `μ` is in the set of the index, whose
  supremum is `+∞`.
* When all the rewards of `a` equal `y`, `P̂_a = δ_y` (`empiricalLaw_eq_dirac`) and
  `𝒦(δ_y, μ) = 𝒦_∞(κ)` for every `μ` (`kinf_dirac`): the set of the index is `ℝ` or `∅`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The empirical law of the rewards of an arm pulled at least once has a finite fourth moment:
it is a finite combination of Dirac masses. -/
lemma integrable_pow_four_empiricalLaw {α : Type*} [DecidableEq α] {n : ℕ} {h : Hist Unit α ℝ n}
    {a : α} (ha : pullCount' n h a ≠ 0) :
    Integrable (fun x : ℝ ↦ x ^ 4)
      (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) := by
  rw [LMLExplore.empiricalLaw_eq_smul_sum ha]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by exact_mod_cast ha))
  exact integrable_finsetSum_measure.2 fun s _ ↦ integrable_dirac (by simp)

/-- The empirical law of the rewards of an arm pulled at least once, all equal to `y`, is `δ_y`. -/
lemma empiricalLaw_eq_dirac {α : Type*} [DecidableEq α] {n : ℕ} {h : Hist Unit α ℝ n} {a : α}
    (ha : pullCount' n h a ≠ 0)
    {y : ℝ} (hy : ∀ s : Fin n, (h s).action = a → (h s).feedback = y) :
    LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a =
      Measure.dirac y := by
  rw [LMLExplore.empiricalLaw_eq_smul_sum ha,
    Finset.sum_congr rfl fun s hs ↦ by rw [hy s (Finset.mem_filter.1 hs).2], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast ha)
      (ENNReal.natCast_ne_top _), one_smul]

/-- The supremum in `EReal` of all the reals is `+∞`. -/
lemma sSup_image_coe_univ : sSup ((fun μ : ℝ ↦ (μ : EReal)) '' Set.univ) = ⊤ := by
  refine sSup_eq_top.2 fun b hb ↦ ?_
  obtain ⟨r, hbr, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  exact ⟨r, ⟨r, Set.mem_univ r, rfl⟩, hbr⟩

/-- If every real `μ` has `N 𝒦(P̂_a, μ) ≤ g`, the index is `+∞`. -/
lemma klucbKurtIndex_eq_top_of_forall {α : Type*} [DecidableEq α] {κ : ℝ} {n : ℕ}
    {h : Hist Unit α ℝ n} {a : α}
    (ha : pullCount' n h a ≠ 0)
    (hall : ∀ μ : ℝ, (pullCount' n h a : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
      (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ ≤
        ENNReal.ofReal (klucbKurtThreshold n (pullCount' n h a))) :
    klucbKurtIndex κ n h a = ⊤ := by
  rw [klucbKurtIndex, ite_eq_right ha, ← sSup_image_coe_univ]
  congr 2
  exact Set.eq_univ_of_forall hall

/-- `N · ofReal 𝒦_∞(κ) ≤ ofReal g` in `ℝ≥0∞` when `N 𝒦_∞(κ) ≤ g` in `ℝ`. -/
lemma natCast_mul_ofReal_le {N : ℕ} {k g : ℝ} (hg : (N : ℝ) * k ≤ g) :
    (N : ℝ≥0∞) * ENNReal.ofReal k ≤ ENNReal.ofReal g := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  exact ENNReal.ofReal_le_ofReal hg

/-- [INC-P005, Lemma `lem:index`(ii)] Let `κ > 1`. If `N_a(t) 𝒦_∞(κ) ≤ g(t, N_a(t))`, then
`U_a(t) = +∞`: `𝒦(P̂_a, μ) ≤ 𝒦_∞(κ)` for every `μ` (`kinf_le_kinfInfty`, the empirical law having a
finite fourth moment), so every real `μ` is in the set whose supremum is the index. -/
theorem klucbKurtIndex_eq_top {α : Type*} [DecidableEq α] {κ : ℝ}
    (hκ : 1 < κ) {n : ℕ} (h : Learning.Hist Unit α ℝ n) (a : α)
    (ha : Learning.pullCount' n h a ≠ 0)
    (hg : (Learning.pullCount' n h a : ℝ) * Incognita.StochasticBandits.kurtKinfInfty κ ≤
      Incognita.StochasticBandits.klucbKurtThreshold n (Learning.pullCount' n h a)) :
    Incognita.StochasticBandits.klucbKurtIndex κ n h a = ⊤ := by
  have := LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero
    (u := Finset.univ) (x := fun s ↦ (h s).action) (y := fun s ↦ (h s).feedback) ha
  refine klucbKurtIndex_eq_top_of_forall ha fun μ ↦ ?_
  refine le_trans ?_ (natCast_mul_ofReal_le hg)
  gcongr
  exact kinf_le_kinfInfty hκ _ (integrable_pow_four_empiricalLaw ha) μ

/-- [INC-P005, Lemma `lem:index`(iii)] Let `κ > 1`. If the `N_a(t)` rewards of arm `a` are all
equal, then `U_a(t) = +∞` when `N_a(t) 𝒦_∞(κ) ≤ g(t, N_a(t))`, and `U_a(t) = -∞` otherwise: the
empirical law is `δ_y` (`empiricalLaw_eq_dirac`), and `𝒦(δ_y, μ) = 𝒦_∞(κ)` for every `μ`
(`kinf_dirac`), so the set whose supremum is the index is `ℝ` or `∅`. -/
theorem klucbKurtIndex_const_rewards {α : Type*} [DecidableEq α]
    {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (h : Learning.Hist Unit α ℝ n) (a : α)
    (ha : Learning.pullCount' n h a ≠ 0)
    (hconst : ∀ s s' : Fin n, (h s).action = a → (h s').action = a →
      (h s).feedback = (h s').feedback) :
    ((Learning.pullCount' n h a : ℝ) * Incognita.StochasticBandits.kurtKinfInfty κ ≤
        Incognita.StochasticBandits.klucbKurtThreshold n (Learning.pullCount' n h a) →
      Incognita.StochasticBandits.klucbKurtIndex κ n h a = ⊤) ∧
      (Incognita.StochasticBandits.klucbKurtThreshold n (Learning.pullCount' n h a) <
          (Learning.pullCount' n h a : ℝ) * Incognita.StochasticBandits.kurtKinfInfty κ →
        Incognita.StochasticBandits.klucbKurtIndex κ n h a = ⊥) := by
  refine ⟨klucbKurtIndex_eq_top hκ h a ha, fun hg ↦ ?_⟩
  -- some round `s₀` pulled `a`; its reward `y` is the reward of every pull of `a`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin n, (h s₀).action = a := by
    by_contra hne
    exact ha (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s _ hs ↦ hne ⟨s, hs⟩))
  have hdirac := empiricalLaw_eq_dirac ha fun s hs ↦ hconst s s₀ hs hs₀
  rw [klucbKurtIndex, ite_eq_right ha, hdirac]
  convert sSup_empty (α := EReal)
  refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun μ hμ ↦ ?_)
  have hg1 := klucbKurtThreshold_ge_one n (pullCount' n h a)
  rw [Set.mem_ofPred_eq, kinf_dirac hκ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hμ
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hμ) (not_le.2 hg)

end Incognita.P005
