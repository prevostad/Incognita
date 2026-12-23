/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.StrictLoss
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-! # P013, lem:empty and lem:almost-empty: empty indices of total variation

[INC-P013, Lemmas `lem:empty` and `lem:almost-empty`]. When the empirical laws of the target and of
the source have disjoint supports, or almost, no pair of laws `(q, q')` is close to them in
divergence and within `L < 1` of each other in total variation.

As in the paper: an event of probability `1` for a law keeps the mass `e^{-d}` for the laws at
divergence at most `d` (`exp_neg_le_measureReal`), and the total variation is at least the gap
between the masses of an event. In `lem:almost-empty`, the divergence of the target is used through
Pinsker's inequality for one event (`TauCeti.two_mul_sq_measureReal_sub_le_klDiv`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P013, proof of Lemma `lem:empty`] If `P(A) = 1` and `KL(P, Q) ≤ d`, then
`Q(A) ≥ e^{-d}`. -/
lemma exp_neg_le_measureReal {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} (hA : MeasurableSet A) (hPA : P.real A = 1) {d : ℝ} (hd : 0 ≤ d)
    (h : klDiv P Q ≤ ENNReal.ofReal d) : Real.exp (-d) ≤ Q.real A := by
  by_contra! hlt
  -- a number `r` with `Q(A) ≤ r < e^{-d}`
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hr0 : 0 < r := measureReal_nonneg.trans_lt hr1
  have hr : r ≤ 1 := hr2.le.trans (Real.exp_le_one_iff.2 (by linarith))
  have hlog := (ENNReal.ofReal_le_ofReal_iff hd).1
    ((ofReal_neg_log_le_klDiv hA hPA ⟨hr0, hr⟩ hr1.le).trans h)
  have := (Real.log_lt_iff_lt_exp hr0).2 hr2
  linarith

/-- The budget of an index bounds each divergence: `n KL ≤ δ` gives `KL ≤ δ / n`. -/
lemma le_ofReal_div_of_natCast_mul_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {K : ℝ≥0∞}
    (h : (n : ℝ≥0∞) * K ≤ ENNReal.ofReal δ) : K ≤ ENNReal.ofReal (δ / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast]
  exact ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn0.ne')) (.inl (by simp)) |>.2
    (by rwa [mul_comm])

/-- The total variation between two laws on `[0, 1]` is at least the gap between the masses of an
event: LMLExplore's `abs_measureReal_sub_measureReal_le_tvDist_div_two` for `unitIpm`. -/
lemma abs_measureReal_sub_le_unitIpm {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hQ : Q ∈ unitIntervalLaws) {A : Set ℝ} (hA : MeasurableSet A) :
    |(P : Measure ℝ).real A - (Q : Measure ℝ).real A| ≤ unitIpm unitTvClass P Q := by
  rw [unitIpm_unitTvClass_eq_tvDist_div_two (mem_unitIntervalLaws_iff.1 hP)
    (mem_unitIntervalLaws_iff.1 hQ)]
  exact abs_measureReal_sub_measureReal_le_tvDist_div_two (by simp) hA

/-- [INC-P013, Lemma `lem:empty`] Two laws with disjoint finite supports have no pair of laws close
to them in divergence and within `L < 1` of each other in total variation. -/
theorem empty_index {Ph Ph' : ProbabilityMeasure ℝ} (_hPh : Ph ∈ unitIntervalLaws)
    (_hPh' : Ph' ∈ unitIntervalLaws) {A A' : Finset ℝ} (hA : (Ph : Measure ℝ) (↑A : Set ℝ)ᶜ = 0)
    (hA' : (Ph' : Measure ℝ) (↑A' : Set ℝ)ᶜ = 0) (hAA' : Disjoint A A') {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') {δ L : ℝ} (hδ : 0 < δ) (_hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : δ / n + δ / n' < 1 - L) :
    ¬∃ q ∈ unitIntervalLaws, ∃ q' ∈ unitIntervalLaws,
      (n : ℝ≥0∞) * klDiv (Ph : Measure ℝ) q + (n' : ℝ≥0∞) * klDiv (Ph' : Measure ℝ) q' ≤
        ENNReal.ofReal δ ∧ unitIpm unitTvClass q q' ≤ L := by
  rintro ⟨q, hq, q', hq', hKL, hTV⟩
  have hone : ∀ {R : ProbabilityMeasure ℝ} {B : Finset ℝ}, (R : Measure ℝ) (↑B : Set ℝ)ᶜ = 0 →
      (R : Measure ℝ).real ↑B = 1 := fun {R B} h ↦ by
    rw [measureReal_def, (prob_compl_eq_zero_iff B.measurableSet).1 h, ENNReal.toReal_one]
  have h1 := exp_neg_le_measureReal A.measurableSet (hone hA) (by positivity)
    (le_ofReal_div_of_natCast_mul_le hn (le_self_add.trans hKL))
  have h2 := exp_neg_le_measureReal A'.measurableSet (hone hA') (by positivity)
    (le_ofReal_div_of_natCast_mul_le hn' (le_add_self.trans hKL))
  -- `q'(A) ≤ 1 - q'(A')`, as `A` and `A'` are disjoint
  have h3 : (q' : Measure ℝ).real ↑A + (q' : Measure ℝ).real ↑A' ≤ 1 := by
    rw [← measureReal_union (Finset.disjoint_coe.2 hAA') A'.measurableSet]
    exact measureReal_le_one
  have h4 := (le_abs_self _).trans (abs_measureReal_sub_le_unitIpm hq hq' A.measurableSet)
  linarith [Real.add_one_le_exp (-(δ / n)), Real.add_one_le_exp (-(δ / n'))]

/-- [INC-P013, Lemma `lem:almost-empty`] The same as lem:empty when the first law gives a small mass
`ϑ` to a set that carries the second one. -/
theorem almost_empty_index {Ph Ph' : ProbabilityMeasure ℝ} (_hPh : Ph ∈ unitIntervalLaws)
    (_hPh' : Ph' ∈ unitIntervalLaws) {A' : Set ℝ} (hA' : MeasurableSet A')
    (_hA'01 : A' ⊆ Set.Icc (0 : ℝ) 1) {ϑ : ℝ} (_hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') {δ L : ℝ} (hδ : 0 < δ) (_hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hPhA' : (Ph' : Measure ℝ).real A' = 1) (hPhA : (Ph : Measure ℝ).real A' ≤ ϑ)
    (hsmall : ϑ + √(δ / (2 * n)) + δ / n' < 1 - L) :
    ¬∃ q ∈ unitIntervalLaws, ∃ q' ∈ unitIntervalLaws,
      (n : ℝ≥0∞) * klDiv (Ph : Measure ℝ) q + (n' : ℝ≥0∞) * klDiv (Ph' : Measure ℝ) q' ≤
        ENNReal.ofReal δ ∧ unitIpm unitTvClass q q' ≤ L := by
  rintro ⟨q, hq, q', hq', hKL, hTV⟩
  -- the source side: `q'(A') ≥ 1 - δ/n'`
  have h1 := exp_neg_le_measureReal hA' hPhA' (by positivity)
    (le_ofReal_div_of_natCast_mul_le hn' (le_add_self.trans hKL))
  -- the target side: `q(A') ≤ ϑ + √(δ/(2n))`
  have h2 := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := (Ph : Measure ℝ))
    (ν := (q : Measure ℝ)) hA').trans
    (le_ofReal_div_of_natCast_mul_le hn (le_self_add.trans hKL))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : |(Ph : Measure ℝ).real A' - (q : Measure ℝ).real A'| ≤ √(δ / (2 * n)) :=
    Real.abs_le_sqrt (by rw [mul_comm, ← div_div]; linarith)
  have h4 := abs_measureReal_sub_le_unitIpm hq hq' hA'
  linarith [Real.add_one_le_exp (-(δ / n')), (abs_le.1 h3).1, (abs_le.1 h4).1]

end Incognita.P013
