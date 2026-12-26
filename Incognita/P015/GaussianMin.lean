/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `lem:gaussmin`: the cheapest path in the Gaussian case

Proof of the frozen statement `Incognita.Statements.P015.gaussian_min` [INC-P015, Lemma
`lem:gaussmin`]. The cost minus its minimum is a sum of two squares
(`tiltCost_add_eq_gaussianReal`), which are both zero only at the minimiser.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

namespace Incognita.P015

/-- **The Gaussian cost as a sum of squares** [INC-P015, proof of Lemma `lem:gaussmin`]: the minimum
over the mean `r`, then over `ξ`, by completing the square twice. -/
lemma tiltCost_add_eq_gaussianReal {β n n' : ℝ} (hβ : 0 < β) (hn' : 0 < n') (hn : n' < n)
    (m M r ξ : ℝ) :
    n' * tiltCost (gaussianReal 0 1) β M m ξ + (n - n') * tiltCost (gaussianReal 0 1) β M r ξ =
      (M - m) ^ 2 / 2 * ((1 + β) * n * n' / (n + β * n')) +
        ((n - n') * (1 + β) / 2 * (r - (M + β * ξ) / (1 + β)) ^ 2 +
          β * (n + β * n') / (2 * (1 + β)) *
            (ξ - (m + (M - m) * ((n - n') / (n + β * n')))) ^ 2) := by
  have h : 0 < n + β * n' := by nlinarith [mul_pos hβ hn']
  rw [tiltCost_gaussianReal, tiltCost_gaussianReal]
  obtain ⟨D, hD⟩ : ∃ D, D = n + β * n' := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  obtain rfl : n = D - β * n' := by linarith
  field_simp
  ring

/-- [INC-P015, Lemma `lem:gaussmin`] In the Gaussian case the cost
`n' Φ₁(ξ) + (n - n') Φ₂(r, ξ)` has one minimiser on `[μ_a, μ⋆] × [μ_a, μ⋆)`, with the value
`(Δ_a² / 2) (1 + β) n n' / (n + β n')`, and there `Φ₁(ξ) > Φ₂(r, ξ) > 0`. The hypotheses on `K` and
on the interval `[0, 1]` are not used (frozen type). -/
@[nolint unusedArguments]
theorem gaussian_min {α : Type*} [Fintype α]
    (_hK : 2 ≤ Fintype.card α) {β : ℝ} (hβ : 0 < β) {n n' : ℝ} (hn' : 0 < n') (hn : n' < n)
    {μ : α → ℝ} (_hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) {a : α} (ha : μ a < ⨆ c, μ c) :
    ∃ p ∈ Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c),
      IsMinOn (fun p : ℝ × ℝ ↦ n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
          (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)
        (Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c)) p ∧
      n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
          (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 =
        ((⨆ c, μ c) - μ a) ^ 2 / 2 * ((1 + β) * n * n' / (n + β * n')) ∧
      tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 <
        tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 ∧
      0 < tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 ∧
      ∀ q ∈ Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c),
        IsMinOn (fun p : ℝ × ℝ ↦ n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
            (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)
          (Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c)) q → q = p := by
  set M := ⨆ c, μ c
  set m := μ a
  have hd : 0 < M - m := sub_pos.2 ha
  have hnn : 0 < n - n' := sub_pos.2 hn
  have h : 0 < n + β * n' := by nlinarith [mul_pos hβ hn']
  have hform := tiltCost_add_eq_gaussianReal hβ hn' hn m M
  -- the minimiser
  set u := (n - n') / (n + β * n') with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := (div_lt_one h).2 (by nlinarith [mul_pos hβ hn'])
  set ξ := m + (M - m) * u with hξ
  set r := (M + β * ξ) / (1 + β) with hr
  have hmξ : m < ξ := by nlinarith
  have hξM : ξ < M := by nlinarith
  have hrM : M - r = β / (1 + β) * (M - ξ) := by rw [hr]; field_simp; ring
  have hrξ : r - ξ = 1 / (1 + β) * (M - ξ) := by rw [hr]; field_simp; ring
  have hMξ : 0 < M - ξ := sub_pos.2 hξM
  have h1 : 0 < M - r := by rw [hrM]; positivity
  have h2 : 0 < r - ξ := by rw [hrξ]; positivity
  have hval : n' * tiltCost (gaussianReal 0 1) β M m ξ +
      (n - n') * tiltCost (gaussianReal 0 1) β M r ξ =
        (M - m) ^ 2 / 2 * ((1 + β) * n * n' / (n + β * n')) := by
    rw [hform, ← hr]
    ring
  have hmem : (r, ξ) ∈ Set.Icc m M ×ˢ Set.Ico m M :=
    ⟨⟨by linarith, by linarith⟩, hmξ.le, hξM⟩
  have hB : tiltCost (gaussianReal 0 1) β M r ξ = β / (1 + β) * ((M - ξ) ^ 2 / 2) := by
    rw [tiltCost_gaussianReal, hrξ, show (r - M) ^ 2 = (M - r) ^ 2 by ring, hrM]
    field_simp
    ring
  refine ⟨(r, ξ), hmem, fun q _ ↦ ?_, hval, ?_, ?_, fun q hq hmin ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [hval, hform]
    exact le_add_of_nonneg_right (by positivity)
  · rw [hB, tiltCost_gaussianReal]
    have h3 : β / (1 + β) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h4 : (M - ξ) ^ 2 ≤ (m - M) ^ 2 := by nlinarith
    have h5 : 0 < (M - ξ) ^ 2 / 2 := by positivity
    have h6 : 0 ≤ β * ((m - ξ) ^ 2 / 2) := by positivity
    nlinarith
  · rw [hB]
    positivity
  · have h3 := hmin hmem
    simp only [Set.mem_ofPred_eq] at h3
    rw [hval, hform] at h3
    have h4 : 0 ≤ (n - n') * (1 + β) / 2 * (q.1 - (M + β * q.2) / (1 + β)) ^ 2 := by positivity
    have h5 : 0 ≤ β * (n + β * n') / (2 * (1 + β)) * (q.2 - ξ) ^ 2 := by positivity
    have h6 : β * (n + β * n') / (2 * (1 + β)) * (q.2 - ξ) ^ 2 = 0 := by linarith
    have h7 : (n - n') * (1 + β) / 2 * (q.1 - (M + β * q.2) / (1 + β)) ^ 2 = 0 := by linarith
    have h8 : q.2 = ξ := by
      have h9 := (mul_eq_zero.1 h6).resolve_left (by positivity)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h9)
    have h10 : q.1 = r := by
      have h9 := (mul_eq_zero.1 h7).resolve_left (by positivity)
      rw [h8] at h9
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h9)
    exact Prod.ext h10 h8

end Incognita.P015
