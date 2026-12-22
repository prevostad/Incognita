/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.CrossingTail
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! # P009, `lem:normal-raised`: the normal term with the raise, the case of small levels

[INC-P009, Lemma `lem:normal-raised`]: for `ϑ ∈ (0, 1]`, `ℓ > 0`, `Δ > 0` and the raised boundary
`B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`, `(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2`.

This file proves the bound `ℓ + 1/2 + log₊ ℓ` (`normal_raised_le_add_posLog`), the consequence of
Step 3 of the paper's proof that the paper uses for `ℓ < 8`, and hence the lemma when
`log ℓ ≤ 4.7` (`normal_raised_of_log_le`). The paper's Step 3 goes through the exact form of the
sum and Chebyshev's covariance inequality; here, more simply, `B(ℓ, s) ≤ b' = √(2 (ℓ + log₊ ℓ))`
for `s ≥ 1` and `ϑ ≤ 1`, and [INC-P009, Lemma `lem:crossing`(iv)] at the constant boundary `b'`
(`tsum_cdf_sub_mul_sqrt_le_sq_add_one`) gives `(Δ² / 2) ∑ Φ̄(√s Δ - b') ≤ (b'² + 1) / 2`.
The case `log ℓ > 4.7` (Steps 4 to 6 of the paper: the penalty of the integer part) is not proved.
-/

@[expose] public section

open ProbabilityTheory Real

namespace Incognita.P009

/-- [INC-P009, Lemma `lem:normal-raised`], the bound of Step 3 of its proof: for `ϑ ∈ (0, 1]`,
`ℓ > 0` and `Δ > 0`, the series `∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s))` converges, and
`(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + log₊ ℓ + 1/2`, where
`B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`. By comparison with the constant boundary
`√(2 (ℓ + log₊ ℓ)) ≥ B(ℓ, s)` and [INC-P009, Lemma `lem:crossing`(iv)] (`ϑ > 0` is not used). -/
theorem normal_raised_le_add_posLog {ϑ : ℝ} (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + log⁺ ℓ + 1 / 2 := by
  set b := √(2 * (ℓ + log⁺ ℓ)) with hb
  obtain ⟨hsum, hle⟩ := tsum_cdf_sub_mul_sqrt_le_sq_add_one b hΔ
  -- the raised boundary is below `b` at every count `s + 1 ≥ 1`
  have hterm : ∀ s : ℕ, cdf (gaussianReal 0 1)
      (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))))) ≤
        cdf (gaussianReal 0 1) (b - Δ * √((s : ℝ) + 1)) := by
    intro s
    refine monotone_cdf _ ?_
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [s.cast_nonneg (α := ℝ)]
    have hdiv : ℓ / ((s : ℝ) + 1) ≤ ℓ := div_le_self hℓ.le hs1
    have hlog : log⁺ (ℓ / ((s : ℝ) + 1)) ≤ log⁺ ℓ :=
      posLog_le_posLog (by linarith [div_nonneg hℓ.le (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1)])
        hdiv
    have hpos : 0 ≤ log⁺ (ℓ / ((s : ℝ) + 1)) := posLog_nonneg
    have hB : √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))) ≤ b :=
      sqrt_le_sqrt (by nlinarith)
    linarith
  have hsum' : Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
      (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))) :=
    hsum.of_nonneg_of_le (fun _ ↦ cdf_nonneg _ _) hterm
  refine ⟨hsum', ?_⟩
  have hb2 : b ^ 2 = 2 * (ℓ + log⁺ ℓ) := by
    rw [hb, sq_sqrt (by linarith [posLog_nonneg (x := ℓ)])]
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  calc Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))
      ≤ Δ ^ 2 / 2 * ((b ^ 2 + 1) / Δ ^ 2) := by
        gcongr
        exact (hsum'.tsum_le_tsum hterm hsum).trans hle
    _ = ℓ + log⁺ ℓ + 1 / 2 := by
        rw [hb2]
        field_simp

/-- [INC-P009, Lemma `lem:normal-raised`] when `log ℓ ≤ 4.7`: for `ϑ ∈ (0, 1]`, `ℓ > 0` with
`log ℓ ≤ 4.7` and `Δ > 0`, `(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2` (the paper's case
`ℓ < 8`, extended to `ℓ ≤ e^{4.7}`), with the summability of the series, in the form of the frozen
statement `Incognita.Statements.P009.normal_raised` (`ϑ > 0` is not used). From
`normal_raised_le_add_posLog`. -/
theorem normal_raised_of_log_le {ϑ : ℝ} (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ₁ : log ℓ ≤ 4.7) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + 5.2 := by
  obtain ⟨hs, h⟩ := normal_raised_le_add_posLog hϑ₁ hℓ hΔ
  refine ⟨hs, h.trans ?_⟩
  have : log⁺ ℓ ≤ 4.7 := by
    rw [posLog_def]
    exact max_le (by norm_num) hℓ₁
  linarith

end Incognita.P009
