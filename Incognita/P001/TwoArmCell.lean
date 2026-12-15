/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmBatched
public import Incognita.P001.TwoArmLipschitz
public import Incognita.P001.TwoArmSeries

/-! # P001, `lem:K2-cell`: the cell bound, from the sums of the series

The proof of the frozen statement `Incognita.Statements.P001.twoArm_tc_cell` [INC-P001, Lemma
`lem:K2-cell`] from the first three claims of `lem:K2-series` (the sums of the three series of
`E[H ∧ S]`, `E_-` and `P_0`, frozen as `twoArm_tc_series`, not proved yet: Steps 1–3 of its proof
need the eigenfunction expansion of the density of Brownian motion killed at `±b`).

* `tcRisk_le_tcRiskTrunc_add_tcRiskErr`: `r_TC(v) ≤ r_{TC,J}(v) + ε_J(v)`, from
  `r_TC(v) = 2v [2E[H ∧ S] + E_- + (1 - 4S) P_0]` and the remainders of the series
  (`twoArm_tc_series_remainders`, Step 4 of `lem:K2-series`).
* `le_max_add_of_lipschitz`: the bound inside a cell, `r(x) ≤ max(r(v), r(w)) + L(w - v)/2`
  (minimum ≤ average ≤ maximum).
* `twoArm_tc_cell_of_series`: the frozen statement, from the sums of the series; the Lipschitz
  constant `L = 2 + 16√S` on `[0, 4]` is `lem:K2-lip` (`twoArm_tc_lipschitz`, by
  `abs_sub_le_of_hasDerivWithinAt`).
-/

@[expose] public section

open Finset Real Set

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

/-- [INC-P001, proof of Lemma `lem:K2-cell`, first claim] If the three series of
`lem:K2-series` sum to `E[H ∧ S]`, `E_- - 1/(1 + e^{2μb})` and `P_0` (`μ = 2v`, `v ≥ 0`), then
`r_TC(v) ≤ r_{TC,J}(v) + ε_J(v)` for `J ≥ 1`. -/
lemma tcRisk_le_tcRiskTrunc_add_tcRiskErr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) (B : ℝ≥0 → Ω → ℝ) {b : ℝ} (hb : 0 < b) {S : ℝ≥0}
    (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {v : ℝ} (hv : 0 ≤ v)
    (hC : HasSum (tcClockTerm (2 * v) b S) (∫ ω, (tcClock B (2 * v) b S ω : ℝ) ∂P))
    (hE : HasSum (tcExitTerm (2 * v) b S)
      (tcWrongExit P B (2 * v) b S - 1 / (1 + exp (2 * (2 * v) * b))))
    (hP : HasSum (tcEndTerm (2 * v) b S) (tcWrongEnd P B (2 * v) b S)) {J : ℕ} (hJ : 1 ≤ J) :
    tcRisk P B b S v ≤ tcRiskTrunc b S J v + tcRiskErr b S J v := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨h1, h2, h3⟩ := twoArm_tc_series_remainders hb hS0 hv hC hE hP J hJ
  have h4S : 0 ≤ 1 - 4 * (S : ℝ) := by linarith
  have h1' := le_of_abs_le h1
  have h2' := le_of_abs_le h2
  have h3' := mul_le_mul_of_nonneg_left (le_of_abs_le h3) h4S
  have key : 2 * (∫ ω, (tcClock B (2 * v) b S ω : ℝ) ∂P) + tcWrongExit P B (2 * v) b S +
      (1 - 4 * S) * tcWrongEnd P B (2 * v) b S ≤
      (2 * ∑ j ∈ range J, tcClockTerm (2 * v) b S j +
        (1 / (1 + exp (2 * (2 * v) * b)) + ∑ j ∈ range J, tcExitTerm (2 * v) b S j) +
        (1 - 4 * S) * ∑ j ∈ range J, tcEndTerm (2 * v) b S j) +
      (2 * (4 * cosh (2 * v * b) / b * tcRemC b J) +
        1 / (2 * b) * (16 * tcRemC b J + 2 * tcRemG b S J / tcFreq b J) +
        (1 - 4 * S) * (tcRemG b S J * (2 * v + tcFreq b J) / (b * tcFreq b J ^ 2))) := by
    rw [mul_sub] at h3'
    linarith
  have h2v : 0 ≤ 2 * v := by linarith
  calc tcRisk P B b S v = 2 * v * (2 * (∫ ω, (tcClock B (2 * v) b S ω : ℝ) ∂P) +
        tcWrongExit P B (2 * v) b S + (1 - 4 * S) * tcWrongEnd P B (2 * v) b S) := rfl
    _ ≤ 2 * v * ((2 * ∑ j ∈ range J, tcClockTerm (2 * v) b S j +
          (1 / (1 + exp (2 * (2 * v) * b)) + ∑ j ∈ range J, tcExitTerm (2 * v) b S j) +
          (1 - 4 * S) * ∑ j ∈ range J, tcEndTerm (2 * v) b S j) +
        (2 * (4 * cosh (2 * v * b) / b * tcRemC b J) +
          1 / (2 * b) * (16 * tcRemC b J + 2 * tcRemG b S J / tcFreq b J) +
          (1 - 4 * S) * (tcRemG b S J * (2 * v + tcFreq b J) / (b * tcFreq b J ^ 2)))) :=
        mul_le_mul_of_nonneg_left key h2v
    _ = tcRiskTrunc b S J v + tcRiskErr b S J v := by
        simp only [tcRiskTrunc, tcRiskErr]
        ring

/-- [INC-P001, proof of Lemma `lem:K2-cell`, the bound inside a cell] If `|r(y) - r(x)| ≤ L|y - x|`
on `[v, w]` and `r(v) ≤ A`, `r(w) ≤ A'`, then `r(x) ≤ max(A, A') + L(w - v)/2` on `[v, w]`:
`r(x) ≤ min(r(v) + L(x - v), r(w) + L(w - x)) ≤ (r(v) + r(w) + L(w - v))/2`. -/
lemma le_max_add_of_lipschitz {r : ℝ → ℝ} {L v w A A' : ℝ}
    (hr : ∀ x ∈ Icc v w, ∀ y ∈ Icc v w, |r y - r x| ≤ L * |y - x|)
    (hvw : v ≤ w) (hA : r v ≤ A) (hA' : r w ≤ A') {x : ℝ} (hx : x ∈ Icc v w) :
    r x ≤ max A A' + L * (w - v) / 2 := by
  have hv : v ∈ Icc v w := left_mem_Icc.2 hvw
  have hw : w ∈ Icc v w := right_mem_Icc.2 hvw
  have h1 := le_of_abs_le (hr v hv x hx)
  have h2 := le_of_abs_le (hr w hw x hx)
  rw [abs_of_nonneg (sub_nonneg.2 hx.1)] at h1
  rw [abs_of_nonpos (sub_nonpos.2 hx.2)] at h2
  have := le_max_left A A'
  have := le_max_right A A'
  linarith

/-- [INC-P001, Lemma `lem:K2-cell`], from the sums of the three series of `lem:K2-series` at
every `v ≥ 0` (the first three claims of the frozen statement `twoArm_tc_series`, not proved
yet). The conclusion is that of the frozen statement `Incognita.Statements.P001.twoArm_tc_cell`.
The Lipschitz constant `2 + 16√S` on `[0, 4]` is `lem:K2-lip` (`twoArm_tc_lipschitz`). -/
theorem twoArm_tc_cell_of_series
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (hseries : ∀ v : ℝ, 0 ≤ v →
      HasSum (tcClockTerm (2 * v) b S) (∫ ω, (tcClock B (2 * v) b S ω : ℝ) ∂P) ∧
      HasSum (tcExitTerm (2 * v) b S)
        (tcWrongExit P B (2 * v) b S - 1 / (1 + exp (2 * (2 * v) * b))) ∧
      HasSum (tcEndTerm (2 * v) b S) (tcWrongEnd P B (2 * v) b S))
    (J : ℕ) (hJ : 1 ≤ J) :
    (∀ v : ℝ, 0 ≤ v →
      tcRisk P B b S v ≤ tcRiskTrunc b S J v + tcRiskErr b S J v) ∧
    ∀ v w : ℝ, 0 ≤ v → v < w → w ≤ 4 → ∀ x ∈ Set.Icc v w,
      tcRisk P B b S x ≤
        max (tcRiskTrunc b S J v + tcRiskErr b S J v)
          (tcRiskTrunc b S J w + tcRiskErr b S J w) +
          (2 + 16 * Real.sqrt S) * (w - v) / 2 := by
  have hfirst : ∀ v : ℝ, 0 ≤ v →
      tcRisk P B b S v ≤ tcRiskTrunc b S J v + tcRiskErr b S J v := fun v hv ↦
    let h := hseries v hv
    tcRisk_le_tcRiskTrunc_add_tcRiskErr P B hb hS hS' hv h.1 h.2.1 h.2.2 hJ
  refine ⟨hfirst, fun v w hv hvw hw4 x hx ↦ ?_⟩
  have hlip : ∀ x ∈ Icc v w, ∀ y ∈ Icc v w,
      |tcRisk P B b S y - tcRisk P B b S x| ≤ (2 + 16 * Real.sqrt S) * |y - x| := by
    intro x hx y hy
    have h := abs_sub_le_of_hasDerivWithinAt (M := 4)
      (twoArm_tc_lipschitz P B hB hBm hBc b hb S hS hS')
      (x := x) (y := y) ⟨hv.trans hx.1, hx.2.trans hw4⟩ ⟨hv.trans hy.1, hy.2.trans hw4⟩
    calc |tcRisk P B b S y - tcRisk P B b S x| ≤ (2 + 4 * 4 * Real.sqrt S) * |y - x| := h
      _ = (2 + 16 * Real.sqrt S) * |y - x| := by ring
  exact le_max_add_of_lipschitz hlip hvw.le (hfirst v hv) (hfirst w (hv.trans hvw.le)) hx
    |>.trans_eq (by ring)

end Incognita.P001
