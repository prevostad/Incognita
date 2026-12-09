/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Process.HittingTime

/-! # The risk of the test-then-commit policy of the two-armed limit game

The objects of [INC-P001, Appendix `sec:K2-upper`] that bound the value `V_2` from above: for a
Brownian motion `B`, a drift `μ = 2v`, a level `b > 0` and a clock limit `S`, the statistic
`U_s = μs + B_s`, its exit clock `H = inf{s ≤ S : |U_s| ≥ b}`, the quantities `E[H ∧ S]`,
`E_- = E[(1 - 4H) 1{H ≤ S, U_H = -b}]`, `P_0 = P(H > S, U_S < 0)` and the risk
`r_TC(v) = 2v [2E[H ∧ S] + E_- + (1 - 4S) P_0]` of Lemma `lem:K2-rho`, formula `(eq:K2-rho)`; then
the terms of the three series of Lemma `lem:K2-series`, their truncations `r_{TC,J}` and the error
`ε_J` of Lemma `lem:K2-cell`.

## Conventions

* The Brownian motion is a process `B : ℝ≥0 → Ω → ℝ` (Mathlib's `IsPreBrownianReal`, as in
  `Incognita.Statements.P001.skorokhod_embedding`); clocks are in `ℝ≥0`, and `S : ℝ≥0`.
* `H ∧ S` is Mathlib's `hittingBtwn U {x | b ≤ |x|} 0 S` (the first clock in `[0, S]` at which
  `|U| ≥ b`, and `S` if there is none); the event `{H ≤ S}` is `∃ s ≤ S, b ≤ |U_s|`.
* `r_TC` is the formula `(eq:K2-rho)`, a function of `v`; the policy `TC(b, S)` and its risk
  `TwoArm.tcPolicyRisk` are in `Incognita.StochasticBandits.TwoArmPolicies`, and that this risk is
  the formula is Lemma `lem:K2-rho`.

## Main definitions

* `TwoArm.tcClock`, `TwoArm.tcWrongExit`, `TwoArm.tcWrongEnd`, `TwoArm.tcRisk`.
* `TwoArm.tcFreq`, `TwoArm.tcRho`, `TwoArm.tcClockTerm`, `TwoArm.tcExitTerm`, `TwoArm.tcEndTerm`,
  `TwoArm.tcRemC`, `TwoArm.tcRemG`, `TwoArm.tcRiskTrunc`, `TwoArm.tcRiskErr`.
-/

@[expose] public section

open MeasureTheory Real

open scoped NNReal

namespace Incognita.StochasticBandits.TwoArm

variable {Ω : Type*}

/-- The clock `H ∧ S` of the test [INC-P001, Definition `def:K2-tc`, Lemma `lem:K2-rho`]: the first
clock `s ∈ [0, S]` at which the statistic `U_s = μs + B_s` satisfies `|U_s| ≥ b`, and `S` if there
is none (Mathlib's `hittingBtwn`). -/
noncomputable def tcClock (B : ℝ≥0 → Ω → ℝ) (μ b : ℝ) (S : ℝ≥0) : Ω → ℝ≥0 :=
  hittingBtwn (fun s ω ↦ μ * s + B s ω) {x | b ≤ |x|} 0 S

/-- The cost of a wrong exit `E_- = E[(1 - 4H) 1{H ≤ S, U_H = -b}]` [INC-P001, Lemma
`lem:K2-rho`], `U_s = μs + B_s`: on the event that `|U|` reaches `b` by the clock `S`, the clock
`H` is `tcClock`. -/
noncomputable def tcWrongExit [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (μ b : ℝ)
    (S : ℝ≥0) : ℝ :=
  ∫ ω, Set.indicator {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b}
    (fun ω ↦ 1 - 4 * (tcClock B μ b S ω : ℝ)) ω ∂P

/-- The probability of a wrong commitment at the clock `S`, `P_0 = P(H > S, U_S < 0)` [INC-P001,
Lemma `lem:K2-rho`], `U_s = μs + B_s`. -/
noncomputable def tcWrongEnd [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (μ b : ℝ)
    (S : ℝ≥0) : ℝ :=
  P.real {ω | (¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧ μ * S + B S ω < 0}

/-- The risk of test-then-commit, formula `(eq:K2-rho)` of [INC-P001, Lemma `lem:K2-rho`]:
`r_TC(v) = 2v [2E[H ∧ S] + E_- + (1 - 4S) P_0]`, with the drift `μ = 2v`. -/
noncomputable def tcRisk [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (b : ℝ) (S : ℝ≥0)
    (v : ℝ) : ℝ :=
  2 * v * (2 * ∫ ω, (tcClock B (2 * v) b S ω : ℝ) ∂P + tcWrongExit P B (2 * v) b S +
    (1 - 4 * S) * tcWrongEnd P B (2 * v) b S)

/-- The frequency `ω_j = (2j + 1)π / (2b)` [INC-P001, Lemma `lem:K2-series`]. -/
noncomputable def tcFreq (b : ℝ) (j : ℕ) : ℝ := (2 * j + 1) * π / (2 * b)

/-- `ϱ(a) = e^{-aS}/a + 4(1 - e^{-aS}(1 + aS))/a²` [INC-P001, Lemma `lem:K2-series`]. -/
noncomputable def tcRho (S a : ℝ) : ℝ :=
  exp (-a * S) / a + 4 * (1 - exp (-a * S) * (1 + a * S)) / a ^ 2

/-- The term `j` of the series of `E[H ∧ S]` [INC-P001, Lemma `lem:K2-series`], prefactor
included: `(2 cosh(μb)/b) (-1)^j 2ω_j (1 - e^{-a_j S}) / (μ² + ω_j²)²`, `a_j = (ω_j² + μ²)/2`. -/
noncomputable def tcClockTerm (μ b S : ℝ) (j : ℕ) : ℝ :=
  2 * cosh (μ * b) / b * ((-1) ^ j * 2 * tcFreq b j *
    (1 - exp (-((tcFreq b j ^ 2 + μ ^ 2) / 2) * S)) / (μ ^ 2 + tcFreq b j ^ 2) ^ 2)

/-- The term `j` of the series of `E_-` [INC-P001, Lemma `lem:K2-series`], prefactor and sign
included: `-(e^{-μb}/(2b)) (-1)^j ω_j ϱ(a_j)`, `a_j = (ω_j² + μ²)/2`; so that
`E_- = 1/(1 + e^{2μb}) + ∑_j tcExitTerm μ b S j`. -/
noncomputable def tcExitTerm (μ b S : ℝ) (j : ℕ) : ℝ :=
  -(exp (-μ * b) / (2 * b)) * ((-1) ^ j * tcFreq b j * tcRho S ((tcFreq b j ^ 2 + μ ^ 2) / 2))

/-- The term `j` of the series of `P_0` [INC-P001, Lemma `lem:K2-series`], prefactor included:
`(e^{-μ²S/2}/b) e^{-ω_j²S/2} (μ + (-1)^j ω_j e^{-μb}) / (μ² + ω_j²)`. -/
noncomputable def tcEndTerm (μ b S : ℝ) (j : ℕ) : ℝ :=
  exp (-μ ^ 2 * S / 2) / b * (exp (-tcFreq b j ^ 2 * S / 2) *
    (μ + (-1) ^ j * tcFreq b j * exp (-μ * b)) / (μ ^ 2 + tcFreq b j ^ 2))

/-- `c_J = (2b/π)³ / (4(2J - 1)²)` [INC-P001, Lemma `lem:K2-series`]. -/
noncomputable def tcRemC (b : ℝ) (J : ℕ) : ℝ := (2 * b / π) ^ 3 / (4 * (2 * J - 1) ^ 2)

/-- `g_J = e^{-ω_J² S/2} / (1 - e^{-π ω_J S / b})` [INC-P001, Lemma `lem:K2-series`]. -/
noncomputable def tcRemG (b S : ℝ) (J : ℕ) : ℝ :=
  exp (-tcFreq b J ^ 2 * S / 2) / (1 - exp (-π * tcFreq b J * S / b))

/-- The truncated risk `r_{TC,J}(v)` [INC-P001, Lemma `lem:K2-cell`]: the right side of
`(eq:K2-rho)` with each of the three series of Lemma `lem:K2-series` truncated after `J` terms,
`μ = 2v`. -/
noncomputable def tcRiskTrunc (b S : ℝ) (J : ℕ) (v : ℝ) : ℝ :=
  2 * v * (2 * ∑ j ∈ Finset.range J, tcClockTerm (2 * v) b S j +
    (1 / (1 + exp (2 * (2 * v) * b)) + ∑ j ∈ Finset.range J, tcExitTerm (2 * v) b S j) +
    (1 - 4 * S) * ∑ j ∈ Finset.range J, tcEndTerm (2 * v) b S j)

/-- The error `ε_J(v) = 2v [2 (4 cosh(μb)/b) c_J + (1/(2b))(16 c_J + 2g_J/ω_J)
+ (1 - 4S) g_J (μ + ω_J)/(b ω_J²)]`, `μ = 2v` [INC-P001, Lemma `lem:K2-cell`]. -/
noncomputable def tcRiskErr (b S : ℝ) (J : ℕ) (v : ℝ) : ℝ :=
  2 * v * (2 * (4 * cosh (2 * v * b) / b * tcRemC b J) +
    1 / (2 * b) * (16 * tcRemC b J + 2 * tcRemG b S J / tcFreq b J) +
    (1 - 4 * S) * (tcRemG b S J * (2 * v + tcFreq b J) / (b * tcFreq b J ^ 2)))

/-! ### Checks (AGENTS.md §6.4) -/

/-- **Known case**: without drift the risk vanishes (`v = 0`: the two arms are equal). -/
lemma tcRisk_zero [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (b : ℝ) (S : ℝ≥0) :
    tcRisk P B b S 0 = 0 := by
  simp [tcRisk]

/-- **Known case**: the clock `H ∧ S` is at most `S`. -/
lemma tcClock_le (B : ℝ≥0 → Ω → ℝ) (μ b : ℝ) (S : ℝ≥0) (ω : Ω) : tcClock B μ b S ω ≤ S :=
  hittingBtwn_le ω

/-- **Known case**: if `|U_0| = |B_0| ≥ b` the test stops at once. -/
lemma tcClock_eq_zero {B : ℝ≥0 → Ω → ℝ} {μ b : ℝ} {S : ℝ≥0} {ω : Ω} (h : b ≤ |B 0 ω|) :
    tcClock B μ b S ω = 0 :=
  le_antisymm (hittingBtwn_le_of_mem le_rfl zero_le (by simpa using h)) zero_le

end Incognita.StochasticBandits.TwoArm
