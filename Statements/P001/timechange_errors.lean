/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Stopping

/-! # P001, `lem:timechange`: time-change errors

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:timechange`] In the setting of Lemma `lem:skor` (a law `ν̄`, `m₄`, `v̄`,
a standard Brownian motion `B`, i.i.d. uniform variables `(V_j)` independent of `B`, the
filtration `𝔅`, and the stopping times `0 = ρ_0 ≤ ρ_1 ≤ ⋯` of that lemma), let `v := Var ρ_1`.
Then for every integer `T ≥ 1`: (i) `E[max_{n ≤ T} (ρ_n - n)²] ≤ 4 T v`;
(ii) `E[(B(ρ_T) - B(T))²] = E|ρ_T - T| ≤ √(T v)`.

Differences of form with the paper:

* The setting of Lemma `lem:skor` is written as in the frozen statement
  `Incognita.Statements.P001.skorokhod_embedding` (its docstring gives the encodings): the
  hypotheses on `ν̄`, `B`, `V`, `𝔅`, then the stopping times `ρ`, which are any family with the
  properties that Lemma `lem:skor` asserts (`𝔅`-stopping times in `WithTop ℝ≥0`, `ρ_0 = 0`,
  nondecreasing, a.s. finite, (i) the pairs `(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` i.i.d. and
  `B(ρ_1) ∼ ν̄`, (ii) `E ρ_1 = 1`, `E ρ_1² ≤ v̄`): "the stopping times of Lemma `lem:skor`" are
  those given by that lemma, and the claims hold for every such family.
* `v` is given by its defining equation `v = Var ρ_1` (Mathlib's `variance` of the real
  variable `(ρ 1 ω).untopA`, finite since `E ρ_1² ≤ v̄`). The paper's remark `v ≤ E ρ_1² ≤ v̄` is
  not part of the statement.
* The expectations are lower Lebesgue integrals in `[0, ∞]` of the nonnegative variables
  `ofReal (max_{n ≤ T} (ρ_n - n)²)` (the maximum over `n ≤ T` as a supremum in `[0, ∞]`),
  `ofReal ((B(ρ_T) - B(T))²)` and `ofReal |ρ_T - T|`; `B(ρ_T)` is `stoppedValue B (ρ T)`, the
  real value of `ρ n` is `(ρ n ω).untopA`, and the bounds are `ofReal (4 T v)` and
  `ofReal √(T v)`. The equality and the bound of (ii) are two conjuncts. -/
theorem Incognita.Statements.P001.timechange_errors
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (nubar : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure nubar]
    (h1 : ∫ y, y ∂nubar = 0) (h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (h4 : MeasureTheory.Integrable (fun y ↦ y ^ 4) nubar)
    (m₄ vbar : ℝ) (hm₄ : m₄ = ∫ y, y ^ 4 ∂nubar)
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (V : ℕ → Ω → ℝ) (hVm : ∀ j, Measurable (V j))
    (hV : ∀ j, MeasureTheory.pdf.IsUniform (V j) (Set.Icc 0 1) P)
    (hVi : ProbabilityTheory.iIndepFun V P)
    (hVB : ProbabilityTheory.IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (𝔅 : MeasureTheory.Filtration NNReal mΩ)
    (h𝔅 : ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance)
    (ρ : ℕ → Ω → WithTop NNReal)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (hρmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω)
    (hρst : ∀ j, MeasureTheory.IsStoppingTime 𝔅 (ρ j)) (hρfin : ∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤)
    (hρi : ProbabilityTheory.iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω)) P)
    (hρd : ∀ j, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ 1) ω - MeasureTheory.stoppedValue B (ρ 0) ω)) P P)
    (hρlaw : ProbabilityTheory.HasLaw (MeasureTheory.stoppedValue B (ρ 1)) nubar P)
    (hρ1 : ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ∂P = 1)
    (hρ2 : ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ^ 2 ∂P ≤ ENNReal.ofReal vbar)
    (v : ℝ) (hv : v = ProbabilityTheory.variance (fun ω ↦ ((ρ 1 ω).untopA : ℝ)) P) :
    ∀ T : ℕ, 1 ≤ T →
      ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n ω).untopA : ℝ) - n) ^ 2) ∂P ≤
          ENNReal.ofReal (4 * T * v) ∧
      ∫⁻ ω, ENNReal.ofReal ((MeasureTheory.stoppedValue B (ρ T) ω - B T ω) ^ 2) ∂P =
          ∫⁻ ω, ENNReal.ofReal |((ρ T ω).untopA : ℝ) - T| ∂P ∧
      ∫⁻ ω, ENNReal.ofReal |((ρ T ω).untopA : ℝ) - T| ∂P ≤
          ENNReal.ofReal (Real.sqrt (T * v)) := by
  sorry
