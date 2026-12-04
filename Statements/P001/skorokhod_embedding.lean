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

/-! # P001, `lem:skor`: Skorokhod embedding of a random walk

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:skor`] Let `ν̄` be a law on `ℝ` with `∫ y ν̄(dy) = 0`,
`∫ y² ν̄(dy) = 1` and `m₄ := ∫ y⁴ ν̄(dy) < ∞`; `v̄ := (5/3 + 2 √(2/3)) m₄`; let `B` be a standard
Brownian motion and `(V_j)_{j ≥ 1}` i.i.d. uniform variables on `[0, 1]` independent of `B`, and
`𝔅_u := σ(V_j : j ≥ 1) ∨ σ(B(v) : v ≤ u)`. Then there are a.s. finite `𝔅`-stopping times
`0 =: ρ_0 ≤ ρ_1 ≤ ρ_2 ≤ ⋯` such that: (i) the pairs `(ρ_j - ρ_{j-1}, B(ρ_j) - B(ρ_{j-1}))`,
`j ≥ 1`, are i.i.d., and `B(ρ_1) ∼ ν̄`; (ii) `E ρ_1 = 1` and `E ρ_1² ≤ v̄`.

Differences of form with the paper:

* The probability space is any `(Ω, P)`. A standard Brownian motion is a process
  `B : ℝ≥0 → Ω → ℝ` with Mathlib's `IsPreBrownianReal B P` (the finite-dimensional laws of the
  Brownian motion, so `B(0) = 0` a.s.), measurable coordinates, and continuous paths (every path,
  the usual definition [RY99]; the stopping times are those of the raw filtration `𝔅`).
* The uniform variables are indexed from `0`: `V : ℕ → Ω → ℝ` (`V j` is the paper's `V_{j+1}`),
  measurable, with `pdf.IsUniform (V j) [0, 1] P` (law `Lebesgue|_{[0,1]}`), `iIndepFun V P`, and
  independent of `B`: the sequence `(V_j)_j` and the process `(B(t))_t` are independent random
  elements of `ℕ → ℝ` and `ℝ≥0 → ℝ` (product σ-algebras). The measurability of `B(t)` and `V_j`
  is also implied by `𝔅` being a filtration of `Ω`.
* `𝔅` is a Mathlib `Filtration ℝ≥0` given by its defining equation
  `𝔅 u = (⨆ j, σ(V j)) ⊔ ⨆ v ≤ u, σ(B v)`.
* A law with these moments: a probability measure `ν̄` with `∫ y = 0`, `∫ y² = 1` (Bochner
  integrals; the second forces `y²`, hence `y`, to be integrable) and `y ↦ y⁴` integrable;
  `m₄`, `v̄` are given by their defining equations.
* The stopping times take values in `WithTop ℝ≥0` (Mathlib's `IsStoppingTime`), are a.s. finite
  (`∀ᵐ ω, ρ j ω ≠ ⊤`), and `B(ρ_j)` is Mathlib's `stoppedValue B (ρ j)`; their real values are
  `(ρ j ω).untopA` (any value where `ρ j ω = ⊤`, a null set). The pair of index `j : ℕ` is the
  paper's pair `j + 1`: `(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` in `ℝ × ℝ`; "i.i.d." is
  `iIndepFun` and every pair `IdentDistrib` to the first.
* `E ρ_1 = 1` and `E ρ_1² ≤ v̄` are lower Lebesgue integrals in `[0, ∞]` (the first says that
  `ρ_1` is integrable). -/
theorem Incognita.Statements.P001.skorokhod_embedding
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
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance) :
    ∃ ρ : ℕ → Ω → WithTop NNReal,
      (∀ ω, ρ 0 ω = 0) ∧ (∀ j ω, ρ j ω ≤ ρ (j + 1) ω) ∧
      (∀ j, MeasureTheory.IsStoppingTime 𝔅 (ρ j)) ∧ (∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤) ∧
      ProbabilityTheory.iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω)) P ∧
      (∀ j, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ 1) ω - MeasureTheory.stoppedValue B (ρ 0) ω)) P P) ∧
      ProbabilityTheory.HasLaw (MeasureTheory.stoppedValue B (ρ 1)) nubar P ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ∂P = 1 ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ^ 2 ∂P ≤ ENNReal.ofReal vbar := by
  sorry
