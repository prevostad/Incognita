/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P009, `lem:crossing`(i): crossing of a boundary with a drift

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:crossing`(i)] Let `(S_n)` be a random walk with `𝒩(0, 1)` steps, and
let `b > 0`, `γ > 0` and `m ≥ 1`. Then
`P(∃ n ≤ m : S_n ≤ -γ n - b √n) ≤ ∑_{n ≥ 1} Φ̄(b + γ √n) ≤ Ψ₂(-b) / γ²`.

Differences of form with the paper (`blueprint.md`, decision 21):
* The steps are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent (`iIndepFun`) of law
  `𝒩(0, 1)` (`HasLaw`, Mathlib's `gaussianReal 0 1`), and `S_n = ∑_{i < n} ξ i`; the times are the
  `n` with `1 ≤ n ≤ m` (the paper's `n ≤ m`, the walk being indexed from `1`).
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`, and `Ψ₂(-b) = E[(Z - b)₊²]` (the paper's
  `Ψ₂(x) = E[(Z + x)₊²]`, `Z ∼ 𝒩(0, 1)`) is `∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1`.
* The sum over `n ≥ 1` is the real series over `n + 1`, `n ∈ ℕ`, stated with its summability (a
  `tsum` of a series that is not summable is `0`); the probability is the measure `ℙ` of the event,
  in `ℝ≥0∞`, compared with `ENNReal.ofReal` of the series. -/
theorem Incognita.Statements.P009.crossing_drift {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) {m : ℕ}
    (hm : 1 ≤ m) :
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    Summable (fun n : ℕ ↦ Φbar (b + γ * √((n : ℝ) + 1))) ∧
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧
          ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ≤
        ENNReal.ofReal (∑' n : ℕ, Φbar (b + γ * √((n : ℝ) + 1))) ∧
      ∑' n : ℕ, Φbar (b + γ * √((n : ℝ) + 1)) ≤
        (∫ z, max (z - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) / γ ^ 2 := by
  sorry
