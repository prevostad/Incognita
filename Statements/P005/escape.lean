/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P005, `lem:escape`: compactness modulo the affine group

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:escape`] Let `κ > 1`, let `P` be a law that is not a Dirac mass,
`P_n → P` weakly, and `(c_n, s_n) ∈ ℝ × (0, ∞)` with `inf_n c_n > -∞`; let `R_n = τ_{c_n,s_n} P_n`.
Then there is a subsequence along which one of the following holds:
(a) `(c_n, s_n) → (c, s) ∈ ℝ × (0, ∞)` and `liminf_n 𝒦_𝒢(R_n) ≥ 𝒦_𝒢(τ_{c,s} P)`;
(b) `liminf_n 𝒦_𝒢(R_n) ≥ 𝒦_∞(κ)`.

Differences of form with the paper:
* The laws `P` and `P_n` are elements of Mathlib's `ProbabilityMeasure ℝ`, whose topology is the
  weak convergence of the paper; `P_n → P` weakly is `Tendsto Pseq atTop (𝓝 P)`. "Not a Dirac
  mass" is `P ≠ δ_x` for every `x`. The sequences are indexed by `ℕ`; `inf_n c_n > -∞` is
  `BddBelow (Set.range c)`.
* `τ_{c,s} Q` is `Q.map (fun x ↦ (x - c) / s)`; `𝒦_𝒢` is `normalisedKinf κ`, in `ℝ≥0∞`, and the
  real `𝒦_∞(κ)` (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`.
* "A subsequence" is a strictly increasing `φ : ℕ → ℕ`, and the claims (a) and (b) are about the
  sequences `n ↦ c_{φ n}`, `s_{φ n}`, `R_{φ n}`; the convergence in (a) is in `ℝ × ℝ`, with
  `s > 0`; the `liminf` is `Filter.liminf` in `[0, ∞]`. -/
theorem Incognita.Statements.P005.escape {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.ProbabilityMeasure ℝ}
    (hPdirac : ∀ x : ℝ, (P : MeasureTheory.Measure ℝ) ≠ MeasureTheory.Measure.dirac x)
    {Pseq : ℕ → MeasureTheory.ProbabilityMeasure ℝ}
    (hPseq : Filter.Tendsto Pseq Filter.atTop (nhds P))
    {c s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hc : BddBelow (Set.range c)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ c₀ s₀ : ℝ, 0 < s₀ ∧
          Filter.Tendsto (fun n ↦ (c (φ n), s (φ n))) Filter.atTop (nhds (c₀, s₀)) ∧
          Incognita.StochasticBandits.normalisedKinf κ
              ((P : MeasureTheory.Measure ℝ).map fun x ↦ (x - c₀) / s₀) ≤
            Filter.liminf (fun n ↦ Incognita.StochasticBandits.normalisedKinf κ
              ((Pseq (φ n) : MeasureTheory.Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n)))
              Filter.atTop) ∨
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ≤
          Filter.liminf (fun n ↦ Incognita.StochasticBandits.normalisedKinf κ
            ((Pseq (φ n) : MeasureTheory.Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n)))
            Filter.atTop) := by
  sorry
