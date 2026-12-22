/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:ma3-normal`(ii): the cost function of `MA-3`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:ma3-normal`(ii)] In the setting of Appendix `sec:pf-ma3` (`k_M > 0`,
`c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`, `ϑ ∈ [0, 1]`, `e^y < 2 √π`; `K` arms, horizon `T ≥ 3`), let `ℓ_T`
be the plateau and `Λ_T(n)` the level of `MA-3`, `b_n = √(2 Λ_T(n))`, `c̄ = c_M + γ log (1 + Y₀)`;
let `S_n` be the sum of `n` i.i.d. variables of law `𝒩(0, 1)` (the centred sum of the first `n`
samples of a sub-optimal arm) and `τ(w) = min {n ≥ 1 : S_n / n + b_n / √n < w}` (`min ∅ = ∞`). Let
`k̃(w) = #{s ≥ 1 : w √s - b_s < -√(2 log log T)}` and
`Ψ(w) = min {ℓ_T + 5.2, 1/2 + Λ_T(max {k̃(w), 1}) + Λ_T(1) Φ̄(√(2 log log T)),
1 + c̄ + log (1 + T w² / (k_M K))}`. Then, for every `w > 0`, `(w²/2) (E τ(w) - 1) ≤ Ψ(w)`, and each
of the three terms of the minimum is non-decreasing in `w`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 20, 21, 30):
* `k_M`, `c_M` are written `kM`, `cM`, the shift `y`; `ℓ_T` is `ma3Plateau cM y T` and `Λ_T(n)` is
  `ma3Level kM cM γ Y₀ y ϑ K T n` (Section `sec:ma3`), `K ≥ 2` and `T` natural numbers (the
  number of arms and a horizon, the paper's conventions).
* The horizon is `T ≥ 3`, which the paper does not state (erratum `E1`): `log log T` (in `ℓ_T`,
  `Λ_T` and `√(2 log log T)`) is undefined at `T = 1`, and `√(2 log log 2)` is not real, so that
  Mathlib's junk values (`Real.log 0 = 0`, `√x = 0` for `x < 0`) would give the statement another
  meaning. `T ≥ 3` is the horizon of `thm:ma3`(i) and `lem:blocks`; part (ii) of `thm:ma3` uses
  the lemma for `T ≥ T₀ ≥ 3`.
* The variables are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent of law `𝒩(0, 1)`,
  and `S_n = ∑_{i < n} ξ i` (decision 21).
* `τ(w)` is valued in `ℕ∞` (the infimum in `ℕ∞` of the image of the set of the counts, `⊤` when it
  is empty) and `E τ(w)` is its lower Lebesgue integral; the bound is in `ℝ≥0∞`, with
  `ENNReal.ofReal` of `w²/2` and of `Ψ(w)`, so that it also asserts `E τ(w) < ∞` (decision 20).
* `k̃(w)` is the cardinal `Set.ncard` of the set, which is finite (`w √s - b_s → ∞`); `Φ̄(x)` is
  `cdf (gaussianReal 0 1) (-x)`.
* The first term of the minimum, `ℓ_T + 5.2`, does not depend on `w`; the monotonicity of the
  other two is stated on `w > 0` (`MonotoneOn … (Ioi 0)`). -/
theorem Incognita.Statements.P009.ma3_normal_cost {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λ : ℕ → ℝ := fun n ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T n
    let b : ℕ → ℝ := fun n ↦ √(2 * Λ n)
    let cbar := cM + γ * Real.log (1 + Y₀)
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let τ : ℝ → Ω → ℕ∞ := fun w ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      S n ω / n + b n / √(n : ℝ) < w})
    let kt : ℝ → ℕ := fun w ↦
      {s : ℕ | 1 ≤ s ∧ w * √(s : ℝ) - b s < -√(2 * Real.log (Real.log T))}.ncard
    let second : ℝ → ℝ := fun w ↦
      1 / 2 + Λ (max (kt w) 1) + Λ 1 * Φbar (√(2 * Real.log (Real.log T)))
    let third : ℝ → ℝ := fun w ↦ 1 + cbar + Real.log (1 + T * w ^ 2 / (kM * K))
    let Ψ : ℝ → ℝ := fun w ↦ min (min (ℓT + 5.2) (second w)) (third w)
    (∀ w : ℝ, 0 < w →
      ENNReal.ofReal (w ^ 2 / 2) * (∫⁻ ω, (τ w ω : ℝ≥0∞) ∂ℙ - 1) ≤ ENNReal.ofReal (Ψ w)) ∧
      MonotoneOn second (Set.Ioi 0) ∧ MonotoneOn third (Set.Ioi 0) := by
  sorry
