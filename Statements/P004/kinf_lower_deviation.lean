/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P004, `lem:pa-assumptions`(b): lower deviations of `𝒦_inf` above the mean

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:pa-assumptions`(b)] Let `P ∈ ℳ_1`, let `X_1, X_2, …` be i.i.d. of law
`P`, and `P̂_n = P̂[X_{1:n}]`. Let `m(P) < μ < 1`, `λ⋆ = λ⋆(P, μ)`,
`V = log (1 - λ⋆ (X_1 - μ))` and `C = E[V² e^{V⁻/2}]`. Then `0 < C < ∞`, and for every `n ≥ 1`
and every `d ∈ (0, C/2]`, `ℙ(𝒦_inf(P̂_n, μ) ≤ 𝒦_inf(P, μ) - d) ≤ exp(-n d² / (2C))`.

Differences of form with the paper:
* `ℳ_1 = 𝒮_1 \ {δ_1}` is `semiBoundedMomentLaws 1 \ {Measure.dirac 1}`; `m(P)` is
  `∫ x, id x ∂P`; `λ⋆(P, μ)` is `dualMaximiser P μ` (Definition `def:rate`).
* The i.i.d. sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, each `X n` of law `P`
  (`HasLaw`) and the family independent (`iIndepFun`); the paper's `X_1, …, X_n` are
  `X 0, …, X (n - 1)`, and `P̂_n` is `(n : ℝ≥0∞)⁻¹ • ∑_{l < n} Measure.dirac (X l ω)`.
* `C` is a binder with its definition as hypothesis `hC`: the lower integral, in `ℝ≥0∞`, of
  `V² e^{V⁻/2}` against `P`, with `V = Real.log (1 - λ⋆ (x - μ))` and `V⁻ = max (-V) 0`
  (`Real.log` differs from `log` on a `P`-null set, `lem:optimizer`(b)). `0 < C < ∞` is stated
  in `ℝ≥0∞`, and `C` enters the bound through `ENNReal.toReal`.
* `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`; `𝒦_inf(P, μ)` is finite (`lem:optimizer`(a)) and
  enters through `ENNReal.toReal`. The event compares `𝒦_inf(P̂_n, μ) ∈ [0, ∞]` with a real
  number in `EReal`; its probability is the measure `ℙ` of the event, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P004.kinf_lower_deviation {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
      {MeasureTheory.Measure.dirac 1})
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {μ : ℝ} (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {C : ENNReal}
    (hC : C = ∫⁻ x, ENNReal.ofReal
      (Real.log (1 - Incognita.StochasticBandits.dualMaximiser P μ * (x - μ)) ^ 2 *
        Real.exp (max (-Real.log (1 - Incognita.StochasticBandits.dualMaximiser P μ * (x - μ)))
          0 / 2)) ∂P) :
    0 < C ∧ C < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ d : ℝ, 0 < d → d ≤ C.toReal / 2 →
        ℙ {ω | ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω)) μ :
              ENNReal) : EReal) ≤
            (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal -
              d : ℝ) : EReal)} ≤
          ENNReal.ofReal (Real.exp (-(n * d ^ 2 / (2 * C.toReal)))) := by
  sorry
