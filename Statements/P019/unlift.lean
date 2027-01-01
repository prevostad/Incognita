/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.UnliftBox

/-! # P019, `lem:unlift`: from batched to sequential

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:unlift`] Let `g` be a grid with limit `x > 1` and `π` a learner that is
logarithmic on `g` for the class `F`. Then the box `ϖ_π` of Definition `def:unlift`, here
`unliftBox g π ℓ₀ n₀`, is a logarithmic box on `F`. For all `P, Q ∈ F` with `m(P) < m(Q)`, its rate
at `(P, Q)` is at most `(1/x) limsup_ℓ E_{(P,Q),π}[N_1(t_ℓ)] / log t_ℓ`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. Here:
* `ℓ₀` and `n₀` are the integers that the definition takes, with the conditions that it gives:
  `B_{ℓ+2} ≥ t_{ℓ+2} / 2` for every `ℓ ≥ ℓ₀` (`hbatch`), and
  `s'_{n+1} - s'_n ≥ 4 m'_{n+1} t_{ℓ(n+1)+1}` for every `n ≥ n₀` (`hlong`, written without
  subtraction). The statement holds for all such integers.
* The `limsup` is the one of `gridConstant`, in `ℝ≥0∞`; the paper's arm `1` is the arm `0` of
  `pairBandit P Q`, of law `P`. -/
theorem Incognita.Statements.P019.unlift {F : Set (Measure ℝ)} (hF : IsLawClass F) {g : Grid 2}
    {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x)) {π : Algorithm Unit (Fin 2) ℝ}
    (hπ : IsLogarithmicOnGrid F g π) {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀)
    (hbatch : ∀ ℓ, ℓ₀ ≤ ℓ → (g.t (ℓ + 2) : ℝ) / 2 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀)
    (hlong : ∀ n, n₀ ≤ n → UnliftBox.phaseEnd n + 4 * UnliftBox.numTrials g ℓ₀ (n + 1) *
      UnliftBox.trialLength g ℓ₀ (n + 1) ≤ UnliftBox.phaseEnd (n + 1)) :
    IsLogarithmicBox F (unliftBox g π ℓ₀ n₀) ∧
      ∀ P ∈ F, ∀ Q ∈ F, ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q], P[id] < Q[id] →
        boxRate (unliftBox g π ℓ₀ n₀) P Q ≤ ENNReal.ofReal (1 / x) *
          limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 (g.t ℓ) ω : ℝ)
            ∂(trajMeasure π (Environment.bandit (pairBandit P Q)))) / Real.log (g.t ℓ))) atTop := by
  sorry
