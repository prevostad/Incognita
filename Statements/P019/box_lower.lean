/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `lem:boxlower`: the lower bound for a box

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:boxlower`] Let `box` be a logarithmic box on the class `F` and `P, Q ∈ F`
with `m(P) < m(Q)`. Then `liminf_T E_{P,Q}[N_1(T)] / log T ≥ 1 / 𝒦_F(P, m(Q))`. In particular
`𝒦_F(P, m(Q)) > 0`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The paper's arm `1` is the arm `0` of `pairBandit P Q`,
of law `P`. -/
theorem Incognita.Statements.P019.box_lower {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    (LMLExplore.Bandits.dInf F P Q[id])⁻¹ ≤
      liminf (fun T : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 T ω : ℝ)
        ∂(trajMeasure box (Environment.bandit (pairBandit P Q)))) / Real.log T)) atTop ∧
    0 < LMLExplore.Bandits.dInf F P Q[id] := by
  sorry
