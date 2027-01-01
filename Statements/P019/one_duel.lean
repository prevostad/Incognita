/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:oneduel`: one duel

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped Finset

/-- [INC-P019, Lemma `lem:oneduel`] Let `F` be a class, `box` a logarithmic box on `F` and
`P, Q ∈ F` with `m(P) ≠ m(Q)`. There is `κ₀ ≥ 1`, which depends on `box`, `P`, `Q` only, such that
for every `j ≥ 1`, when the box plays the instance `(P, Q)` for `T_j` rounds, the verdict of
Definition `def:duel` is wrong with probability at most `4 κ₀ β_j e^{-β_j}`. Consequently, for `j`
larger than a number that depends on `box`, `β₀`, `P`, `Q`, the bounds (i) to (iii) of Lemma
`lem:votes` hold for the verdicts of `4 m_j` independent such runs, with `b = β_j`, `η = η_j` and
`m = m_j`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`.
* `κ₀` is chosen before `β₀ ≥ 1`, and the bound on `j` after it.
* The verdict "the first arm is worse" is `N_1(T_j) ≤ T_j / 2`. It is right if and only if
  `m(P) < m(Q)`: so the verdict is wrong when `N_1(T_j) ≤ T_j / 2 ↔ m(P) < m(Q)` is false.
* A run enters the consequence through its number `Y i` of pulls of the first arm, which gives its
  verdict: the `Y i`, `i < 4 m_j`, are independent with the law of `N_1(T_j)`. By `chain_law` this
  covers the duels of a chain. -/
theorem Incognita.Statements.P019.one_duel {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] ≠ Q[id]) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ β₀ : ℝ, 1 ≤ β₀ →
      (∀ j : ℕ, 1 ≤ j → (trajMeasure box (Environment.bandit (pairBandit P Q))).real
        {ω | ¬ ((pullCount IT.action 0 (Lift.duelLength β₀ j) ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔
          P[id] < Q[id])} ≤ 4 * κ₀ * Lift.beta β₀ j * Real.exp (-Lift.beta β₀ j)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Y : ℕ → Ω → ℕ),
        (∀ i < 4 * Lift.numDuels β₀ j, HasLaw (Y i)
          ((trajMeasure box (Environment.bandit (pairBandit P Q))).map
            (pullCount IT.action 0 (Lift.duelLength β₀ j))) μ) →
        iIndepFun (fun i : Fin (4 * Lift.numDuels β₀ j) ↦ Y i) μ →
          μ.real {ω | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
              #{i ∈ Finset.range (Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-((1 + Lift.eta β₀ j / 4) * j)) ∧
          μ.real {ω | 2 * Lift.numDuels β₀ j ≤
              #{i ∈ Finset.range (4 * Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-(3 * j / 2)) ∧
          μ.real {ω | Lift.eta β₀ j * Lift.numDuels β₀ j <
              #{i ∈ Finset.range (Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-(Lift.numDuels β₀ j / (2 * Lift.beta β₀ j))) := by
  sorry
