/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:tail`: the cost of wrong estimates

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:tail`] In the setting of Assumption `ass:level`, let `a` be a sub-optimal
arm and `E_ℓ` the event of Lemma `lem:targets`: `b_ℓ ≠ a` and `|K̂_ℓ(a) - 𝒦_a| > ω_ℓ 𝒦_a / 4`. For
every `y ≥ 0`, `P_ν(∃ ℓ ≥ i₀ + 2 : h_ℓ > y, E_ℓ) ≤ P₁(y) + P₂(y) + P₃(y) + P₄(y)`, where
`P₁(y) = (6 C₁ / Δ_min) e^(-Δ_min y / (12 X))`, `P₂(y) = 2 K ∑_{n > y} e^(-2 ρ̄² n^(1/3))`,
`P₃(y) = D_a ∑_{n > y/κ̄} n^(2/3) e^(-c_a n^(1/4))` and
`P₄(y) = K ∑_{n > y/X} e^(-(1 - m⋆)² n / 2)`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* The paper's index `e` is `ℓ`, since `e` is the numbering of the arms. `m⋆` and `𝒦_a` (`ms`, `Ka`)
  and the event `E_ℓ` are written as in `Incognita.Statements.P014.targets_le`.
* The constants of Definition `def:const` are `TwoAhead.leaderConst K m⋆ Δ_min`,
  `TwoAhead.rhoBar m⋆ 𝒦_a`, `TwoAhead.devConst m⋆ 𝒦_a`, `TwoAhead.kappaBar m⋆` and
  `TwoAhead.devRate m⋆ 𝒦_a`, with `Δ_min = minGap ν`.
* The probability is the real number `Measure.real`. Each series is the sum over the subtype of the
  integers `n` above the bound, so `n ≥ 1`; the three series converge, since `ρ̄`, `c_a` and
  `1 - m⋆` are positive (`TwoAhead.rates_pos`). -/
theorem Incognita.Statements.P014.wrong_estimates_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal)
    {y : ℝ} (hy : 0 ≤ y) :
    (trajMeasure (twoAhead e g lev U) (Environment.bandit ν)).real
        {ω | ∃ ℓ, i₀ + 2 ≤ ℓ ∧ y < lev (g.t ℓ) ∧
          TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω) ≠ a ∧
            (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) a = ⊤ ∨
              TwoAhead.margin g lev ℓ * Ka / 4 <
                |(TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) a).toReal - Ka|)} ≤
      6 * TwoAhead.leaderConst (Fintype.card α) ms (minGap ν) / minGap ν *
          Real.exp (-(minGap ν * y / (12 * X))) +
        2 * Fintype.card α * ∑' n : {n : ℕ // y < n},
          Real.exp (-(2 * TwoAhead.rhoBar ms Ka ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) +
        TwoAhead.devConst ms Ka * ∑' n : {n : ℕ // y / TwoAhead.kappaBar ms < n},
          (n : ℝ) ^ (2 / 3 : ℝ) *
            Real.exp (-(TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ))) +
        Fintype.card α * ∑' n : {n : ℕ // y / X < n},
          Real.exp (-((1 - ms) ^ 2 * (n : ℝ) / 2)) := by
  sorry
