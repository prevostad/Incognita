/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmPolicies

/-! # P001, `lem:K2-lip`, second claim: the risk of the batched test is Lipschitz in the half-gap

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-lip`, second claim] Let `b > 0` and `S ∈ (0, 1/4]` (Definition
`def:K2-tc`). For every admissible batch length `δ` (`1/δ ∈ ℕ`, `4S/δ ∈ ℕ`), the risk
`v ↦ r(TC_δ(b, S), h)` of the batched test at an instance `h` of half-gap `v` satisfies, for
`v ≥ 0`, `|d/dv r(TC_δ(b, S), h)| ≤ 2 + 4v√S`.

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`); an instance with half-gap `v` is
  `h = (m + v, m - v)`, and the claim is asserted for every common mean `m` (the risk does not
  depend on it).
* `TC_δ(b, S)` with `δ = 1/N` is the batched policy `TwoArm.tcBatched b S N hN` run on a strong
  model `(P, U, Y)` of the limit game (`LimitGame.IsStrongModel (Fin 2) P U Y`, Definition
  `def:g-pol`), with risk `(tcBatched b S N hN).risk P U Y h` in `[0, ∞]`; the derivative is that
  of its real value `toReal` (the risk is at most the gap `2|v|` times the horizon `1`, hence
  finite). Admissible means `4SN ∈ ℕ`.
* The derivative is a derivative within `[0, ∞)` (`HasDerivWithinAt` on `Set.Ici 0`), as in
  `twoArm_tc_lipschitz` (the first claim): a derivative at `v > 0`, the right derivative at
  `v = 0`; the statement asserts that it exists. -/
theorem Incognita.Statements.P001.twoArm_tc_lipschitz_batched
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (N : ℕ) (hN : 0 < N) (hNS : ∃ L : ℕ, (L : ℝ) = 4 * S * N) (m : ℝ) :
    ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ,
      HasDerivWithinAt (fun v ↦
          ((Incognita.StochasticBandits.TwoArm.tcBatched b S N hN).risk P U Y
            ![m + v, m - v]).toReal) r' (Set.Ici 0) v ∧
        |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  sorry
