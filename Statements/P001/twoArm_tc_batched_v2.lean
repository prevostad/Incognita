/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmGridTest

/-! # P001, `lem:K2-conv` (version 4): the batched versions of test-then-commit

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. It states `lem:K2-conv` for the
policy of version 4 (erratum E2: the grid of `TC_δ(b, S)` contains the time `4S`, and the
convergence runs along every `δ` with `1/δ ∈ ℕ`); `Incognita.Statements.P001.twoArm_tc_batched`
(version 3, `4SN ∈ ℕ`) stays and is not superseded. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-conv`] Let `b > 0`, `S ∈ (0, 1/4]` and `M > 0`. Then
`sup_{|v| ≤ M} |r(TC_δ(b, S), h) - r_TC(v)| → 0` as `δ → 0` along the batch lengths with
`1/δ ∈ ℕ` (the grid of `TC_δ(b, S)` contains the time `4S`, Definition `def:K2-tc`). Hence
`V^♭([-M, M]²) ≤ sup_v r_TC(v)` for every `M`, and `V_2 ≤ sup_v r_TC(v)`.

Differences of form with the paper:

* The two arms are `Fin 2` (arm `1` of the paper is `0`); an instance with half-gap `v` is
  `h = (m + v, m - v)` (`![m + v, m - v]`), and the convergence is asserted uniformly in `m` as
  well (the risks do not depend on `m`).
* The policies are run on a strong model `(P, U, Y)` of the limit game
  (`LimitGame.IsStrongModel (Fin 2) P U Y`, Definition `def:g-pol`). `TC_δ(b, S)` with `δ = 1/N`
  is the batched policy `TwoArm.tcBatchedEnd b S N hN` (decision times `j/N`, `j ≤ N`, and `4S`),
  with risk `(tcBatchedEnd b S N hN).risk P U Y h`; `r_TC(v) = r(TC(b, S), h)` is
  `TwoArm.tcPolicyRisk P Y b S h` (Lemma `lem:K2-rho`), and `sup_v r_TC(v)` is
  `⨆ v, tcPolicyRisk P Y b S ![v, -v]`. All risks and values are in `[0, ∞]`.
* The limit along the batch lengths `δ = 1/N`, `N ≥ 1`, is written `∀ ε > 0, ∃ N₀, ∀ N ≥ N₀`,
  and `|a - r| ≤ ε` as `a ≤ r + ε ∧ r ≤ a + ε` in `[0, ∞]`.
* `V^♭([-M, M]²)` is `LimitGame.batchedValueOn (Fin 2) P U Y` of the box
  `Set.univ.pi fun _ ↦ Set.Icc (-M) M`, and `V_2` is `LimitGame.value (Fin 2)`. -/
theorem Incognita.Statements.P001.twoArm_tc_batched_v2
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (M : ℝ) (hM : 0 < M) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N → ∀ m v : ℝ, |v| ≤ M →
        (Incognita.StochasticBandits.TwoArm.tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v] ≤
            Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] +
              ENNReal.ofReal ε ∧
          Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] ≤
            (Incognita.StochasticBandits.TwoArm.tcBatchedEnd b S N hN).risk P U Y
                ![m + v, m - v] +
              ENNReal.ofReal ε) ∧
    Incognita.StochasticBandits.LimitGame.batchedValueOn (Fin 2) P U Y
        (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] ∧
    Incognita.StochasticBandits.LimitGame.value (Fin 2) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] := by
  sorry
