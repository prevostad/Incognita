/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `lem:transfer`: the regrets at all times converge to the risks of one limit policy -/

@[expose] public section

/-- [INC-P017, Lemma `lem:transfer`] (version 2 of the paper) Let `ν₀, D, s`, the constant `c > 0`
and the laws `ν^{(T,y)}` be as in Lemma `lem:local`, let `T_j → ∞` and let `π_j` be policies. There
are `Q ∈ 𝒲` and a subsequence along which, for all `u ∈ (0, 1]` and `h ∈ D^K`,
`R_{⌊u T_j⌋}(π_j, ν^{(T_j,h)}) / √T_j → c r_u(Q, h)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "As in Lemma `lem:local`" is `IsLocalFamily C ν₀ D s c p`, which contains `c > 0` and the
  conclusions (a), (b), (c) of that lemma. Its bound `c ≥ σ̄ - ε'` is not a hypothesis: it is true
  of every `c` for `ε'` large, so it restricts nothing. That `𝒞` is rich is not assumed; the proof
  does not use it.
* A policy is an LML learner `Algorithm Unit α ℝ`, and `(T_j)` is a sequence of integers.
* `ν^{(T,h)}` is `localInstance ν₀ p T h`, a Markov kernel for `T` large when `h ∈ D^K`. Its regret
  `R_n(π, ν)` is `worstCaseRegret π {ν} n`, the supremum over the single instance `ν`, in `[0, ∞]`;
  it is `0` when `ν` is not a Markov kernel, which happens for finitely many `j` only and does not
  change the limit. The rounds are `0, …, n - 1` (the paper's `1, …, n`).
* The subsequence is a strictly increasing `φ`, the same for all `u` and `h`. The risk is
  `LimitGame.riskAt Q h u` (Definition `def:risk`), in `[0, ∞]`. -/
theorem Incognita.Statements.P017.transfer_regret
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {ν₀ : MeasureTheory.Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ}
    {c : ℝ} {p : ℕ → ℝ → ℝ → ℝ}
    (hloc : Incognita.StochasticBandits.IsLocalFamily C ν₀ D s c p)
    {T : ℕ → ℕ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (alg : ℕ → Learning.Algorithm Unit α ℝ) :
    ∃ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) (φ : ℕ → ℕ),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧ StrictMono φ ∧
      ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ, (∀ k, h k ∈ D) →
        Filter.Tendsto (fun j ↦
          Incognita.StochasticBandits.worstCaseRegret (alg (φ j))
              {Incognita.StochasticBandits.localInstance ν₀ p (T (φ j)) h}
              ⌊(u : ℝ) * T (φ j)⌋₊ /
            ENNReal.ofReal (Real.sqrt (T (φ j))))
          Filter.atTop
          (nhds (ENNReal.ofReal c * Incognita.StochasticBandits.LimitGame.riskAt Q h u)) := by
  sorry
