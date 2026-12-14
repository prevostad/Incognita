/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011, `thm:main`: (i), the trivial level is a lower bound over all rounds

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Theorem `thm:main`(i)] Let `x ∈ (1, ∞)`, let `π = (π^g)_g` be a learner of the
doubly anytime model `𝓜_0`, let `ν ∈ 𝒫` and let `a` be a sub-optimal arm of `ν`. Assume that, for
every grid `g ∈ 𝒢_x`, (H1) `π^g` is consistent at the batch ends of `g` and (H2)
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ < ∞`. Then, for every grid `g ∈ 𝒢_x`,
`liminf_(t → ∞) E_ν[N_a(t)] / log t ≥ x / 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper (common to the frozen statements of P011; the others refer to
this list):
* Arms: a finite type `α` with the discrete σ-algebra (`Fintype α`, `MeasurableSingletonClass α`),
  `K = Fintype.card α ≥ 2` (`hK`, Definition `def:instance`); `DecidableEq α` is needed to count
  pulls.
* Grids: `Grid (Fintype.card α)` [INC-P006, Definition `def:grid`]: ends `0 = t 0 < t 1 < ⋯` with
  `t 1 ≥ max(2, K)`; the ratio `x_ℓ` is `g.ratio ℓ`. The set `𝒢_x` of the grids with ratio limit
  `x` (Definition `def:conv`) is written `Filter.Tendsto g.ratio Filter.atTop (nhds x)`.
* Learners for imposed grids: a family `π : Grid (Fintype.card α) → Algorithm Unit α ℝ`, one LML
  algorithm per grid (the paper's `Π = (π^g)_g`; `Π` is a keyword of Lean); the paper's kernel
  `π^g_t` is `(π g).policy (t - 1)`. The doubly anytime model `𝓜_0` is `InfoModel 0 π`
  [INC-P006, Definition `def:infomodel`], whose conditions (a) and (b) are those of Definition
  `def:infomodel` of P011 with `k = 0`.
* Consistency at the batch ends (Definition `def:consistent`, with the class `𝒫`) is
  `IsConsistentAtBatchEnds (π g) g (unitBandits α)` [INC-P006, Definition `def:consistent`].
* Instances: `ν : Kernel α ℝ` in `unitBandits α`, the class `𝒫` (laws on `[0, 1]`, largest mean
  `m⋆ = ⨆ b, ∫ y, id y ∂(ν b) < 1`); `[IsMarkovKernel ν]` follows from `ν ∈ unitBandits α` and
  only makes `Environment.bandit ν` well formed. A sub-optimal arm is `0 < Bandits.gap ν a`
  (`Δ_a = m⋆ - μ_a`).
* `𝒦_inf(ν_a, m⋆)` is `(LMLExplore.Bandits.dInf unitLaws (ν a) m⋆).toReal`: `dInf` is the infimum
  of Definition `def:kinf`, in `ℝ≥0∞`; the `toReal` is faithful because, for `ν ∈ 𝒫` and a
  sub-optimal arm, it is in `(0, ∞)` [INC-P006, Proposition `prop:kinf`(v)].
* Rounds are those of the paper, `t = 1, 2, …`: `E_ν[N_a(t)]` (pulls in the rounds `1, …, t`) is
  the integral of `pullCount IT.action a t` (pulls in LML's 0-based rounds `0, …, t - 1`) under
  `trajMeasure (π g) (Environment.bandit ν)`, with no shift; `log t` is `Real.log t` for `t : ℕ`.
  The term at `t = 0` does not affect a limit as `t → ∞`. At a batch end, `t = g.t ℓ`; the terms at
  `ℓ = 0` (`t 0 = 0`) do not affect a limit as `ℓ → ∞`.
* Lower and upper limits are written without `Filter.liminf` in `ℝ`, whose value is junk for an
  unbounded sequence (AGENTS.md 6.5): `liminf u ≥ L` is `∀ c < L, ∀ᶠ t in atTop, c < u t`;
  `liminf u > L` is `∃ c > L, ∀ᶠ t in atTop, c < u t`; `liminf u ≤ L` is
  `∀ c > L, ∃ᶠ t in atTop, u t < c`; `limsup u ≤ L` is `∀ c > L, ∀ᶠ t in atTop, u t < c`;
  `limsup u ≥ L` is `∀ c < L, ∃ᶠ t in atTop, c < u t`; a limit is `Filter.Tendsto … (nhds L)`.
  (H2), `limsup_ℓ u_ℓ < ∞` for a sequence `u_ℓ ≥ 0`, is `∃ C, ∀ᶠ ℓ in atTop, u_ℓ ≤ C`.
* (H1) and (H2) are assumed on every grid of `𝒢_x`, as in the paper (`hcons`, `hlog`). -/
theorem Incognita.Statements.P011.main_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  sorry
