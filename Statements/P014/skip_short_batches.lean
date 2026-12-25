/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:short`: skipping the short batches

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:short`] Let `g` be a grid, `π` a learner batched on `g` and consistent
at its batch ends, `ν ∈ 𝒫` and `a` a sub-optimal arm. Let `I` be an infinite set of positive
integers and `q_ℓ ≥ ℓ + 1` for `ℓ ∈ I`. If, as `ℓ → ∞` in `I`,
`t_{q_ℓ} - t_{ℓ+1} = O(log t_{q_ℓ+1})` and `E_ν[N_a(t_{ℓ+1})] = O(log t_{q_ℓ+1})`, then
`liminf_{ℓ → ∞, ℓ ∈ I} E_ν[N_a(t_ℓ)] / log t_{q_ℓ+1} ≥ 1 / 𝒦_a`.

Differences of form with the paper, common to the frozen statements of P014:
* Arms: a finite type `α` with the discrete σ-algebra, `K = Fintype.card α ≥ 2` (`hK`);
  `DecidableEq α` is needed to count pulls.
* Grid: `g : Grid (Fintype.card α)`, with `t_ℓ = g.t ℓ` and `log t_ℓ = Real.log (g.t ℓ)`. Rounds are
  numbered from `0`, which does not change the quantities at the batch ends: the paper's `N_a(t_ℓ)`
  is `pullCount IT.action a (g.t ℓ)`, the number of pulls in the rounds `< t_ℓ`. `E_ν` is the
  integral under `trajMeasure alg (Environment.bandit ν)`.
* Instances: `ν : Kernel α ℝ` in `unitBandits α`, the class `𝒫`; `[IsMarkovKernel ν]` is implied by
  `ν ∈ unitBandits α`. A sub-optimal arm is `0 < gap ν a`, and `m⋆ = ⨆ b, ∫ y, id y ∂(ν b)`.
* `𝒦_a = 𝒦_inf(ν_a, m⋆)` is `(LMLExplore.Bandits.dInf unitLaws (ν a) m⋆).toReal`. The divergence is
  in `(0, ∞)` for `ν ∈ 𝒫` and `a` sub-optimal, so that `toReal` loses nothing.
* Learner: `alg : Algorithm Unit α ℝ`, with `IsBatched alg g` and
  `IsConsistentAtBatchEnds alg g (unitBandits α)`; it may depend on the whole grid.
* `u_ℓ = O(v_ℓ)`, for `u_ℓ ≥ 0` and `v_ℓ ≥ 0`, is `∃ C, ∀ᶠ ℓ in atTop, u_ℓ ≤ C v_ℓ`.
* `liminf u_ℓ ≥ L` is `∀ c < L, ∀ᶠ ℓ in atTop, c < u_ℓ`, since a real `liminf` has a junk value on
  an unbounded sequence. In the same way `limsup u_ℓ ≥ L` is `∀ c < L, ∃ᶠ ℓ in atTop, c < u_ℓ`,
  `limsup u_ℓ ≤ L` is `∀ c > L, ∀ᶠ ℓ in atTop, u_ℓ < c` and `liminf u_ℓ ≤ L` is
  `∀ c > L, ∃ᶠ ℓ in atTop, u_ℓ < c`.

Here "as `ℓ → ∞` in `I`" is `∀ᶠ ℓ in atTop, ℓ ∈ I → …`, and `q` is a function on `ℕ` whose values
outside `I` are not used. -/
theorem Incognita.Statements.P014.skip_short_batches {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {I : Set ℕ} (hI : I.Infinite) (hI1 : ∀ ℓ ∈ I, 1 ≤ ℓ) {q : ℕ → ℕ}
    (hq : ∀ ℓ ∈ I, ℓ + 1 ≤ q ℓ)
    (hshort : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
      (g.t (q ℓ) : ℝ) - g.t (ℓ + 1) ≤ C * Real.log (g.t (q ℓ + 1)))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
      ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t (q ℓ + 1))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ I →
        c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (q ℓ + 1)) := by
  sorry
