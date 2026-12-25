/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Prepare
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:sharing`: one batch of a grid without hurried end

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:sharing`] Let `Prepare` run, with any plan, on a grid `(s_k)` of which no
end is hurried, and let `ν ∈ 𝒫` have a sub-optimal arm. Let `k ≥ 1`, `s_k ≤ t < s_{k+1}` and
`D = s_{k+1} - t`. Let `η_k` be the largest distance `|μ̄_c(s_k) - m_c|` over the arms `c`, and `H`
the event that `d_k` is optimal and `η_k < Δ_min / 2`. For vectors `n`, `m` of non-negative numbers
indexed by the sub-optimal arms, let `F(n, m)` be the minimum of `∑_c Δ_c κ_c` under `κ_c ≥ n_c` and
`∑_c max(m_c - κ_c, 0) ≤ D`. Then, on `H`,
`∑_c Δ_c N_c(t) ≤ F(N(s_k), N(s_{k+1})) + 2 η_k ∑_c N_c(s_{k+1})`, with sums over the sub-optimal
arms.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`, and those on `Prepare` in the docstring of
`Incognita.Statements.P014.prepare_requests_met`.
* The grid `(s_k)` is `g`, and the learner `Prepare` is `prepare e g ψ γ`, which follows the rules
  from rank `1`: its input `P` has `k₀ = 1`. Assumption `ass:plan` is not a hypothesis, as in the
  paper.
* The claim holds almost surely, for all `k` and `t` at once. `t` is the paper's round, numbered
  from `1`: `N_c(t)` counts the pulls of the first `t` rounds.
* The empirical mean `μ̄_c(s_k)` is `HY.pseudoMean 0`, with no pseudo-observation, and `η_k` is `η`,
  with its defining equation. `d_k` is optimal if its gap is `0`; `Δ_min` is `minGap ν`.
* `F(n, m)` is `sharingValue` with one constraint (indexed by `Unit`), as `v(ν)` in
  `Incognita.Statements.P014.logbatch`. It is written as an infimum; the constraints can be met, by
  `κ = m`, and the values are non-negative, so it is not a junk value. -/
theorem Incognita.Statements.P014.prepare_sharing {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) (hcalm : ∀ ℓ, 1 ≤ ℓ → ¬ g.IsHurried ψ ℓ)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ 1)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ∀ᵐ ω ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν)),
      ∀ k, 1 ≤ k → ∀ t, g.t k ≤ t → t < g.t (k + 1) →
        ∀ η : ℝ, η = ⨆ c, |HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c - ∫ y, id y ∂(ν c)| →
          gap ν (P.played e k (IT.hist (g.t k) ω)) = 0 → η < minGap ν / 2 →
          ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
              gap ν c * (pullCount IT.action c t ω : ℝ) ≤
            sharingValue (Finset.univ.filter fun c ↦ 0 < gap ν c) (gap ν)
              (fun c ↦ (pullCount IT.action c (g.t k) ω : ℝ))
              (fun (_ : Unit) c ↦ (pullCount IT.action c (g.t (k + 1)) ω : ℝ))
              (fun _ ↦ (g.t (k + 1) : ℝ) - t) +
            2 * η * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
              (pullCount IT.action c (g.t (k + 1)) ω : ℝ) := by
  sorry
