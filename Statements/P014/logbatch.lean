/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `cor:logbatch`: one short batch between long ones

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:logbatch`] Let `c > 0` and `x > 1`, and let `g` be the grid made of
successive blocks: block `n ≥ 1` starts at the end `u_n`, with `u_1 = max(K, 8)`; its next ends are
`v_n = u_n + ⌈c log u_n⌉`, `w_n = ⌈v_n^x⌉` and `⌈w_n^x⌉`, followed by `n` batches that double the
time, the last of which ends at `u_{n+1}`. Let `v(ν)` be the minimum of `∑_{a : Δ_a > 0} Δ_a κ_a`
under `κ_a ≥ x / 𝒦_a` and `∑_{a : Δ_a > 0} max(x² / 𝒦_a - κ_a, 0) ≤ c`. For every learner batched on
`g` and consistent at its batch ends, and every `ν ∈ 𝒫` with a sub-optimal arm and
`R_ν(t_ℓ) = O(log t_ℓ)`, `liminf_n R_ν(u_n) / log u_n ≥ v(ν)`. One learner, batched on `g`,
consistent and with regret `O(log t_ℓ)` for every `ν ∈ 𝒫`, has `R_ν(u_n) / log u_n → v(ν)` for every
`ν ∈ 𝒫` with a sub-optimal arm.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The regret is written as in
`Incognita.Statements.P014.main_regret_lower`.
* The blocks are given by the rank `m n` of `u_n` in `g`, `n ≥ 1`: `u_n = g.t (m n)`, `m 1 = 1`, and
  block `n` has `n + 3` batches, so that `m (n + 1) = m n + 3 + n`. The end `⌈w_n^x⌉` is
  `g.t (m n + 3)`, and `g.t (m n + 4 + i)` is twice the end before it for `i < n`. These equations
  determine the grid, and it exists for all `c > 0` and `x > 1`
  (`Incognita.P014.exists_logBatchGrid`). The value `m 0` is not used.
* `v(ν)` is `sharingValue`, with one constraint (indexed by `Unit`); it is written as an infimum.
* The learners of the first claim are quantified in the conclusion, as in the paper. That a learner
  satisfies its hypotheses is a part of the second claim.
* The second learner is batched on `g` and consistent, as the learners of the first claim. -/
theorem Incognita.Statements.P014.logbatch {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (g : Grid (Fintype.card α))
    {m : ℕ → ℕ} (hm : m 1 = 1) (hu : g.t 1 = max (Fintype.card α) 8)
    (hblock : ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n ∧
      g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
      g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
      g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊ ∧
      ∀ i < n, g.t (m n + 4 + i) = 2 * g.t (m n + 3 + i)) :
    (∀ alg : Algorithm Unit α ℝ, IsBatched alg g → IsConsistentAtBatchEnds alg g (unitBandits α) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
        ∀ c' < sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
            (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (fun (_ : Unit) a ↦
              x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (fun _ ↦ c),
          ∀ᶠ n in atTop, c' < (∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t (m n)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (m n))) ∧
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) ∧
        ((∃ a : α, 0 < gap ν a) →
          Tendsto (fun n ↦ (∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t (m n)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (m n))) atTop
            (nhds (sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
              (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (fun (_ : Unit) a ↦
                x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (fun _ ↦ c)))) := by
  sorry
