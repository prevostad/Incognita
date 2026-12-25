/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:groups`(i), (iii): the lower bound with groups of short batches

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:groups`(i); Theorem `thm:groups`(iii), the lower bound] Let `g` be a
grid with `limsup_ℓ x_ℓ < ∞`, and `r_1 < r_2 < ⋯` ends of `g`, `r_k⁺` being the end of `g` that
follows `r_k`, with `(r_k⁺ - r_k) / log r_k → ∞` and `r_{k+1} - r_k⁺ = O(log r_k⁺)`. Let `π` be a
learner batched on `g` and consistent at its batch ends, `ν ∈ 𝒫` and `a` a sub-optimal arm with
`E_ν[N_a(t_ℓ)] = O(log t_ℓ)`. (i) `liminf_k E_ν[N_a(r_k)] / log r_{k+2} ≥ 1 / 𝒦_a`. (iii) If
moreover `r_{k+1} - r_k⁺ = o(log r_k⁺)`, then `liminf_ℓ E_ν[N_a(t_ℓ)] / log r_{k(ℓ)+2} ≥ 1 / 𝒦_a`,
`k(ℓ)` being the smallest `k` with `r_k ≥ t_ℓ`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`; `limsup x_ℓ < ∞` is written as in
`Incognita.Statements.P014.main_lower`.
* The ends `r_1 < r_2 < ⋯` of `g`, completed by `r_0 = 0`, are a grid `r`, and `m k` is the rank of
  `r_k` in `g` (`hr`). So `m 0 = 0`, `m` is increasing and `r_k⁺` is `g.t (m k + 1)`.
* `k(ℓ)` is `sInf {k | t_ℓ ≤ r_k}`; for `ℓ ≥ 1` it is at least `1`, since `r_0 = 0`.
* `u_k = o(v_k)` is `u_k / v_k → 0`. This hypothesis of (iii) is in its conjunct. -/
theorem Incognita.Statements.P014.groups_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g r : Grid (Fintype.card α)) {m : ℕ → ℕ}
    (hr : ∀ k, r.t k = g.t (m k)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlong : Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop)
    (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1)))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) :
    (∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ k in atTop, c < (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (r.t (k + 2))) ∧
    (Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (nhds 0) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) /
            Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) := by
  sorry
