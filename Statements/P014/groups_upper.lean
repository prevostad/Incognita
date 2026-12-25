/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `thm:groups`(ii), (iii): a group of short batches counts as one end

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:groups`(ii); Theorem `thm:groups`(iii), the limit] Let `g` be a grid
with `limsup_ℓ x_ℓ < ∞`, and `r_1 < r_2 < ⋯` ends of `g` with `(r_k⁺ - r_k) / log r_k → ∞` and
`r_{k+1} - r_k⁺ = O(log r_k⁺)`. (ii) The learner `TA₃` run on the grid `(r_k)`, completed by
`r_0 = 0`, is batched on `g` and consistent at the batch ends of `g`, and
`E_ν[N_a(r_k)] / log r_{k+2} → 1 / 𝒦_a` for every `ν ∈ 𝒫` and every sub-optimal arm `a`. (iii) If
moreover `r_{k+1} - r_k⁺ = o(log r_k⁺)`, then `E_ν[N_a(t_ℓ)] / log r_{k(ℓ)+2} → 1 / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The ends `r_k`, `r_k⁺`, the index `k(ℓ)` and the
hypotheses are written as in `Incognita.Statements.P014.groups_lower`. The learner is `ta3 e r`; `e`
and `[Nonempty α]` are as in `Incognita.Statements.P014.main_upper`. -/
theorem Incognita.Statements.P014.groups_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g r : Grid (Fintype.card α))
    {m : ℕ → ℕ} (hr : ∀ k, r.t k = g.t (m k)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlong : Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop)
    (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) :
    IsBatched (ta3 e r) g ∧ IsConsistentAtBatchEnds (ta3 e r) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun k ↦ (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
          ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) / Real.log (r.t (k + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        (Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
            (nhds 0) →
          Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) /
              Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) atTop
            (nhds (1 /
              (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal))) := by
  sorry
