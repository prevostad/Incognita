/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.MainLower

/-! # Relations involving P011 (and P000)

Implications between the frozen statements of [INC-P011] (`papers/P011-doubly-anytime-all-rounds`)
and [INC-P000] (`papers/P000-hy-unknown-imposed-grid`). The results are taken as hypotheses in the
form of their frozen statements, for the grid, the learner and the instance at hand. Placed in a
separate module, as `Incognita.BatchedBandits.RelationsP014`, to stay free of import cycles.

[INC-P011, Theorem `thm:main`(i)] bounds the counts over all rounds from below by
`x log t / 𝒦_inf`, for a learner of the doubly anytime model that satisfies (H1) and (H2) on every
grid with ratio limit `x`. It follows, grid by grid, from the bound `x² log t_ℓ / 𝒦_inf` of
[INC-P000, Theorem `thm:lower`] at the batch ends, because the counts are non-decreasing and
`log t_{ℓ+1} ∼ x log t_ℓ`: the grid at hand is enough, and the learner may know it. The bound over
all rounds, read at the ends, gives back only `x / 𝒦_inf` there.

## Main statements

* `Relations.main_lower_of_lower_liminf`: [INC-P000, Theorem `thm:lower`(i)–(ii), `liminf`] implies
  [INC-P011, Theorem `thm:main`(i)].
* `Relations.main_regret_lower_of_lower_regret_liminf`: [INC-P000, Theorem `thm:lower`(iii)] implies
  the first claim of [INC-P011, Theorem `thm:main`(iii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped Topology

namespace Incognita.BatchedBandits.Relations

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {g : Grid (Fintype.card α)} {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
  {x : ℝ}

/-- **Implication** ([INC-P000, Theorem `thm:lower`(i)–(ii), `liminf`] ⇒ [INC-P011, Theorem
`thm:main`(i)]), on one grid: the bound `x² / 𝒦_inf` at the batch ends, for logarithmic counts,
gives `x / 𝒦_inf` over all rounds. -/
lemma main_lower_of_lower_liminf {a : α} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hlower : x = 1 ∨ (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] (fun ℓ ↦ Real.log (g.t ℓ)) →
      ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) ≤ C) :
    ∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in atTop, c < (∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log t := by
  intro c hc
  have hx0 : 0 < x := one_pos.trans hx
  obtain ⟨C, hC⟩ := hlog
  refine P011.eventually_lt_div_log_of_monotoneOn hx0
    (fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    ((P011.monotone_integral_pullCount IT.measurable_action _ a).monotoneOn _) g hg
    (hlower (Or.inr (isBigO_log_t_of_eventually_div_lt g
      (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C))))) c ?_
  rwa [sq, mul_div_assoc, mul_div_cancel_left₀ _ hx0.ne']

/-- **Implication** ([INC-P000, Theorem `thm:lower`(iii)] ⇒ [INC-P011, Theorem `thm:main`(iii),
first claim]), on one grid: the same for the regret, with `x² S(ν)` at the batch ends and `x S(ν)`
over all rounds. -/
lemma main_regret_lower_of_lower_regret_liminf (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hlower : (x = 1 ∨ ∀ c, 0 < gap ν c → (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] (fun ℓ ↦ Real.log (g.t ℓ))) →
      ∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ))
    (hlog : ∀ c, 0 < gap ν c → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
      (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) ≤ C) :
    ∀ c' < x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log t := by
  intro c' hc'
  have hx0 : 0 < x := one_pos.trans hx
  refine P011.eventually_lt_div_log_of_monotoneOn hx0
    (fun _ _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
    ((P011.monotone_regret IT.measurable_action _ ν).monotoneOn _) g hg
    (hlower (Or.inr fun c hc ↦ ?_)) c' ?_
  · obtain ⟨C, hC⟩ := hlog c hc
    exact isBigO_log_t_of_eventually_div_lt g (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C))
  · rwa [sq, mul_assoc, mul_div_cancel_left₀ _ hx0.ne']

end Incognita.BatchedBandits.Relations
