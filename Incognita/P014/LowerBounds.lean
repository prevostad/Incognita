/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.LowerBound
public import Incognita.P000.Witnesses
public import Incognita.P014.ShortBatches

/-! # P014: the lower bounds at every end that follow from `thm:dichotomy`(i)

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `Incognita.P014.main_lower` [INC-P014, Theorem `thm:main`(i)] and
  `Incognita.P014.main_regret_lower` [INC-P014, Theorem `thm:main`(iii), lower bound];
* `Incognita.P014.liminf_lower` [INC-P014, Corollary `cor:liminf`, the two lower bounds];
* `Incognita.P014.infinite_ratio_lower` [INC-P014, Corollary `cor:infinite`(i)].

The bounded ratios of `thm:main`(i) are not used: with counts that are `O(log t_ℓ)`, the hypothesis
of `thm:dichotomy`(i) holds on every grid. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

/-- [INC-P014, Theorem `thm:main`(i)] For a learner batched on `g` and consistent at its batch ends,
`ν ∈ 𝒫` and a sub-optimal arm `a` with `E_ν[N_a(t_ℓ)] = O(log t_ℓ)`,
`liminf_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`: this is `dichotomy_lower` with `J` the set of all
ranks. That the ratios are bounded is not used. -/
@[nolint unusedArguments]
theorem main_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (_hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  obtain ⟨C, hC⟩ := hlog
  intro c hcd
  have h := dichotomy_lower hK g alg hb hc ν hν ha (Set.Ici_infinite 1) (fun _ h ↦ h)
    ⟨max C 0, ?_⟩ c hcd
  · filter_upwards [h, eventually_ge_atTop 1] with ℓ h1 h2 using h1 h2
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually hC] with ℓ hℓ _
    calc _ ≤ C * Real.log (g.t (ℓ + 1)) := hℓ
      _ ≤ max C 0 * Real.log (g.t (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (g.logEnd_nonneg _)
      _ ≤ max C 0 * Real.log (g.t (ℓ + 2)) :=
        mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.le_succ _)) (le_max_right _ _)

/-- [INC-P014, Theorem `thm:main`(iii), lower bound] If the counts of every sub-optimal arm are
`O(log t_ℓ)`, then `liminf_ℓ R_ν(t_ℓ) / log t_{ℓ+2} ≥ S(ν)`: the sum of the bounds of `main_lower`
with the weights `Δ_c`. -/
theorem main_regret_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hlog : ∀ a : α, 0 < gap ν a → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t ℓ)) :
    ∀ c' < ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  intro c' hc'
  simp only [div_eq_mul_one_div (gap ν _)] at hc'
  have hsum := eventually_lt_sum_mul _ (w := fun c ↦ gap ν c)
    (u := fun c ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    (fun c hcS ↦ (Finset.mem_filter.mp hcS).2)
    (fun c hcS ↦ main_lower hK g hratio alg hb hc ν hν (Finset.mem_filter.mp hcS).2
      (hlog c (Finset.mem_filter.mp hcS).2)) c' hc'
  filter_upwards [hsum] with ℓ hℓ
  refine hℓ.trans_le ?_
  rw [Finset.sum_div]
  simp only [mul_div_assoc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ ↦
    mul_nonneg gap_nonneg (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (g.logEnd_nonneg _))

/-- [INC-P014, Corollary `cor:liminf`, the two lower bounds] On a grid with `x_ℓ → x > 1`, for a
learner batched on `g` and consistent at its batch ends,
`liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≥ x / 𝒦_a` (`Incognita.P000.one_batch_ahead` and
`log t_{ℓ+1} ∼ x log t_ℓ`), and `≥ x² / 𝒦_a` if the counts of `a` are `O(log t_ℓ)`
(`Incognita.P000.lower_liminf`). -/
theorem liminf_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {x : ℝ}
    (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    (∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) ∧
    ((∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
      ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) := by
  refine ⟨fun c hcd ↦ ?_, fun ⟨C, hC⟩ ↦ P000.lower_liminf hK g hx.le hg alg hb hc ν hν ha
    (Or.inr (Asymptotics.IsBigO.of_bound C ?_))⟩
  · have h := eventually_lt_mul_of_tendsto (one_pos.trans hx)
      (Eventually.of_forall fun ℓ ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        (g.logEnd_nonneg (ℓ + 1)))
      (P000.one_batch_ahead hK g alg hb hc ν hν ha) (hg.comp (tendsto_add_atTop_nat 1)) c
      (by rwa [one_div_mul_eq_div])
    filter_upwards [h, eventually_ge_atTop 1] with ℓ h1 h2
    simp only [Function.comp_apply, g.ratio_of_two_le (show 2 ≤ ℓ + 1 by omega),
      Nat.add_sub_cancel] at h1
    rwa [div_mul_div_cancel₀ (g.logEnd_pos (by omega)).ne'] at h1
  · filter_upwards [hC] with ℓ h
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.log_natCast_nonneg _)]

/-- [INC-P014, Corollary `cor:infinite`(i)] On a grid with `x_ℓ → ∞`, for every learner batched on
`g` and consistent at its batch ends, `liminf_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+1} ≥ 1 / 𝒦_a`
(`Incognita.P000.one_batch_ahead`) and `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+1} = ∞`: otherwise
`dichotomy_lower` would give `log t_{ℓ+2} = O(log t_{ℓ+1})`. The two other hypotheses on the grid
are not used. -/
@[nolint unusedArguments]
theorem infinite_ratio_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (_hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (_hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) :
    ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
      IsConsistentAtBatchEnds alg g (unitBandits α) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1))) ∧
        ∀ c : ℝ, ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)) := by
  intro alg hb hc ν _ hν a ha
  refine ⟨P000.one_batch_ahead hK g alg hb hc ν hν ha, fun c hne ↦ ?_⟩
  have hd := P000.toReal_dInf_pos hν ha
  -- the counts are at most `c log t_{ℓ+1}`
  have hle : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * Real.log (g.t (ℓ + 1)) := by
    filter_upwards [hne] with ℓ hℓ
    exact (div_le_iff₀ (g.logEnd_pos (by omega))).1 (not_lt.1 hℓ)
  obtain ⟨b, hb0, hbd⟩ := exists_between (one_div_pos.2 hd)
  have h := dichotomy_lower hK g alg hb hc ν hν ha (Set.Ici_infinite 1) (fun _ h ↦ h)
    ⟨c, ((tendsto_add_atTop_nat 1).eventually hle).mono fun _ h _ ↦ h⟩ b hbd
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := (h.and (hle.and ((eventually_ge_atTop 1).and
    ((hratio.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop (c / b))))).exists
  have hL1 : 0 < g.logEnd (ℓ + 1) := g.logEnd_pos (by omega)
  have hL2 : 0 < g.logEnd (ℓ + 2) := g.logEnd_pos (by omega)
  have h5 := ((lt_div_iff₀ hL2).1 (h1 h3)).trans_le h2
  simp only [Function.comp_apply, g.ratio_of_two_le (show 2 ≤ ℓ + 2 by omega),
    show ℓ + 2 - 1 = ℓ + 1 by omega] at h4
  rw [div_le_div_iff₀ hb0 hL1] at h4
  change b * g.logEnd (ℓ + 2) < c * g.logEnd (ℓ + 1) at h5
  linarith

end Incognita.P014
