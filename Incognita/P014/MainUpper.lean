/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P014.LowerBounds
public import Incognita.P014.TwoAheadLimits

/-! # P014, `thm:main`(ii)-(iii): the learner `TA₃` attains the bound on all grids at once

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `Incognita.P014.main_upper` [INC-P014, Theorem `thm:main`(ii)];
* `Incognita.P014.main_regret_upper` [INC-P014, Theorem `thm:main`(iii), limit].

`eventually_integral_pullCount_ta3_div_lt` is the upper bound, from Lemmas `lem:asym` and
`lem:informed`(i); `exists_integral_pullCount_ta3_le` says that the counts are logarithmic. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

section Upper

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P014, proof of Theorem `thm:main`(ii), the upper bound]
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≤ 1 / 𝒦_a` for `TA₃`. -/
lemma eventually_integral_pullCount_ta3_div_lt (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ c > 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) < c := by
  intro c hc
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩
  obtain ⟨X, hX, i₀, hi₀, hfit⟩ :=
    TwoAhead.exists_levelFits_levelThree Fintype.card_pos hΔ hΔ1 hratio hlen
  filter_upwards [g.strictMono.tendsto_atTop.eventually
    (TwoAhead.eventually_integral_pullCount_div_lt hν ha e (isInput_levelThree g) hX hi₀ hfit c hc),
    eventually_ge_atTop 1] with ℓ h1 h2
  rwa [g.levelThree_t h2] at h1

/-- [INC-P014, proof of Theorem `thm:main`(ii)] As the ratios are bounded, the counts of `TA₃` are
`O(log t_ℓ)`. -/
lemma exists_integral_pullCount_ta3_le (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (ta3 e g) (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) := by
  obtain ⟨X, hX⟩ := hratio
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  have h1 := TwoAhead.eventually_logEnd_succ_le_mul hX
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hk : 0 ≤ 1 / k := by positivity
  refine ⟨(1 / k + 1) * (X * X), ?_⟩
  filter_upwards [eventually_integral_pullCount_ta3_div_lt e ⟨X, hX⟩ hlen hν ha _
    (lt_add_one _), h1, (tendsto_add_atTop_nat 1).eventually h1] with ℓ a1 a2 a3
  have hpos : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (by omega)
  refine ((div_lt_iff₀ hpos).mp a1).le.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_assoc]
  exact a3.trans (mul_le_mul_of_nonneg_left a2 (by linarith))

end Upper

/-- [INC-P014, Theorem `thm:main`(ii)] On a grid with bounded ratios and `B_ℓ / log t_ℓ → ∞`, the
learner `TA₃` is consistent at the batch ends and `E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a` for every
`ν ∈ 𝒫` and every sub-optimal arm `a`: the upper bound is `thm:explicit`, the lower one
`main_lower`. -/
theorem main_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  have hc : IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α) := by
    refine isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦ ?_
    obtain ⟨C, hC⟩ := exists_integral_pullCount_ta3_le e hratio hlen hν ha
    refine Asymptotics.IsBigO.of_bound C (hC.mono fun ℓ h ↦ ?_)
    have hlog : 0 ≤ Real.log (g.t ℓ) := g.logEnd_nonneg ℓ
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg hlog]
  refine ⟨hc, fun ν _ hν a ha ↦ tendsto_order.2 ⟨?_, ?_⟩⟩
  · exact main_lower hK g hratio (ta3 e g) (isBatched_twoAhead e g _ _) hc ν hν ha
      (exists_integral_pullCount_ta3_le e hratio hlen hν ha)
  · exact eventually_integral_pullCount_ta3_div_lt e hratio hlen hν ha

/-- [INC-P014, Theorem `thm:main`(iii), limit] On the same grids, the regret of `TA₃` satisfies
`R_ν(t_ℓ) / log t_{ℓ+2} → S(ν)`: the sum of the limits of `main_upper` with the weights `Δ_c`. -/
theorem main_regret_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α →
      Tendsto (fun ℓ ↦ (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) atTop
        (nhds (∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  intro ν _ hν
  rw [Finset.sum_filter]
  simp only [Finset.sum_div]
  refine tendsto_finsetSum _ fun c _ ↦ ?_
  split_ifs with hc
  · simpa only [mul_div_assoc, mul_one_div] using
      ((main_upper hK e g hratio hlen).2 ν hν c hc).const_mul (gap ν c)
  · simp [le_antisymm (not_lt.mp hc) gap_nonneg]

end Incognita.P014
