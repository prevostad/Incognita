/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.MainTheorem
public import Incognita.P017.LowerWindow
public import Incognita.P017.Strict

/-! # P017, `thm:main`(iii): the price of an unknown horizon for every regular class

The proof of the frozen statement `Incognita.Statements.P017.main_price` [INC-P017, Theorem
`thm:main`(iii), the display and the ratio], as in the paper: the lower bound of an anytime policy
is `σ̄ W_K` (`main_lower`), the limit for a known horizon is `σ̄ V_K` [INC-P001, Theorem
`thm:main`], and `W_K > V_K` (`strict`).

## Main statement

* `Incognita.P017.main_price` [INC-P017, Theorem `thm:main`(iii)].
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Incognita.P017

/-- [INC-P001, Theorem `thm:main`] in the form of a limit: `R⋆_{K,𝒞}(T) / √T → σ̄ V_K` for a regular
class `𝒞` with variance `σ̄²`. -/
lemma tendsto_minimaxRegret_div_sqrt
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : Set (Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) :
    Tendsto (fun T : ℕ ↦ Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T / ENNReal.ofReal √(T : ℝ))
      atTop (𝓝 (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α)) := by
  obtain ⟨hlow, hup⟩ := Incognita.P001.tendsto_minimaxRegret (α := α) hC
  have hpos : ∀ T : ℕ, 1 ≤ T → ENNReal.ofReal √(T : ℝ) ≠ 0 := fun T hT ↦
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hT))).ne'
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨d, hcd, hd⟩ := exists_between hc
    filter_upwards [hlow d hd, eventually_ge_atTop 1] with T h hT
    exact hcd.trans_le ((ENNReal.le_div_iff_mul_le (.inl (hpos T hT))
      (.inl ENNReal.ofReal_ne_top)).2 h)
  · obtain ⟨d, hd, hdc⟩ := exists_between hc
    filter_upwards [hup d hd, eventually_ge_atTop 1] with T h hT
    exact ((ENNReal.div_le_iff (hpos T hT) ENNReal.ofReal_ne_top).2 h).trans_lt hdc

/-- [INC-P017, Theorem `thm:main`(iii), the display and the ratio] **The price of an unknown
horizon**: for every regular class and every anytime policy, the upper limit of the worst-case
regret divided by `√T` is larger than the limit of the minimax regret divided by `√T`, and their
ratio is at least `W_K / V_K`. The frozen statement `Incognita.Statements.P017.main_price`. -/
theorem main_price
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar)
    (alg : Learning.Algorithm Unit α ℝ) :
    ∃ L : ENNReal,
      Filter.Tendsto (fun T : ℕ ↦
        Incognita.StochasticBandits.minimaxRegret
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop (nhds L) ∧
      L < Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop ∧
      Incognita.StochasticBandits.LimitGame.anytimeValue α /
          Incognita.StochasticBandits.LimitGame.value α ≤
        Filter.limsup (fun T : ℕ ↦
          Incognita.StochasticBandits.worstCaseRegret alg
              (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
            ENNReal.ofReal (Real.sqrt T)) Filter.atTop / L := by
  have hσ : ENNReal.ofReal σbar ≠ 0 := (ENNReal.ofReal_pos.2 hC.1.1).ne'
  have hlow := main_lower (α := α) hC.2 alg
  refine ⟨_, tendsto_minimaxRegret_div_sqrt hC, ?_, ?_⟩
  · exact ((ENNReal.mul_lt_mul_iff_right hσ ENNReal.ofReal_ne_top).2 strict).trans_le hlow
  · rw [← ENNReal.mul_div_mul_left _ _ hσ ENNReal.ofReal_ne_top]
    exact ENNReal.div_le_div_right hlow _

end Incognita.P017
