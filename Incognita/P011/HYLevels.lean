/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.InfoModel
public import Incognita.P000.UpperBound
public import Incognita.P011.MainLower

/-! # P011, `cor:hy`: the learner HY is in `𝓜_0`, between the two levels on every grid

[INC-P011, Corollary `cor:hy`, membership and levels]: HY with its default parameters, run on each
grid, is in `𝓜_0`, and on every grid of `𝒢_x`, `x > 1`, the counts of a sub-optimal arm have
`liminf_t E_ν[N_a(t)] / log t ≥ x / 𝒦_inf(ν_a, m⋆)` and
`limsup_t E_ν[N_a(t)] / log t = x² / 𝒦_inf(ν_a, m⋆)`.

The proof is that of the paper: [INC-P000, Theorem `thm:upper`] (membership in `𝓜_0`, (H1) and the
limit at the batch ends, which gives (H2) and the lower bound on the `limsup`),
[INC-P000, Proposition `prop:dyA`] (the upper bound on the `limsup` over all rounds), and
[INC-P011, Theorem `thm:main`(i)] (`Incognita.P011.main_lower`, the `liminf`).

## Main statements

* `Incognita.P011.frequently_lt_of_tendsto_ends`: a limit along the batch ends bounds the `limsup`
  over all rounds from below.
* `Incognita.P011.hy_levels`: the frozen statement `Incognita.Statements.P011.hy_levels`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

/-- If `u(t_ℓ) → L` along the batch ends of a grid, then `limsup_t u(t) ≥ L`: for every `c < L`,
`c < u(t)` for infinitely many rounds `t`. -/
lemma frequently_lt_of_tendsto_ends {K : ℕ} (g : Grid K) {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun ℓ ↦ u (g.t ℓ)) atTop (nhds L)) :
    ∀ c < L, ∃ᶠ t : ℕ in atTop, c < u t := by
  intro c hc
  rw [frequently_atTop]
  intro N
  obtain ⟨ℓ, hℓ, hℓN⟩ := (((tendsto_order.1 h).1 c hc).and (eventually_ge_atTop N)).exists
  exact ⟨g.t ℓ, hℓN.trans (g.le_t ℓ), hℓ⟩

/-- [INC-P011, Corollary `cor:hy`, membership and levels on every grid] Let `x ∈ (1, ∞)`, `ν ∈ 𝒫`,
`a` a sub-optimal arm of `ν`, and let `π` be HY with its default parameters, run on each grid.
Then `π ∈ 𝓜_0` and, for every grid `g ∈ 𝒢_x`,
`x / 𝒦_inf(ν_a, m⋆) ≤ liminf_t E_ν[N_a(t)] / log t` and
`limsup_t E_ν[N_a(t)] / log t = x² / 𝒦_inf(ν_a, m⋆)`. -/
theorem hy_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α] {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
      (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
        (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
    ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        (∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t) ∧
        (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t < c) ∧
        (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∃ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t) := by
  have hinfo := Incognita.P000.hy_infoModel_zero (α := α) hK (w₀ := 1) (β := 2) zero_le_one le_rfl
  -- (H1) and the limit at the batch ends, on every grid of `𝒢_x`
  have hcons : ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
      IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (unitBandits α) :=
    fun g hg ↦ Incognita.P000.hy_isConsistent hK g hx.le hg zero_le_one le_rfl
  have hlim := fun (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x)) ↦
    Incognita.P000.hy_tendsto_count hK g hx.le hg zero_le_one le_rfl ν hν ha
  refine ⟨hinfo, fun g hg ↦ ⟨?_, ?_, ?_⟩⟩
  · -- the `liminf`: Theorem `thm:main`(i), with (H2) from the limit at the batch ends
    exact main_lower hK hx (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hinfo ν hν ha hcons
      (fun g hg ↦ ⟨_, ((hlim g hg).eventually (eventually_le_nhds (lt_add_one _)))⟩) g hg
  · -- the `limsup` from above: Proposition `prop:dyA` with the default parameters
    exact (Incognita.P000.dyadic_upper hK g hx hg zero_le_one le_rfl
      (fun ℓ _ ↦ g.hyTheta_mem ℓ) (fun ℓ _ ↦ g.hyGamma_mem ℓ) g.tendsto_hyTheta g.tendsto_hyGamma
      ν hν ha).1
  · -- the `limsup` from below: the limit along the batch ends
    exact frequently_lt_of_tendsto_ends g (hlim g hg)

end Incognita.P011
