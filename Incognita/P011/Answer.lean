/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.ExampleLearners
public import Incognita.P011.HYLevels
public import Incognita.P011.MainExists

/-! # P011, `cor:answer` and `cor:hy`: no learner of `𝓜_0` is at both levels

[INC-P011, Corollary `cor:hy`, strict inequality]: HY with its default parameters is above the
trivial level on some eventually exact grid of `𝒢_x` extending any prefix; and
[INC-P011, Corollary `cor:answer`]: no learner of `𝓜_0`, consistent at the batch ends of every
grid of `𝒢_x`, has both `limsup_t E_ν[N_a(t)] / log t ≤ x² / 𝒦_inf(ν_a, m⋆)` and
`liminf_t E_ν[N_a(t)] / log t ≤ x / 𝒦_inf(ν_a, m⋆)` on every grid of `𝒢_x`, for every instance
and sub-optimal arm.

Both follow from [INC-P011, Theorem `thm:main`(ii)] (`Incognita.P011.main_exists_grid`). For
`cor:hy`, (H1) and (H2) of HY come from [INC-P000, Theorem `thm:upper`], as in
`Incognita.P011.hy_levels`. For `cor:answer`, the bound on the `limsup` gives (H2), an instance of
`𝒫` with a sub-optimal arm exists (`Incognita.P006.exists_mem_unitBandits_gap_pos`), and the grid
of Theorem `thm:main`(ii) extending the one-end prefix `(max 2 K)` contradicts the bound on the
`liminf`.

## Main statements

* `Incognita.P011.hy_exists_grid`: the frozen statement `Incognita.Statements.P011.hy_exists_grid`.
* `Incognita.P011.no_learner_both_levels`: the frozen statement
  `Incognita.Statements.P011.no_learner_both_levels`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, Corollary `cor:hy`, strict inequality] Let `x ∈ (1, ∞)`, `ν ∈ 𝒫`, `a` a sub-optimal
arm of `ν`, and `π` HY with its default parameters, run on each grid. Then every prefix `p` extends
to an eventually exact grid `g ∈ 𝒢_x` on which
`liminf_(t → ∞) E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`. Theorem `thm:main`(ii), with (H1) and
(H2) from [INC-P000, Theorem `thm:upper`]. -/
theorem hy_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α] {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure
                (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)
                (Learning.Environment.bandit ν))) / Real.log t :=
  main_exists_grid hK hx (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ))
    (Incognita.P000.hy_infoModel_zero hK zero_le_one le_rfl) ν hν ha
    (fun g hg ↦ Incognita.P000.hy_isConsistent hK g hx.le hg zero_le_one le_rfl)
    (fun g hg ↦ ⟨_, (Incognita.P000.hy_tendsto_count hK g hx.le hg zero_le_one le_rfl ν hν
      ha).eventually (eventually_le_nhds (lt_add_one _))⟩)

/-- [INC-P011, Corollary `cor:answer`] Let `x ∈ (1, ∞)`. No learner `π ∈ 𝓜_0` is, on every grid
`g ∈ 𝒢_x`, consistent at the batch ends of `g` and, for every `ν ∈ 𝒫` and every sub-optimal arm
`a`, at both levels `limsup_t E_ν[N_a(t)] / log t ≤ x² / 𝒦_inf(ν_a, m⋆)` and
`liminf_t E_ν[N_a(t)] / log t ≤ x / 𝒦_inf(ν_a, m⋆)`. The first bound gives (H2); Theorem
`thm:main`(ii), on an instance with a sub-optimal arm and the prefix `(max 2 K)`, contradicts the
second. -/
theorem no_learner_both_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) :
    ¬ ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α → ∀ a : α, 0 < Bandits.gap ν a →
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) := by
  rintro ⟨π, hπ, h⟩
  -- an instance of `𝒫` with a sub-optimal arm
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ν, hν, ha⟩ := Incognita.P006.exists_mem_unitBandits_gap_pos hK a
  have := isMarkovKernel_of_mem_unitBandits hν
  -- the prefix `(max 2 K)`
  let p : GridPrefix (Fintype.card α) :=
    ⟨1, fun _ ↦ max 2 (Fintype.card α), le_rfl, le_rfl, fun _ hj hj1 ↦ absurd hj1 (by omega)⟩
  -- (H2): the bound on the `limsup` over all rounds holds along the batch ends
  obtain ⟨g, hg, -, -, c, hc, hev⟩ := main_exists_grid hK hx π hπ ν hν ha
    (fun g hg ↦ (h g hg).1) (fun g hg ↦ ⟨_, (g.strictMono.tendsto_atTop.eventually
      (((h g hg).2 ν hν a ha).1 _ (lt_add_one _))).mono fun _ h ↦ h.le⟩) p
  obtain ⟨t, ht, ht'⟩ := ((((h g hg).2 ν hν a ha).2 c hc).and_eventually hev).exists
  exact lt_asymm ht ht'

end Incognita.P011
