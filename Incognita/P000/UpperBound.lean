/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.XOne
public import Incognita.BatchedBandits.HY.XSup
public import Incognita.BatchedBandits.UpperBoundAssembly

/-! # P000: the upper bounds for HY

Proofs of the three remaining frozen statements of [INC-P000, Theorem `thm:upper`]
(`hy_isConsistent`, `hy_tendsto_count`, `hy_tendsto_regret`), each with exactly the frozen type,
from the `x = 1` bound (`hy_eventually_div_logEnd_lt_of_eq_one`), the `x > 1` bound
(`hy_eventually_div_logEnd_lt_of_one_lt`) and the lemmas of `UpperBoundAssembly`. The
hypothesis `K ≥ 2` is not used (named `_hK`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open scoped Topology

namespace Incognita.P000

private lemma hy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : Kernel α ℝ) (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) [IsMarkovKernel ν]
    (a : α) (ha : 0 < Bandits.gap ν a) (c : ℝ)
    (hc : x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal < c) :
    ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Algorithm Unit α ℝ)
        (Environment.bandit ν))) / Real.log (g.t ℓ) < c := by
  rcases hx.eq_or_lt with rfl | hx1
  · exact Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_eq_one g hg hw₀ hβ hν ha
      (by simpa using hc)
  · exact Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_one_lt g hx1 hg hw₀ hβ hν ha hc

/-- [INC-P000, Theorem `thm:upper`, consistency; Theorem `thm:main`(b)] HY with `w₀ ≥ 0`, `β ≥ 2`
and the default parameters is consistent on `𝒫` at the batch ends of every convergent grid with
limit `x ∈ [1, ∞)`. The hypothesis `K ≥ 2` is not used. -/
theorem hy_isConsistent {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds
      (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ) g
      (Incognita.BatchedBandits.unitBandits α) :=
  Incognita.BatchedBandits.hy_isConsistent_of_upper g (x := x) fun ν hν _ a ha c hc ↦
    hy_upper g hx hg hw₀ hβ ν hν a ha c hc

/-- [INC-P000, Theorem `thm:upper`, counts; Theorem `thm:main`(b)] On a convergent grid with limit
`x ∈ [1, ∞)`, for every `w₀ ≥ 0`, `β ≥ 2`, `ν ∈ 𝒫` and sub-optimal arm `a`, HY attains
`lim_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ = x² / 𝒦_inf(ν_a, m⋆)`. The hypothesis `K ≥ 2` is not used. -/
theorem hy_tendsto_count {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    Filter.Tendsto
      (fun ℓ ↦ (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ)
            (Learning.Environment.bandit ν))) /
          Real.log (g.t ℓ))
      Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal)) :=
  Incognita.BatchedBandits.hy_tendsto_count_of_upper g hx hg
    (fun ν' hν' _ a' ha' c hc ↦ hy_upper g hx hg hw₀ hβ ν' hν' a' ha' c hc) hν ha

/-- [INC-P000, Theorem `thm:upper`, regret; Theorem `thm:main`, regret] On a convergent grid with
limit `x ∈ [1, ∞)`, for every `w₀ ≥ 0`, `β ≥ 2` and `ν ∈ 𝒫`, HY attains
`lim_ℓ ℛ(t_ℓ) / log t_ℓ = x² ∑_{c : Δ_c > 0} Δ_c / 𝒦_inf(ν_c, m⋆)`. The hypothesis `K ≥ 2` is not
used. -/
theorem hy_tendsto_regret {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) :
    Filter.Tendsto
      (fun ℓ ↦ (∑ c, Bandits.gap ν c *
          ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ)
            (Learning.Environment.bandit ν))) /
          Real.log (g.t ℓ))
      Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
        Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal)) :=
  Incognita.BatchedBandits.hy_tendsto_regret_of_upper g hx hg
    (fun ν' hν' _ a' ha' c hc ↦ hy_upper g hx hg hw₀ hβ ν' hν' a' ha' c hc) hν

end Incognita.P000
