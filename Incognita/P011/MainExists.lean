/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Witnesses
public import Incognita.P011.Diagonal
public import Incognita.P011.MainLower
public import Incognita.P011.Prefix

/-! # P011, `thm:main`(ii) and (iii), second claim: the trivial level is not attained everywhere

[INC-P011, Theorem `thm:main`(ii)]: for a learner of `𝓜_0` with (H1)–(H2) on every grid of
`𝒢_x`, every prefix extends to an eventually exact grid of `𝒢_x` on which
`liminf_t E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`; and [INC-P011, Theorem `thm:main`(iii)] the
same for the regret with `x S(ν)`.

The proof is that of the paper (Step 5): the counts and the regret are profiles
([INC-P011, Lemma `lem:prefix`], `Incognita.P011.prefix_profile`); at the batch ends of every grid
of `𝒢_x` their `liminf` is at least `x² / 𝒦_inf(ν_a, m⋆)`, resp. `x² S(ν)`
([INC-P000, Theorem `thm:lower`], `Incognita.P000.lower_liminf`,
`Incognita.P000.lower_regret_liminf`, with (H2) as `IsBigO`); the diagonal construction
([INC-P011, Lemma `lem:diagonal`], `Incognita.P011.diagonal`) with `γ = 1 / 𝒦_inf(ν_a, m⋆)`, resp.
`γ = S(ν)`, which are positive ([INC-P006, Proposition `prop:kinf`(v)]).

## Main statements

* `Incognita.P011.main_exists_grid`, `Incognita.P011.main_regret_exists_grid`: the frozen
  statements `Incognita.Statements.P011.main_exists_grid` and
  `Incognita.Statements.P011.main_regret_exists_grid`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, Theorem `thm:main`(ii)] Let `x ∈ (1, ∞)`, `π ∈ 𝓜_0`, `ν ∈ 𝒫` and `a` a sub-optimal
arm, with (H1) and (H2) on every grid of `𝒢_x`. Then every prefix `p` extends to an eventually
exact grid `g ∈ 𝒢_x` with `liminf_(t → ∞) E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`.
Lemma `lem:diagonal` for the profile of the counts (Lemma `lem:prefix`) with
`γ = 1 / 𝒦_inf(ν_a, m⋆)`, at the level `x² γ` of Theorem `thm:lower` at the batch ends. -/
theorem main_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  intro p
  have hKa := Incognita.P000.toReal_dInf_pos hν ha
  obtain ⟨g, hg, hex, hext, c, hc, hev⟩ := diagonal hx (inv_pos.2 hKa)
    (prefix_profile hK π hπ ν hν a).1 (fun g hg c hc ↦ by
      obtain ⟨C, hC⟩ := hlog g hg
      exact Incognita.P000.lower_liminf hK g hx.le hg (π g) (hπ.isBatched g) (hcons g hg) ν hν
        ha (Or.inr (isBigO_log_t_of_eventually_div_lt g
          (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
          (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C)))) c (by rwa [div_eq_mul_inv])) p
  exact ⟨g, hg, hex, hext, c, by rwa [div_eq_mul_inv], hev⟩

/-- [INC-P011, Theorem `thm:main`(iii), item (ii) for the regret] Let `x ∈ (1, ∞)`, `π ∈ 𝓜_0`,
`ν ∈ 𝒫` and `a` a sub-optimal arm, with (H1) and (H2) for every sub-optimal arm on every grid of
`𝒢_x`. Then every prefix `p` extends to an eventually exact grid `g ∈ 𝒢_x` with
`liminf_(t → ∞) R_(ν, π^g)(t) / log t > x S(ν)`. Lemma `lem:diagonal` for the profile of the
regret (Lemma `lem:prefix`) with `γ = S(ν)`, positive since `a` is sub-optimal. -/
theorem main_regret_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) → ∀ c : α, 0 < Bandits.gap ν c →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c' > x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
            Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
              (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  intro p
  -- `S(ν) > 0`: every term is non-negative, the term of `a` is positive
  have hS : 0 < ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
      Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
        (⨆ b, ∫ y, id y ∂(ν b))).toReal :=
    Finset.sum_pos' (fun c hc ↦ (div_pos (Finset.mem_filter.1 hc).2
        (Incognita.P000.toReal_dInf_pos hν (Finset.mem_filter.1 hc).2)).le)
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩,
        div_pos ha (Incognita.P000.toReal_dInf_pos hν ha)⟩
  exact diagonal hx hS (prefix_profile hK π hπ ν hν a).2 (fun g hg ↦
    Incognita.P000.lower_regret_liminf hK g hx.le hg (π g) (hπ.isBatched g) (hcons g hg) ν hν
      (Or.inr fun c hc ↦ by
        obtain ⟨C, hC⟩ := hlog g hg c hc
        exact isBigO_log_t_of_eventually_div_lt g
          (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
          (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C)))) p

end Incognita.P011
