/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P000.LowerBound
public import Incognita.P011.TrivialLevel

/-! # P011, `thm:main`(i) and (iii), first claim: the trivial level over all rounds

[INC-P011, Theorem `thm:main`(i)]: for a learner of `𝓜_0` that is consistent at the batch ends
of every grid of `𝒢_x` with logarithmic counts there, the counts of a sub-optimal arm over all
rounds have `liminf_t E_ν[N_a(t)] / log t ≥ x / 𝒦_inf(ν_a, m⋆)` on every grid of `𝒢_x`; and
[INC-P011, Theorem `thm:main`(iii)] the same for the regret with `x S(ν)`.

The proof is that of the paper (Steps 2–4): [INC-P000, Theorem `thm:lower`] at the batch ends
(`Incognita.P000.lower_liminf`, `Incognita.P000.lower_regret_liminf`), then the trivial level
(`Incognita.P011.eventually_lt_div_log_of_monotoneOn`, the proof of Lemma `lem:trivial`), which
needs only that the expected counts and the regret are non-negative and non-decreasing in the
round: property (b) of a profile, and hence [INC-P011, Lemma `lem:prefix`], is not needed here.

## Main statements

* `Incognita.P011.main_lower`, `Incognita.P011.main_regret_lower`: the frozen statements
  `Incognita.Statements.P011.main_lower` and `Incognita.Statements.P011.main_regret_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

section Monotone

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- The expected count `t ↦ E[N_a(t)]` of an arm under a finite measure on the trajectories is
non-decreasing in the round (`Learning.monotone_pullCount`). -/
lemma monotone_integral_pullCount {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → α}
    (hA : ∀ n, Measurable (A n)) (P : Measure Ω) [IsFiniteMeasure P] (a : α) :
    Monotone (fun t : ℕ ↦ ∫ ω, (pullCount A a t ω : ℝ) ∂P) := fun _ _ hnm ↦
  integral_mono (integrable_pullCount hA a _) (integrable_pullCount hA a _)
    fun ω ↦ by exact_mod_cast pullCount_mono a hnm ω

/-- The regret `t ↦ ∑_c Δ_c E[N_c(t)]` is non-decreasing in the round (`Δ_c ≥ 0`). -/
lemma monotone_regret {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → α}
    (hA : ∀ n, Measurable (A n)) (P : Measure Ω) [IsFiniteMeasure P] (ν : Kernel α ℝ) :
    Monotone (fun t : ℕ ↦ ∑ c, gap ν c * ∫ ω, (pullCount A c t ω : ℝ) ∂P) := fun _ _ hnm ↦
  Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left (monotone_integral_pullCount hA P c hnm) gap_nonneg

end Monotone

/-- [INC-P011, Theorem `thm:main`(i)] Let `x ∈ (1, ∞)`, `π ∈ 𝓜_0`, `ν ∈ 𝒫` and `a` a sub-optimal
arm. If, on every grid `g ∈ 𝒢_x`, (H1) `π^g` is consistent at the batch ends and (H2)
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ < ∞`, then on every grid `g ∈ 𝒢_x`,
`liminf_(t → ∞) E_ν[N_a(t)] / log t ≥ x / 𝒦_inf(ν_a, m⋆)`.
[INC-P000, Theorem `thm:lower`(i)] at the batch ends, then the trivial level (Lemma `lem:trivial`,
in the form `eventually_lt_div_log_of_monotoneOn`). -/
theorem main_lower {α : Type*}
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
    ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  intro g hg c hc
  have hx0 : 0 < x := one_pos.trans hx
  obtain ⟨C, hC⟩ := hlog g hg
  have hends := Incognita.P000.lower_liminf hK g hx.le hg (π g) (hπ.isBatched g) (hcons g hg) ν hν
    ha (Or.inr (isBigO_log_t_of_eventually_div_lt g
      (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C))))
  refine eventually_lt_div_log_of_monotoneOn hx0
    (fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    ((monotone_integral_pullCount IT.measurable_action _ a).monotoneOn _) g hg hends c ?_
  rwa [sq, mul_div_assoc, mul_div_cancel_left₀ _ hx0.ne']

/-- [INC-P011, Theorem `thm:main`(iii), item (i) for the regret] Let `x ∈ (1, ∞)`, `π ∈ 𝓜_0`,
`ν ∈ 𝒫` and `a` a sub-optimal arm. If, on every grid `g ∈ 𝒢_x`, (H1) holds and (H2) holds for every
sub-optimal arm, then on every grid `g ∈ 𝒢_x`, `liminf_(t → ∞) R_(ν, π^g)(t) / log t ≥ x S(ν)`.
[INC-P000, Theorem `thm:lower`(iii)] at the batch ends, then the trivial level. The arm `a` and
`ha` are not used (the bound holds, trivially, when no arm is sub-optimal). -/
theorem main_regret_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (_ha : 0 < Bandits.gap ν a)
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
    ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c' < x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
            Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
              (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  intro g hg c' hc'
  have hx0 : 0 < x := one_pos.trans hx
  have hends := Incognita.P000.lower_regret_liminf hK g hx.le hg (π g) (hπ.isBatched g)
    (hcons g hg) ν hν (Or.inr fun c hc ↦ by
      obtain ⟨C, hC⟩ := hlog g hg c hc
      exact isBigO_log_t_of_eventually_div_lt g (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        (hC.mono fun _ h ↦ h.trans_lt (lt_add_one C)))
  refine eventually_lt_div_log_of_monotoneOn hx0
    (fun _ _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
    ((monotone_regret IT.measurable_action _ ν).monotoneOn _) g hg hends c' ?_
  rwa [sq, mul_assoc, mul_div_cancel_left₀ _ hx0.ne']

end Incognita.P011
