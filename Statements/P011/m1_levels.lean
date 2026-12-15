/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011, `thm:m1`: a deterministic learner of 𝓜_1 at both levels

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Theorem `thm:m1`] There is a deterministic learner `π = (π^g)_g` of `𝓜_1`, which
does not depend on `x`, such that, for every `x ∈ (1, ∞)` and every grid `g ∈ 𝒢_x`, `π^g` is
consistent at the batch ends of `g` and, for every `ν ∈ 𝒫`:
* for every sub-optimal arm `a` of `ν`,
  `lim_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ = limsup_t E_ν[N_a(t)] / log t = x² / 𝒦_inf(ν_a, m⋆)` and
  `liminf_t E_ν[N_a(t)] / log t = x / 𝒦_inf(ν_a, m⋆)`;
* the same holds for the regret, with `x² S(ν)` and `x S(ν)`, where
  `S(ν) = ∑_(c : Δ_c > 0) Δ_c / 𝒦_inf(ν_c, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids, consistency, instances, `𝒦_inf`, rounds, the
encodings of `liminf` and `limsup`), the regret and `S(ν)` as in
`Incognita.Statements.P011.main_regret_lower`, deterministic learners, "for every `ν ∈ 𝒫`" and
"`lim_ℓ = limsup_t = L`" as in `Incognita.Statements.P011.approach`, and:
* `𝓜_1` is `InfoModel 1 π` [INC-P006, Definition `def:infomodel`]: during batch `ℓ + 1`, the
  policy depends on the grid only through `t 1, …, t (ℓ + 1)`.
* The paper fixes `x ∈ (1, ∞)` first and asserts a learner "which does not depend on `x`": the
  learner is therefore quantified before `x` (`∃ π, … ∀ x, 1 < x → …`), which is this claim.
* "`liminf_t u = L`" is the conjunction of `liminf_t u ≥ L` and `liminf_t u ≤ L`. -/
theorem Incognita.Statements.P011.m1_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) :
    ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      (∀ g, (π g).IsDeterministic) ∧ Incognita.BatchedBandits.InfoModel (1 : ℕ∞) π ∧
      ∀ x : ℝ, 1 < x → ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α →
            (∀ a : α, 0 < Bandits.gap ν a →
              Filter.Tendsto (fun ℓ : ℕ ↦
                  (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log (g.t ℓ))
                Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf
                  Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c)) ∧
            (Filter.Tendsto (fun ℓ : ℕ ↦
                (∑ c, Bandits.gap ν c *
                  ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log (g.t ℓ))
              Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
            (∀ c' > x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c') ∧
            (∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' < x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' > x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c')) := by
  sorry
