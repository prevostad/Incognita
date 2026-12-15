/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011, `thm:approach`: a deterministic learner of 𝓜_0 within `η` of the trivial level

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Theorem `thm:approach`] Let `x ∈ (1, ∞)` and `η > 0`. There is a deterministic
learner `π = (π^g)_g` of `𝓜_0` such that, for every grid `g ∈ 𝒢_x`, `π^g` is consistent at the
batch ends of `g` and, for every `ν ∈ 𝒫`:
* for every sub-optimal arm `a` of `ν`,
  `lim_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ = limsup_t E_ν[N_a(t)] / log t = x² / 𝒦_inf(ν_a, m⋆)` and
  `liminf_t E_ν[N_a(t)] / log t ≤ (x + η) / 𝒦_inf(ν_a, m⋆)`;
* the same holds for the regret, with `x² S(ν)` and `(x + η) S(ν)`, where
  `S(ν) = ∑_(c : Δ_c > 0) Δ_c / 𝒦_inf(ν_c, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, consistency, instances, `𝒦_inf`,
rounds, the encodings of `liminf` and `limsup`), the regret and `S(ν)` as in
`Incognita.Statements.P011.main_regret_lower`, and:
* A deterministic learner for imposed grids (Definition `def:deterministic`: every kernel
  `π^g_t(· | h)` is a Dirac mass) is a family with `(π g).IsDeterministic` for every grid `g`,
  LML's `Learning.Algorithm.IsDeterministic`: each policy is `Kernel.deterministic f` for a
  measurable `f`. On a finite discrete set of arms a kernel whose values are all Dirac masses has
  a measurable action function (the proof of Lemma `lem:batchfn`, Step 1, says so), so the two
  notions agree.
* "For every `ν ∈ 𝒫`" binds a Markov kernel `ν` with `ν ∈ unitBandits α`, as in
  `IsConsistentAtBatchEnds`. The learner `π` is chosen before `ν` and `a`, as in the paper.
* "`lim_ℓ u(t_ℓ) = limsup_t u(t) = L`" is the conjunction of `Tendsto (fun ℓ ↦ u (g.t ℓ)) atTop
  (nhds L)`, `limsup_t u ≤ L` and `limsup_t u ≥ L`.
* The regret claims are stated for every `ν ∈ 𝒫`; when `ν` has no sub-optimal arm, `S(ν) = 0` and
  the regret is `0`, and they hold trivially, as in the paper. -/
theorem Incognita.Statements.P011.approach {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) {η : ℝ} (hη : 0 < η) :
    ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      (∀ g, (π g).IsDeterministic) ∧ Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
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
              (∀ c > (x + η) / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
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
            (∀ c' > (x + η) * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c')) := by
  sorry
