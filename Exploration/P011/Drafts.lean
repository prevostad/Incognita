/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011: drafts of the statements of `thm:approach`, `thm:m1` and `cor:infimum`

Drafts (not reviewed, not frozen, namespace `Incognita.Exploration.P011`): the statements of
[INC-P011, Theorem `thm:approach`, Theorem `thm:m1`, Corollary `cor:infimum`], written and compiled
in the first statements pull request of P011 and left out of it for its size. The next statements
pull request of P011, with the thinned grid and the postponed learner of Appendix C, freezes them
under `Statements/P011/` (with the names `approach`, `m1_levels`, `infimum`), after its own check
against the paper. The conventions are those of `Incognita.Statements.P011.main_lower`. -/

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
theorem Incognita.Exploration.P011.approach {α : Type*}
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
"`lim_ℓ = limsup_t = L`" as in `Incognita.Exploration.P011.approach`, and:
* `𝓜_1` is `InfoModel 1 π` [INC-P006, Definition `def:infomodel`]: during batch `ℓ + 1`, the
  policy depends on the grid only through `t 1, …, t (ℓ + 1)`.
* The paper fixes `x ∈ (1, ∞)` first and asserts a learner "which does not depend on `x`": the
  learner is therefore quantified before `x` (`∃ π, … ∀ x, 1 < x → …`), which is this claim.
* "`liminf_t u = L`" is the conjunction of `liminf_t u ≥ L` and `liminf_t u ≤ L`. -/
theorem Incognita.Exploration.P011.m1_levels {α : Type*}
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

/-- [INC-P011, Corollary `cor:infimum`] Let `x ∈ (1, ∞)`, `ν ∈ 𝒫` and `a` a sub-optimal arm of
`ν`. Let `𝒞` be the set of the learners `π ∈ 𝓜_0` that satisfy (H1)–(H2) of Theorem `thm:main` on
every grid of `𝒢_x` and, for `π ∈ 𝒞`,
`λ(π) = sup_(g ∈ 𝒢_x) liminf_(t → ∞) E_ν[N_a(t)] / log t`. Then `λ(π) > x / 𝒦_inf(ν_a, m⋆)` for
every `π ∈ 𝒞`, `inf_(π ∈ 𝒞) λ(π) = x / 𝒦_inf(ν_a, m⋆)`, and the infimum is the same over the
learners `π ∈ 𝒞` that, on every grid of `𝒢_x`, have the limit `x² / 𝒦_inf(ν_a, m⋆)` at the
batch ends and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)` over all rounds.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, consistency, instances, `𝒦_inf`,
rounds, the encodings of (H2) and of `limsup`), and:
* The statement names its objects with `let`: `kinf` is `𝒦_inf(ν_a, m⋆)`; `u π g t` is
  `E_ν[N_a(t)] / log t` under `π g`; `lam π` is `λ(π)`; `C` is `𝒞`; `C'` is the set of the
  learners of `𝒞` with the limit and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)` on every grid of `𝒢_x`.
* `λ(π)`, a supremum of lower limits that may be infinite, is computed in `EReal`: the lower limit
  is `Filter.liminf` of the sequence coerced to `EReal` (no junk value: `EReal` is a complete
  lattice), and the supremum over `𝒢_x` is `⨆ g, ⨆ (_ : Tendsto g.ratio atTop (nhds x)), …`; the
  infima over `𝒞` and over `C'` are `⨅ π ∈ C, lam π` and `⨅ π ∈ C', lam π` in `EReal`, compared
  with the real number `x / 𝒦_inf(ν_a, m⋆)` coerced to `EReal`.
* The conditions defining `C'` ("the limit at the batch ends and the `limsup` over all rounds are
  `x² / 𝒦_inf`") use the encodings of `Incognita.Exploration.P011.approach`. -/
theorem Incognita.Exploration.P011.infimum {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    let kinf : ℝ := (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal
    let u : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        Incognita.BatchedBandits.Grid (Fintype.card α) → ℕ → ℝ := fun π g t ↦
      (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t
    let lam : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        EReal := fun π ↦
      ⨆ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
        (_ : Filter.Tendsto g.ratio Filter.atTop (nhds x)),
        Filter.liminf (fun t : ℕ ↦ ((u π g t : ℝ) : EReal)) Filter.atTop
    let C : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
        ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
          Filter.Tendsto g.ratio Filter.atTop (nhds x) →
            Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
              (Incognita.BatchedBandits.unitBandits α) ∧
            ∃ C₀ : ℝ, ∀ᶠ ℓ in Filter.atTop, u π g (g.t ℓ) ≤ C₀}
    let C' : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | π ∈ C ∧ ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Filter.Tendsto (fun ℓ : ℕ ↦ u π g (g.t ℓ)) Filter.atTop (nhds (x ^ 2 / kinf)) ∧
          (∀ c > x ^ 2 / kinf, ∀ᶠ t : ℕ in Filter.atTop, u π g t < c) ∧
          (∀ c < x ^ 2 / kinf, ∃ᶠ t : ℕ in Filter.atTop, c < u π g t)}
    (∀ π ∈ C, (((x / kinf : ℝ)) : EReal) < lam π) ∧
      (⨅ π ∈ C, lam π) = ((x / kinf : ℝ) : EReal) ∧
      (⨅ π ∈ C', lam π) = ((x / kinf : ℝ) : EReal) := by
  sorry
