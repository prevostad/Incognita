/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P011, `cor:infimum`: the trivial level is the infimum of the worst `liminf`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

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
  `x² / 𝒦_inf`") use the encodings of `Incognita.Statements.P011.approach`. -/
theorem Incognita.Statements.P011.infimum {α : Type*}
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
