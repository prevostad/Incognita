/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:kdev`: deviations of the empirical divergence

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:kdev`] Let `ν ∈ 𝒫`, `a` a sub-optimal arm and `ν̂_{a,n}` the empirical law
of `n` independent rewards of `a`. For every `n ≥ 1`,
`P(|𝒦_inf(ν̂_{a,n}, m⋆) - 𝒦_a| > ζ (κ̄ n)^(-1/3) / 8) ≤ D_a n^(2/3) e^(-c_a n^(1/4))`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* The rewards `Z_{a,1}, Z_{a,2}, …` of the arm `a` (the paragraph "Rewards as stacks") are
  `Y : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, indexed from `0`, independent and with law `ν a`,
  as in `Incognita.Statements.P000.kinf_lower_deviation`;
  `ν̂_{a,n} = (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)`.
* `m⋆` and `𝒦_a` are `ms` and `Ka`, with their defining equations. Almost surely both divergences
  are finite, since `m⋆ < 1` and the rewards are in `[0, 1]`, so that `toReal` loses nothing.
* The constants of Definition `def:const` are `ζ = TwoAhead.zetaBar 𝒦_a`,
  `κ̄ = TwoAhead.kappaBar m⋆`, `D_a = TwoAhead.devConst m⋆ 𝒦_a` and `c_a = TwoAhead.devRate m⋆ 𝒦_a`.
  The levels, the nets and the grid of the paper's setting do not enter. -/
theorem Incognita.Statements.P014.empirical_divergence_tail {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (ν a) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | TwoAhead.zetaBar Ka * (TwoAhead.kappaBar ms * n) ^ (-(1 / 3) : ℝ) / 8 <
        |(LMLExplore.Bandits.dInf unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)) ms).toReal - Ka|} ≤
      TwoAhead.devConst ms Ka * (n : ℝ) ^ (2 / 3 : ℝ) *
        Real.exp (-(TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  sorry
