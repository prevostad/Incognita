/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched
public import Incognita.BatchedBandits.TiltedMeasure
public import LMLExplore.Bandits.LaiRobbins

/-! # P014, `lem:typical`: typical size of the likelihood ratio

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:typical`] In the setting of Definition `def:Q`, let `ρ ∈ {ρ⁻, ρ⁺}`, let
`D ∈ (0, ∞)` bound the lengths of the two intervals in which `log (dν_a/dρ)` (`ν_a`-a.s.) and
`log (dG/dρ)` (`G`-a.s.) take their values [INC-P000, Lemma `lem:tilts`(b)], and let `ε > 0`,
`z ≥ 0`. The threshold `Θ = N_a(t_ℓ) (KL(ν_a, ρ) + ε) + (N_a(t_q) - N_a(t_ℓ)) (KL(G, ρ) + ε) + z`
satisfies `𝐐(Λ^ρ ≥ Θ) ≤ e^{-8 ε z / D²}`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The setting (the tilt `G`, the kernel `νG`, `ρ`, `𝐐`
and `Λ^ρ`) is that of `Incognita.Statements.P014.change_of_measure`.
* "`D` bounds the lengths of the two intervals" is `hDν` and `hDG`: the values are a.s. in some
  `[l, l + D]`, as in `Incognita.Statements.P000.boundary_tilts_mix`.
* The divergences are `klDiv`, in `ℝ≥0∞`. They are finite here and enter through `toReal`. The
  difference of the counts is in `ℝ`, and the real number `Θ` is compared with `Λ^ρ` in `EReal`. -/
theorem Incognita.Statements.P014.likelihood_ratio_typical {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) (G : Measure ℝ) (hG : G ∈ unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (f : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable f ∧
      G = (ν a).withDensity f + cG • Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ f y ∧ f y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : ℓ < q)
    (νG : Kernel α ℝ) [IsMarkovKernel νG]
    (hνG : νG = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G))
    (ρ : Measure ℝ)
    (hρ : ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)
    {Λ : (ℕ → Round Unit α ℝ) → EReal}
    (hΛ : Λ = fun ω ↦
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ ((ν a).rnDeriv ρ y).toNNReal)
        (Finset.range (g.t ℓ)) ω +
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ (G.rnDeriv ρ y).toNNReal)
        (Finset.Ico (g.t ℓ) (g.t q)) ω)
    {D : ℝ} (hD : 0 < D)
    (hDν : ∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    (hDG : ∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    tiltedMeasure alg g (ℓ + 1) ν νG
        {ω | (((pullCount IT.action a (g.t ℓ) ω : ℝ) *
              ((InformationTheory.klDiv (ν a) ρ).toReal + ε) +
            ((pullCount IT.action a (g.t q) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
              ((InformationTheory.klDiv G ρ).toReal + ε) + z : ℝ) : EReal) ≤ Λ ω} ≤
      ENNReal.ofReal (Real.exp (-(8 * ε * z) / D ^ 2)) := by
  sorry
