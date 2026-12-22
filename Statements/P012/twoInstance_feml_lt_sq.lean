/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.FEML

/-! # P012, `cor:two`(iii): the factor `x²` fails on `Θ_p`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:two`(iii)] Let `p ∈ (1/2, 1)` and take a grid with ratio limit
`x > 1`. If `0 < ε < x - 1`, the learner `FEML(w^p, ε)` has
`limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ < x² C(θ°)`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero` (`eΘ` and `e` are the
orders of `Θ_p` and of the arms; `[Nonempty Θ]` follows from `hΘ`). The class `Θ_p`, `k_p` and `w^p`
are written as in `Incognita.Statements.P012.twoInstance_constants`. `ε > 0` is the hypothesis of
item (ii), whose learner this item is about. -/
theorem Incognita.Statements.P012.twoInstance_feml_lt_sq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (hεx : ε < x - 1) :
    Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
            Real.log (g.t ℓ))) Filter.atTop <
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance 0) := by
  sorry
