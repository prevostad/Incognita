/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.FEML

/-! # P012, `cor:two`(ii): `FEML(w^p, ε)` on `Θ_p`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:two`(ii)] Let `p ∈ (1/2, 1)` and `ε > 0`. The learner `FEML(w^p, ε)`
belongs to `𝓜_0`, and on every grid with ratio limit `x ∈ [1, ∞)` it is consistent at the batch ends
on `Θ_p`, with `limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≤ (1 + ε) x / (2 k_p)` and
`lim_ℓ R_{θ^p}(t_ℓ) / log t_ℓ = 0`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero` (`eΘ` and `e` are the
orders of `Θ_p` and of the arms; `[Nonempty Θ]` follows from `hΘ`). The class `Θ_p`, `k_p` and `w^p`
are written as in `Incognita.Statements.P012.twoInstance_constants`. The last limit is a limit of
real numbers. -/
theorem Incognita.Statements.P012.twoInstance_feml {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card Bool) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
              Real.log (g.t ℓ))) Filter.atTop ≤
        ENNReal.ofReal ((1 + ε) * (x / (2 * k))) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ (∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance p) b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance p)))) /
          Real.log (g.t ℓ)) Filter.atTop (nhds 0) := by
  sorry
