/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.FEML

/-! # P012, `cor:twofull`(ii): `FEML` on `Θ_{q,r}`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`(ii)] Let `0 < q < 1/2 < r < 1`. The allocation
`w = (0, 1 / Ch⋆_{q,r})` is covering for `Θ_{q,r}`, and for every `ε > 0` the learner `FEML(w, ε)`
of `𝓜_0` is, on every grid with ratio limit `x ∈ (1, ∞)`, consistent at the batch ends on `Θ_{q,r}`,
with `limsup_ℓ R_{θ^q}(t_ℓ) / log t_ℓ ≤ (1 + ε) x (1/2 - q) / Ch⋆_{q,r}`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero` (`eΘ` and `e` are the
orders of `Θ_{q,r}` and of the arms; `[Nonempty Θ]` follows from `hΘ`). `Θ_{q,r}` and `Ch⋆_{q,r}`
are written as in `Incognita.Statements.P012.twoFull_constants`; `Ch⋆_{q,r} ∈ (0, ∞)` by that
statement, so that `w : Bool → ℝ≥0`, which is `0` at `true` and `(Ch⋆_{q,r}.toNNReal)⁻¹` at `false`,
is the paper's allocation -/
theorem Incognita.Statements.P012.twoFull_feml {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Chs : ENNReal} (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else Chs.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε) :
    Incognita.BatchedBandits.IsCovering Θ w ∧
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card Bool) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 < x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
              Real.log (g.t ℓ))) Filter.atTop ≤
        ENNReal.ofReal ((1 + ε) * (x * (1 / 2 - q))) / Chs := by
  sorry
