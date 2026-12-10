/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.WeakConvergence
public import Incognita.StochasticBandits.LimitGame
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # P001, `lem:g-V`: Vitali under weak convergence

The proof of the frozen statement `Incognita.Statements.P001.vitali_weak` [INC-P001, Lemma
`lem:g-V`]: for `f : Θ × Ω → ℝ` continuous, `θ_n → θ`, `Q_n → Q` weakly and
`sup_n E_{Q_n}[f(θ_n, ·)²] < ∞`, `E_Q[f(θ, ·)²] < ∞` and `E_{Q_n}[f(θ_n, ·)] → E_Q[f(θ, ·)]`.

The varying parameter is absorbed in the measure: on the compact metric space
`S = {θ} ∪ {θ_n}` (a subtype of `Θ`), the products `δ_{θ_n} ⊗ Q_n` converge weakly to `δ_θ ⊗ Q`
(continuity of the product of probability measures and of `x ↦ δ_x`, Mathlib), and
`E_{Q_n}[f(θ_n, ·)]` is the integral of the continuous function `F(s, ω) = f(s, ω)` under
`δ_{θ_n} ⊗ Q_n`. The lemma is then the convergence of the integrals of a continuous function with
bounded second moments under weak convergence,
`Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd` (truncation at a level `M`,
whose error is at most `sup_n E[F²] / M`), and the lower semicontinuity of the second moment,
`Incognita.ProbabilityMeasure.lintegral_sq_le_of_tendsto` (portmanteau). The paper's proof uses
Skorokhod's representation instead, which Mathlib does not have.

## Main statements

* `Incognita.P001.vitali_weak` [INC-P001, Lemma `lem:g-V`].
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- [INC-P001, Lemma `lem:g-V`] Let `Θ` be a metric space, `f : Θ × Ω → ℝ` continuous,
`θ_n → θ` in `Θ`, and `Q_n → Q` weakly with `sup_n E_{Q_n}[f(θ_n, ·)²] < ∞`. Then
`E_Q[f(θ, ·)²] < ∞` and `E_{Q_n}[f(θ_n, ·)] → E_Q[f(θ, ·)]`. The measures `δ_{θ_n} ⊗ Q_n` on
`S × Ω`, `S = {θ} ∪ {θ_n}`, converge weakly to `δ_θ ⊗ Q`, and the lemma is
`Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd` and
`Incognita.ProbabilityMeasure.lintegral_sq_le_of_tendsto` for `F(s, ω) = f(s, ω)` on `S × Ω`.
The hypothesis `[Nontrivial α]` of the frozen statement is not used (`nolint unusedArguments`:
the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem vitali_weak
    {α : Type*} [Finite α] [Nontrivial α] {Θ : Type*} [MetricSpace Θ]
    {f : Θ × Incognita.StochasticBandits.LimitGame.Omega α → ℝ} (hf : Continuous f)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Filter.Tendsto θs Filter.atTop (nhds θ))
    {Qs : ℕ → MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)}
    {Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Filter.Tendsto Qs Filter.atTop (nhds Q))
    (hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (f (θs n, ω) ^ 2) ∂(Qs n : MeasureTheory.Measure _)) <
      ⊤) :
    ∫⁻ ω, ENNReal.ofReal (f (θ, ω) ^ 2) ∂(Q : MeasureTheory.Measure _) < ⊤ ∧
      Filter.Tendsto (fun n ↦ ∫ ω, f (θs n, ω) ∂(Qs n : MeasureTheory.Measure _)) Filter.atTop
        (nhds (∫ ω, f (θ, ω) ∂(Q : MeasureTheory.Measure _))) := by
  set S : Set Θ := insert θ (Set.range θs)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hθ.isCompact_insert_range
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let p : ℕ → S := fun n ↦ ⟨θs n, Or.inr ⟨n, rfl⟩⟩
  let p₀ : S := ⟨θ, Or.inl rfl⟩
  have hp : Tendsto p atTop (𝓝 p₀) := tendsto_subtype_rng.2 hθ
  let μs : ℕ → ProbabilityMeasure (S × Omega α) := fun n ↦ (diracProba (p n)).prod (Qs n)
  let μ : ProbabilityMeasure (S × Omega α) := (diracProba p₀).prod Q
  have hμ : Tendsto μs atTop (𝓝 μ) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp hp).prodMk_nhds hQ)
  let F : S × Omega α → ℝ := fun x ↦ f (x.1.val, x.2)
  have hF : Continuous F := hf.comp (by fun_prop)
  have hmeas : ∀ q : S, Measurable (Prod.mk q : Omega α → S × Omega α) := fun q ↦
    measurable_prodMk_left
  have hcoe : ∀ (q : S) (P : ProbabilityMeasure (Omega α)),
      (((diracProba q).prod P : ProbabilityMeasure (S × Omega α)) : Measure (S × Omega α)) =
        (P : Measure (Omega α)).map (Prod.mk q) := fun q P ↦ by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact Measure.dirac_prod q
  have hlint : ∀ (q : S) (P : ProbabilityMeasure (Omega α)),
      ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(((diracProba q).prod P : ProbabilityMeasure _) :
        Measure (S × Omega α)) = ∫⁻ ω, ENNReal.ofReal (f (q.val, ω) ^ 2) ∂(P : Measure _) :=
    fun q P ↦ by
      rw [hcoe, lintegral_map (by fun_prop) (hmeas q)]
  have hintg : ∀ (q : S) (P : ProbabilityMeasure (Omega α)),
      ∫ x, F x ∂(((diracProba q).prod P : ProbabilityMeasure _) : Measure (S × Omega α)) =
        ∫ ω, f (q.val, ω) ∂(P : Measure _) := fun q P ↦ by
    rw [hcoe, integral_map (hmeas q).aemeasurable hF.aestronglyMeasurable]
  have hB : (⨆ n, ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure (S × Omega α))) < ⊤ := by
    simpa only [μs, hlint] using hbound
  refine ⟨?_, ?_⟩
  · have := Incognita.ProbabilityMeasure.lintegral_sq_le_of_tendsto hμ hF
    simp only [μs, μ, hlint] at this
    exact this.trans_lt hbound
  · have := Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd hμ hF hB
    simpa only [μs, μ, hintg] using this

end Incognita.P001
