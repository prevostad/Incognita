/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P012, `lem:tilted`: the tilted measure against the two instances

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:tilted`] In the setting of Definition `def:tilted` (a class `Θ` satisfying
Assumption `ass:class`, a grid, a learner batched on it, `θ ∈ Θ`, `a = a⋆(θ)`, a tilt `λ⁰` with
`λ⁰_a = θ_a`), let `ℓ ≥ 2` and let `ρ` be an instance as in that definition. Then
* (i) `O_{ℓ-1}` has the same law under `𝐐_ℓ` and under `P_θ`;
* (ii) `S^ρ = S^ρ_1 + S^ρ_2` is a function of `O_ℓ`, finite `𝐐_ℓ`-almost surely, and
  `P_ρ(F) ≥ E_𝐐[1_F e^{-S^ρ}]` for every event `F ∈ σ(O_ℓ)`.

Differences of form with the paper: the conventions on the class and the learners are listed in the
docstring of `Incognita.Statements.P012.one_batch_ahead`.
* The tilt `λ⁰` is a kernel `l0` with laws on `[0, 1]`; `𝐐_ℓ` is `tiltedMeasure alg g ℓ θ l0`, a
  law of trajectories. `ρ` and the versions `g^ρ`, `h^ρ` of the densities are those of
  `IsTiltComparable`; the statement holds for every choice of the versions.
* `O_ℓ` is `batchObs` at `r = t_ℓ`, `M = t_{ℓ+1}`. The paper's rounds `u ≤ t_{ℓ-1}` are the rounds
  `n < t_{ℓ-1}`, and `t_{ℓ-1} < u ≤ t_ℓ` is `t_{ℓ-1} ≤ n < t_ℓ`.
* `S^ρ ∈ [-∞, ∞)` is in `EReal`, given by its defining equation `hSr`; "a function of `O_ℓ`" is:
  measurable for the σ-algebra `σ(O_ℓ)`, the comap of `O_ℓ`. `e^{-S^ρ}` is
  `EReal.exp (-S^ρ) ∈ [0, ∞]`, and `E_𝐐[1_F e^{-S^ρ}]` a lower integral over `F` -/
theorem Incognita.Statements.P012.tiltedMeasure_change_of_measure {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (hθ : θ ∈ Θ)
    (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (ρ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ρ]
    {gd hd : α → ℝ → NNReal}
    (hρ : Incognita.BatchedBandits.IsTiltComparable θ l0 ρ (Bandits.bestArm θ) gd hd)
    {Sr : (ℕ → Learning.Round Unit α ℝ) → EReal}
    (hSr : Sr = fun ω ↦
      Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback gd
        (Finset.range (g.t (ℓ - 1))) ω +
      Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback hd
        (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω) :
    -- (i)
    (Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0).map
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t (ℓ - 1)) (g.t ℓ)) =
      (Learning.trajMeasure alg (Learning.Environment.bandit θ)).map
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t (ℓ - 1)) (g.t ℓ)) ∧
    -- (ii)
    @Measurable _ _ (MeasurableSpace.comap
      (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
        (g.t ℓ) (g.t (ℓ + 1))) inferInstance) _ Sr ∧
    (∀ᵐ ω ∂(Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0), Sr ω ≠ ⊥ ∧ Sr ω ≠ ⊤) ∧
    ∀ F : Set (ℕ → Learning.Round Unit α ℝ),
      @MeasurableSet _ (MeasurableSpace.comap
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t ℓ) (g.t (ℓ + 1))) inferInstance) F →
      ∫⁻ ω in F, EReal.exp (-Sr ω) ∂(Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0) ≤
        Learning.trajMeasure alg (Learning.Environment.bandit ρ) F := by
  sorry
