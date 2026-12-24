/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure

/-! # P012, `lem:typical`: typical values of the log-likelihood ratios

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:typical`] In the setting of Definition `def:tilted`, let `ρ¹, ρ²` be two
instances as in that definition and `ε_H > 0`. For `β > 0` and `ℓ ≥ 2`, let `T_β` be the event on
which, for both `ρ ∈ {ρ¹, ρ²}`,
`S^ρ_1 ≤ ∑_{c ≠ a} N_c(t_{ℓ-1}) (KL(θ_c, ρ_c) + ε_H) + K β` and
`S^ρ_2 ≤ ∑_{c ≠ a} M_c (KL(λ⁰_c, ρ_c) + ε_H) + K β`. Then `T_β ∈ σ(O_ℓ)`, and there is a function
`p_T`, which depends on `θ`, `λ⁰`, `ρ¹`, `ρ²` and `ε_H` but not on `ℓ` nor on the learner, with
`𝐐_ℓ(T_βᶜ) ≤ p_T(β)` for every `ℓ ≥ 2` and `p_T(β) → 0` as `β → ∞`.

Differences of form with the paper: the setting is that of
`Incognita.Statements.P012.tiltedMeasure_change_of_measure`.
* The dependence of `p_T` is the order of the quantifiers: `p_T` is chosen before the grid, the
  learner, `ℓ`, `β` and the versions of the densities.
* The instances `ρ¹, ρ²` are `ρ i`, `i : Fin 2`, with versions `gd i`, `hd i` of their densities;
  the conditions on `ρ i` do not involve the versions, which exist by
  `Incognita.BatchedBandits.exists_isTiltComparable`.
* The divergences are finite and enter through `toReal`; the bounds are real numbers, compared with
  `S^ρ_1, S^ρ_2 ∈ [-∞, ∞)` in `EReal`. `K` is the number of arms, `M_c = N_c(t_ℓ) - N_c(t_{ℓ-1})`.
* `T_β` is the variable `Tb`, given by its defining equation -/
theorem Incognita.Statements.P012.tilted_typical_values {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (hθ : θ ∈ Θ)
    (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (ρ : Fin 2 → ProbabilityTheory.Kernel α ℝ)
    (hρ : ∀ i c, ρ i c ∈ Incognita.BatchedBandits.unitLaws)
    (hρa : ∀ i, ρ i (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (hρθ : ∀ i c, InformationTheory.klDiv (θ c) (ρ i c) ≠ ⊤)
    (hρl : ∀ i c, InformationTheory.klDiv (l0 c) (ρ i c) ≠ ⊤) {εH : ℝ} (hεH : 0 < εH) :
    ∃ pT : ℝ → ℝ, Filter.Tendsto pT Filter.atTop (nhds 0) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ),
        Incognita.BatchedBandits.IsBatched alg g → ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ β : ℝ, 0 < β →
        ∀ gd hd : Fin 2 → α → ℝ → NNReal,
        (∀ i, Incognita.BatchedBandits.IsTiltComparable θ l0 (ρ i) (Bandits.bestArm θ)
          (gd i) (hd i)) →
        ∀ Tb : Set (ℕ → Learning.Round Unit α ℝ),
        Tb = {ω | ∀ i,
          Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback (gd i)
              (Finset.range (g.t (ℓ - 1))) ω ≤
            ((∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
              (Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω : ℝ) *
                ((InformationTheory.klDiv (θ c) (ρ i c)).toReal + εH) +
              Fintype.card α * β : ℝ) : EReal) ∧
          Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback (hd i)
              (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω ≤
            ((∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
              ((Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ) -
                  Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω) *
                ((InformationTheory.klDiv (l0 c) (ρ i c)).toReal + εH) +
              Fintype.card α * β : ℝ) : EReal)} →
        @MeasurableSet _ (MeasurableSpace.comap
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1))) inferInstance) Tb ∧
        Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0 Tbᶜ ≤ ENNReal.ofReal (pT β) := by
  sorry
