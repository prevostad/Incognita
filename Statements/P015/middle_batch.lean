/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `lem:middle`: few pulls in the middle batch

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:middle`] Under Assumption `ass:key`, let `p, η ∈ (0, 1)`. There are
`p₁ > 0` and `ℓ₀` such that, for every `ε ∈ (0, 1)` and every `ℓ ≥ ℓ₀` with
`P_μ(V_ℓ ≤ (1 - ε) log t_{ℓ+3}) ≥ p`, there are `ζ ∈ [0, 1/β]` and an event `E`, determined by the
rewards up to `t_{ℓ+1}` and the actions up to `t_{ℓ+2}`, with `Q_ℓ(E) ≥ p₁` and, on `E`,
`N_a(t_{ℓ+1}) ≤ log t_{ℓ+3} / min(Φ₁, Φ₂)`,
`N_a(t_ℓ) kl(μ_a, μ⋆) + (N_a(t_{ℓ+1}) - N_a(t_ℓ)) kl(r, μ⋆) ≤ (1 - ε - β ζ) log t_{ℓ+3}` and
`N_a(t_{ℓ+2}) - N_a(t_{ℓ+1}) ≤ t_{ℓ+3}^{ζ + 4 η}`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* Assumption `ass:key` is the list of hypotheses from `hx` to `hξ`: a grid with `x_ℓ → x > 1`, a
  consistent batched learner, `μ ∈ J^α` with `μ⋆ < max J`, a sub-optimal arm `a`, a degree `β > 0`
  and two means `r ∈ [μ_a, μ⋆]`, `ξ ∈ [μ_a, μ⋆)`.
* `Q_ℓ` (Definition `def:tilt`) is the law of the interaction with the means
  `batchTiltedMeans g μ a r ℓ n` at the round `n`; that these are Markov kernels follows from the
  other hypotheses.
* "Determined by" is as in `Incognita.Statements.P015.llr_change_measure`, at `t_{ℓ+1}` and
  `t_{ℓ+2}`. The differences of counts are in `ℝ`. -/
theorem Incognita.Statements.P015.middle_batch {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {β : ℝ} (hβ : 0 < β)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c))
    [∀ ℓ n, IsMarkovKernel (meanBandit ρ (batchTiltedMeans g μ a r ℓ n))]
    {p η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∃ ℓ₀ : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ℓ, ℓ₀ ≤ ℓ →
      p ≤ (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real
        {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3))} →
      ∃ ζ ∈ Set.Icc 0 (1 / β), ∃ E : Set (ℕ → Round Unit α ℝ),
        MeasurableSet[MeasurableSpace.comap
          (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] E ∧
        p₁ ≤ (trajMeasure alg (Environment.banditSeq fun n ↦
          meanBandit ρ (batchTiltedMeans g μ a r ℓ n))).real E ∧
        ∀ ω ∈ E,
          (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ Real.log (g.t (ℓ + 3)) /
            min (tiltCost ρ β (⨆ c, μ c) (μ a) ξ) (tiltCost ρ β (⨆ c, μ c) r ξ) ∧
          pullCount IT.action a (g.t ℓ) ω * ρ.expFamilyDiv id (μ a) (⨆ c, μ c) +
              ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
                ρ.expFamilyDiv id r (⨆ c, μ c) ≤
            (1 - ε - β * ζ) * Real.log (g.t (ℓ + 3)) ∧
          (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) - pullCount IT.action a (g.t (ℓ + 1)) ω ≤
            (g.t (ℓ + 3) : ℝ) ^ (ζ + 4 * η) := by
  sorry
