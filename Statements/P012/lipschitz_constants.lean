/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:lipschitz`: the class `Θ_Lip`, its regularity and its constants

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:lipschitz`, the class and the constants] The class
`Θ_Lip = Θ_Lip(d, L)` is included in `Θ_B ⊆ 𝒫` and satisfies Assumption `ass:class`, and every
`θ ∈ Θ_Lip` is regular in `Θ_Lip`. For `θ ∈ Θ_Lip`, `a = a⋆(θ)` and `m_b = m_b(θ)`,
`C_∂(θ) = C(θ) = inf {∑_b η_b Δ_b(θ) : η ∈ [0, ∞)^α, ∑_b η_b kl(m_b, τ^c_b) ≥ 1 for every c ≠ a}`,
with the tents `τ^c_b = max(m_b, m⋆(θ) - L d(b, c))`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. The metric is a function `d : α → α → ℝ` with
the axioms of a metric as hypotheses: `hd0` (`d(b, c) = 0` iff `b = c`), `hds` (symmetry) and `hdt`
(the triangle inequality); `d ≥ 0` follows from them. `Θ_Lip(d, L)` is the variable `Θ`, given by
its defining equation `Θ = lipschitzClass d L`, and the tent at `c` is `tent d L θ c` (Definition
`def:lipschitz`). `IsStructuredClass` contains the inclusion in `𝒫`. The infimum is over finite
weights `η : α → ℝ≥0`, in `ℝ≥0∞`, as in `boundaryConstant`; `m_b(θ)` is `meanVec θ b` and `kl` is
LMLExplore's `klBer`. -/
theorem Incognita.Statements.P012.lipschitz_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.IsRegularIn Θ θ ∧
          Incognita.BatchedBandits.boundaryConstant Θ θ =
            Incognita.BatchedBandits.structuredConstant Θ θ ∧
          Incognita.BatchedBandits.structuredConstant Θ θ =
            ⨅ η ∈ {η : α → NNReal | ∀ c, c ≠ Bandits.bestArm θ →
                1 ≤ ∑ b, (η b : ENNReal) *
                  LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                    (Incognita.BatchedBandits.tent d L θ c b)},
              ∑ b, (η b : ENNReal) * ENNReal.ofReal (Bandits.gap θ b) := by
  sorry
