/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferDiscretization
public import Incognita.StochasticBandits.ScreenCoreDiscretization

/-! # P001, `thm:u-transfer`(ii): the regret of the discretization converges to the risk

The proof of the frozen statement `Incognita.Statements.P001.transfer_uniform`, from
`transfer_discretization_of_third`: the learner `coreAlgorithm` of the statement is the one of that
lemma.

## Main statements

* `Incognita.P001.transfer_uniform` [INC-P001, Theorem `thm:u-transfer`(ii)].
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

/-- [INC-P001, Theorem `thm:u-transfer`(ii)] Let `π` be a continuous batched policy,
`Θ ⊆ ℝ^K × [0, ∞)^K` compact and `C₃ ≥ 0`. Then `|R_T(π_T[m_0, σ], ν) / (σ √T) - r(π, h; v)| → 0`
as `T → ∞`, uniformly over the triples `(ν, m_0, σ)` with `(h, v) ∈ Θ` and
`𝔼_{ν_k} |X - μ_k|³ ≤ C₃ σ³` for every `k`.

By sequences, as in the paper; the coupling of Step 2 truncates the rewards and uses Skorokhod's
embedding instead of the martingale functional central limit theorem
(`transfer_discretization_of_third`). The hypothesis `_hΘ₀` (`v ≥ 0` on `Θ`) is not used: `v_k` is a
variance divided by `σ²`; `nolint unusedArguments`: the signature is the frozen one. -/
@[nolint unusedArguments]
theorem transfer_uniform
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (hπ : π.IsPathContinuous)
    {Θ : Set ((α → ℝ) × (α → ℝ))} (hΘ : IsCompact Θ)
    (_hΘ₀ : Θ ⊆ Set.univ ×ˢ {v | ∀ k, 0 ≤ v k}) (C₃ : NNReal) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in Filter.atTop,
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (m₀ sc : ℝ)
        (h v : α → ℝ), 0 < sc →
        (∀ k, MeasureTheory.MemLp id 2 (ν k)) →
        (∀ k, h k = ((∫ x, x ∂(ν k)) - m₀) * Real.sqrt T / sc) →
        (∀ k, v k = ProbabilityTheory.variance id (ν k) / sc ^ 2) →
        (h, v) ∈ Θ →
        (∀ k, ∫⁻ x, ENNReal.ofReal (|x - ∫ y, y ∂(ν k)| ^ 3) ∂(ν k) ≤
          C₃ * ENNReal.ofReal (sc ^ 3)) →
        Incognita.StochasticBandits.ScreenCore.coreRegret e π T m₀ sc ν /
            ENNReal.ofReal (sc * Real.sqrt T) ≤
          π.riskVar P U Y h v + ENNReal.ofReal ε ∧
        π.riskVar P U Y h v ≤
          Incognita.StochasticBandits.ScreenCore.coreRegret e π T m₀ sc ν /
            ENNReal.ofReal (sc * Real.sqrt T) + ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := transfer_discretization_of_third e π hM hπ hΘ C₃.coe_nonneg hε
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT ν _ m₀ sc h v hsc hL hh hv hm h3
  have hs : 0 < sc * √T :=
    mul_pos hsc (Real.sqrt_pos.2 (Nat.cast_pos.2 (le_of_max_le_right hT)))
  have hs0 := (ENNReal.ofReal_pos.2 hs).ne'
  obtain ⟨h1, h2⟩ := hT₀ T (le_of_max_le_left hT) ν m₀ sc h v hsc hL hh hv hm fun k ↦
    (h3 k).trans_eq (by rw [ENNReal.ofReal_mul C₃.coe_nonneg, ENNReal.ofReal_coe_nnreal])
  constructor
  · exact ENNReal.div_le_of_le_mul' h1
  · have h4 := ENNReal.div_le_div_right h2 (ENNReal.ofReal (sc * √T))
    rwa [ENNReal.add_div, ENNReal.mul_div_right_comm, ENNReal.mul_div_right_comm,
      ENNReal.div_self hs0 ENNReal.ofReal_ne_top, one_mul, one_mul] at h4

end Incognita.P001
