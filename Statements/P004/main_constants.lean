/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `thm:main`, the constants: `0 < 𝒦_i < ∞`, `Λ̃_i(δ) > 0` and `Γ(ν_j, m⋆ - δ) < ∞`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Theorem `thm:main`, the constants] Let `ν ∈ 𝒮^α` be an instance with `m⋆ < 1`, `j`
an optimal arm with `ν_j ∈ 𝒮_2` and `i` a suboptimal arm. Then `0 < 𝒦_i < ∞`, where
`𝒦_i = 𝒦_inf(ν_i, m⋆)`. Moreover, for every `δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`,
`Λ̃_i(δ) = Λ̃(ν_i, m⋆, 𝒦_i - δ/(1 - m⋆)) > 0` and `Γ(ν_j, m⋆ - δ) < ∞`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`; `Finite`, since no sum over the arms appears) and
  `[MeasurableSpace α] [MeasurableSingletonClass α]` (every family of laws is a kernel, the
  roadmap's convention).
* An instance is a kernel `ν : Kernel α ℝ`; `ν ∈ 𝒮^α` is `ν ∈ productClass (fun _ ↦
  semiBoundedLaws)`; `[IsMarkovKernel ν]` follows from it. The mean of `ν_a` is the Bochner
  integral `∫ x, id x ∂(ν a)`, `m⋆` is `⨆ a, ∫ x, id x ∂(ν a)` and the gap is LML's `gap ν a`
  (an optimal arm has `gap ν j = 0`, a suboptimal arm `0 < gap ν i`); `ν_j ∈ 𝒮_2` is
  `ν j ∈ semiBoundedMomentLaws 2`.
* `𝒦_inf(P, μ) = 𝒦_inf(P, μ; 𝒮)` is LMLExplore's `dInf semiBoundedLaws P μ`, in `ℝ≥0∞`
  (Definition `def:kinf`). Once `𝒦_i < ∞` is known, `𝒦_i` enters the range of `δ` and the rate
  through `ENNReal.toReal`, which is then `𝒦_i` itself.
* `Λ̃` is `chernoffRate` and `Γ` is `devFunctional` (Definitions `def:rate` and `def:dev`).
* The paper states the claims about `Λ̃_i(δ)` and `Γ` after fixing `δ`; here they are quantified
  over `δ` inside the statement, and the claim about `𝒦_i` comes first, as in the paper. The
  hypotheses on `j` are the paper's, although the claims on `𝒦_i` and `Λ̃_i(δ)` do not involve
  `j`. The finite-time bound of the theorem is `imed_pullCount_le`. -/
theorem Incognita.Statements.P004.main_constants {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i) :
    0 < LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a)) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a)) < ⊤ ∧
      ∀ δ : ℝ, 0 < δ → δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
          (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 →
        0 < Incognita.StochasticBandits.chernoffRate (ν i) (⨆ a, ∫ x, id x ∂(ν a))
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) ∧
        Incognita.StochasticBandits.devFunctional (ν j) ((⨆ a, ∫ x, id x ∂(ν a)) - δ) < ⊤ := by
  sorry
