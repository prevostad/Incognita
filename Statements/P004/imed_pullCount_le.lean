/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `thm:main`, the finite-time bound: IMED under a finite variance of one optimal arm

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Theorem `thm:main`, finite-time bound] Let `ν ∈ 𝒮^α` be an instance with `m⋆ < 1`,
`j` an optimal arm with `ν_j ∈ 𝒮_2`, `i` a suboptimal arm, `𝒦_i = 𝒦_inf(ν_i, m⋆)` and
`δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`. Then IMED, with any tie rule, satisfies for every `T ≥ 1`
`E N_i(T) ≤ 1 + log T / (𝒦_i - 2δ/(1 - m⋆)) + 1 / (1 - exp(-Λ̃_i(δ))) + Γ(ν_j, m⋆ - δ)`, where
`Λ̃_i(δ) = Λ̃(ν_i, m⋆, 𝒦_i - δ/(1 - m⋆))`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* An instance is a kernel `ν : Kernel α ℝ` with `ν ∈ productClass (fun _ ↦ semiBoundedLaws)`
  (`ν ∈ 𝒮^α`); `[IsMarkovKernel ν]` follows from it and is needed to form the run. Means are
  `∫ x, id x ∂(ν a)`, `m⋆ = ⨆ a, ∫ x, id x ∂(ν a)`, gaps are LML's `gap ν a`; `ν_j ∈ 𝒮_2` is
  `ν j ∈ semiBoundedMomentLaws 2`.
* "IMED with any tie rule" is every LML learner `alg` with `IsIMED alg` (Definition `def:imed`:
  after every history its policy is concentrated on the arms of minimal index; the tie rule is the
  policy). Its run on `ν` is `trajMeasure alg (Environment.bandit ν)`, rounds from `0`, and
  `N_i(T)` is `pullCount IT.action i T`, the pulls of `i` in the rounds `0, …, T - 1`
  (Definition `def:run`).
* `𝒦_i` is `dInf semiBoundedLaws (ν i) m⋆` in `ℝ≥0∞`, used through `ENNReal.toReal`: it is finite
  under these hypotheses (`main_constants`), so `toReal` is `𝒦_i` itself. `Λ̃` is
  `chernoffRate` (Definition `def:rate`). `Γ` is `devFunctional` (Definition `def:dev`), in
  `ℝ≥0∞`, used through `toReal`; it is finite under these hypotheses (`main_constants`), so the
  bound is the paper's. -/
theorem Incognita.Statements.P004.imed_pullCount_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤
      1 + Real.log T /
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - 2 * δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) +
        1 / (1 - Real.exp (-Incognita.StochasticBandits.chernoffRate (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))))) +
        (Incognita.StochasticBandits.devFunctional (ν j)
          ((⨆ a, ∫ x, id x ∂(ν a)) - δ)).toReal := by
  sorry
