/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:optimal`(a): the `limsup` of `E N_i(T) / log T` for IMED

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(a)] Let `ν ∈ 𝒮^α` be an instance with `m⋆ < 1`, `j` an
optimal arm with `ν_j ∈ 𝒮_2` and `i` a suboptimal arm (the assumptions of Theorem `thm:main`).
Then IMED, with any tie rule, satisfies `limsup_{T → ∞} E N_i(T) / log T ≤ 1 / 𝒦_inf(ν_i, m⋆)`.

Differences of form with the paper:
* The arms, the instance, the means, `m⋆`, the gaps, IMED with a tie rule (`IsIMED alg`), its run
  and `N_i(T)` are as in `imed_pullCount_le` (Definitions `def:model`, `def:run`, `def:imed`).
* `𝒦_inf(ν_i, m⋆)` is `dInf semiBoundedLaws (ν i) m⋆` in `ℝ≥0∞`, used through `ENNReal.toReal`;
  under these hypotheses it is in `(0, ∞)` (`main_constants`), so `1 / toReal` is the paper's
  `1 / 𝒦_inf(ν_i, m⋆)`.
* The `limsup` is written in eventual form (the roadmap's convention): for every real
  `c > 1 / 𝒦_inf(ν_i, m⋆)`, eventually `E N_i(T) ≤ c log T`. This is the `limsup` inequality,
  and avoids the junk value of a real `limsup` of an unbounded sequence. -/
theorem Incognita.Statements.P004.imed_limsup {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg)
    {c : ℝ} (hc : 1 / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
      (⨆ a, ∫ x, id x ∂(ν a))).toReal < c) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T := by
  sorry
