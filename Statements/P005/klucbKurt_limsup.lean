/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `thm:main`(ii): the first-order bounds of `KL-UCB-Kurt`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Theorem `thm:main`(ii)] Let `κ > 1`, `ν ∈ 𝓗_κ^α` and `a` a suboptimal arm. Then
`KL-UCB-Kurt` satisfies `limsup_{T → ∞} E N_a(T) / log T ≤ 1 / 𝒦_a`, with `𝒦_a = 𝒦(ν_a, m⋆)`, hence
`limsup_{T → ∞} R_T / log T ≤ C⋆(ν) = ∑_{b : Δ_b > 0} Δ_b / 𝒦(ν_b, m⋆)`.

Differences of form with the paper:
* The arms are a finite type `α` with at least two elements (`K ≥ 2`), `[DecidableEq α]`,
  `[MeasurableSpace α] [MeasurableSingletonClass α]`; the instance is `ν : Kernel α ℝ` (Markov)
  in `productClass fun _ ↦ kurtosisLaws κ` (`𝓗_κ^α`); means are `∫ x, id x ∂(ν b)`,
  `m⋆ = ⨆ b, ∫ x, id x ∂(ν b)`, gaps LML's `gap ν b`. The `ε` of the theorem does not enter (ii).
* `KL-UCB-Kurt` is every learner with `IsKLUCBKurt κ alg`, its run is
  `trajMeasure alg (Environment.bandit ν)`, `N_a(T)` is `pullCount IT.action a T`, and
  `R_T = ∑_b Δ_b E N_b(T)` is the expectation of LML's `regret ν IT.action T`
  (`= ∑_{t < T} Δ_{A_t}`, the same number), as in `klucbKurt_pullCount_le`.
* `𝒦(ν_b, m⋆)` is `dInf (kurtosisLaws κ) (ν b) m⋆` in `ℝ≥0∞`; `1 / 𝒦_a` is its inverse in
  `ℝ≥0∞`, and `C⋆(ν)` (`eq:cstar`) is `∑_{b : 0 < Δ_b} ofReal Δ_b / 𝒦(ν_b, m⋆)` in `ℝ≥0∞`, the
  constant of LMLExplore's Lai–Robbins bound
  (`eventually_mul_log_le_integral_regret_of_isConsistent`).
* Each `limsup` is written in eventual form (the roadmap's convention): for every real `c` with
  `1 / 𝒦_a < c` (respectively `C⋆(ν) < c`, compared in `ℝ≥0∞` through `ENNReal.ofReal c`),
  eventually `E N_a(T) ≤ c log T` (respectively `E R_T ≤ c log T`). This is the `limsup` inequality
  (and says nothing when the bound is `∞`), and avoids the junk value of a real `limsup`. -/
theorem Incognita.Statements.P005.klucbKurt_limsup {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    (∀ c : ℝ, (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
        (⨆ b, ∫ x, id x ∂(ν b)))⁻¹ < ENNReal.ofReal c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T) ∧
    ∀ c : ℝ, (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < Bandits.gap ν b),
        ENNReal.ofReal (Bandits.gap ν b) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν b)
            (⨆ b', ∫ x, id x ∂(ν b'))) < ENNReal.ofReal c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T := by
  sorry
