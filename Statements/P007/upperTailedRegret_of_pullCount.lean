/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:tails`(i): upper-tailed counts give an upper-tailed pseudo-regret

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:tails`(i)] Let `E` be a class, `f : {2, 3, …} → (0, ∞)` and `π` a
learner. If `π` has `f`-upper tailed counts on `E` with the constants `C, C̃ > 0`, it has `f`-upper
tailed pseudo-regret on `E` with the constants `(K - 1) C` and `(K - 1) C̃`: for every `ν ∈ E` with
a unique optimal arm and every `n ≥ 2`, `P(R̂_n ≥ (K - 1) C log n / Δ_min) ≤ (K - 1) C̃ / f(n)`.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = Fintype.card α ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* `f` is `ℕ → ℝ`, positive on `n ≥ 2` (`hf`); only its values at `n ≥ 2` are used.
* "Has `f`-upper tailed counts (pseudo-regret) with the constants …" is the condition of Definition
  `def:tails` with these constants, written out as in `HasUpperTailedPullCount` (hypothesis `h`)
  and `HasUpperTailedRegret` (conclusion), which are its existential forms: the probability is the
  measure under LML's run `trajMeasure π (Environment.bandit ν)` (Markov kernels of `E`), in
  `ℝ≥0∞`, with the bound `ENNReal.ofReal (·)`; "a unique optimal arm" is `∃! a, gap ν a = 0`;
  `N_a(n)` is `pullCount IT.action a n`, `R̂_n` is LML's `regret ν IT.action n`, and `Δ_min` is
  `⨅ a : {a // 0 < gap ν a}, gap ν a`. -/
theorem Incognita.Statements.P007.upperTailedRegret_of_pullCount {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n)
    {π : Learning.Algorithm Unit α ℝ} {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (h : ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], (∃! a, Bandits.gap ν a = 0) →
      ∀ a, 0 < Bandits.gap ν a → ∀ n : ℕ, 2 ≤ n →
        Learning.trajMeasure π (Learning.Environment.bandit ν)
            {ω | C * Real.log n / Bandits.gap ν a ^ 2 ≤
              (Learning.pullCount Learning.IT.action a n ω : ℝ)} ≤
          ENNReal.ofReal (C' / f n)) :
    ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], (∃! a, Bandits.gap ν a = 0) →
      ∀ n : ℕ, 2 ≤ n →
        Learning.trajMeasure π (Learning.Environment.bandit ν)
            {ω | ((Fintype.card α : ℝ) - 1) * C * Real.log n /
                (⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a) ≤
              Bandits.regret ν Learning.IT.action n ω} ≤
          ENNReal.ofReal (((Fintype.card α : ℝ) - 1) * C' / f n) := by
  sorry
