/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:mle`: likelihood ratios with random counts

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:mle`] Let `Θ` be finite and satisfy Assumption `ass:class`, `θ, λ ∈ Θ`,
`s ∈ [0, 1]`, `t ≥ 1` and `n ∈ ℕ^α`. For every learner,
`P_θ(Lik_t(λ) ≥ Lik_t(θ), N_c(t) ≥ n_c for every arm c) ≤ exp(-∑_c n_c Ch_s(θ_c, λ_c))`.

Differences of form with the paper: those of the class and of the learners, listed in the docstring
of `Incognita.Statements.P012.one_batch_ahead` (here the learner is any LML algorithm, batched or
not). `Lik_t` is `FEML.likelihood Θ _ h t`, `h` the history of the rounds `0, …, t - 1` (the paper's
rounds `1, …, t`), with Mathlib's Radon–Nikodym derivatives as densities; it does not depend on an
order of `Θ`, so `Θ` is only assumed finite. The exponent `∑_c n_c Ch_s(θ_c, λ_c)` is in `[0, ∞]`
(`0 · ∞ = 0`) and `exp(-·)` is Mathlib's `EReal.exp` (`e^{-∞} = 0`), as in
`Incognita.Statements.P012.chernoff_lintegral_eq_exp`. -/
theorem Incognita.Statements.P012.likelihood_ratio_tail {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (hfin : Θ.Finite)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Θ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (n : α → ℕ) (alg : Learning.Algorithm Unit α ℝ) :
    Learning.trajMeasure alg (Learning.Environment.bandit θ)
        {ω | Incognita.BatchedBandits.FEML.likelihood Θ θ
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) t ≤
            Incognita.BatchedBandits.FEML.likelihood Θ l
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) t ∧
          ∀ c, n c ≤ Learning.pullCount Learning.IT.action c t ω} ≤
      EReal.exp (-((∑ c, (n c : ENNReal) *
        Incognita.BatchedBandits.chernoffCoeff s (θ c) (l c) : ENNReal) : EReal)) := by
  sorry
