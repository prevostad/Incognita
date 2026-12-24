/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:multi-kl`: multi-arm concentration of the Bernoulli divergences

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:multi-kl`] Let `θ ∈ Θ_B` with means `m_b`, let any learner interact with
`θ`, and let `t ≥ 2`, `δ > 0` and `c ∈ (0, 1)`. Then `P_θ(∑_b N_b(t) kl(m̂_b(t), m_b) ≥ δ)` is at
most `(4K/c)^K (log t / log(1 + c) + 2)^K exp(-(1 - c)/(1 + c) δ)`.

Differences of form with the paper: those of the learner and of the empirical means, listed in the
docstring of `Incognita.Statements.P012.empMean_deviation`. The paper's `α` is `c`. The sum is in
`ℝ≥0∞`, with LMLExplore's `klBer`; a term with `N_b(t) = 0` is `0`. The rewards are almost surely
in `{0, 1}`, so `m̂_b(t) ∈ [0, 1]` and `klBer`, which clamps its arguments to `[0, 1]`, is the
paper's `kl`. -/
theorem Incognita.Statements.P012.multi_arm_klBer_tail {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (alg : Learning.Algorithm Unit α ℝ) (θ : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α)
    {t : ℕ} (ht : 2 ≤ t) {δ c : ℝ} (hδ : 0 < δ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (Learning.trajMeasure alg (Learning.Environment.bandit θ)).real
        {τ | ENNReal.ofReal δ ≤ ∑ b, (Learning.pullCount Learning.IT.action b t τ : ENNReal) *
          LMLExplore.klBer (Learning.empMean Learning.IT.action Learning.IT.feedback b t τ)
            (Incognita.BatchedBandits.meanVec θ b)} ≤
      (4 * Fintype.card α / c) ^ Fintype.card α *
        (Real.log t / Real.log (1 + c) + 2) ^ Fintype.card α *
        Real.exp (-((1 - c) / (1 + c) * δ)) := by
  sorry
