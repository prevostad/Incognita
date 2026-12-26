/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # P015, `lem:llr`: (i), the log-likelihood ratio is close to its compensator

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:llr`(i)] Let `r, m` be two sequences in `J` and `u < v`. Under `P_r`, the
law of the interaction when a pull of `a` at the round `s` has the law `ν_{r_s}` and the other arms
have the means of `μ`, let `Λ = ∑_{u < s ≤ v} 1(A_s = a) log (dν_{r_s} / dν_{m_s})(Y_s)` and
`Γ = ∑_{u < s ≤ v} 1(A_s = a) kl(r_s, m_s)`. For every `n ≥ 1` and every `y > 0`,
`P_r(|Λ - Γ| ≥ y, N_a(v) - N_a(u) ≤ n) ≤ C_J n max_{u < s ≤ v} (r_s - m_s)² / y²`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* Rounds from `0`: the paper's `u < s ≤ v` is `s ∈ Finset.Ico u v`, and the paper's `r_s` is `r` at
  the round `s - 1`. The maximum is a real `⨆` over the finite nonempty set `Set.Ico u v`.
* The paper's `C_J` is the constant of Lemma `lem:family`. Here `C` is any number `≥ 1` with the
  bound of `lem:family`(iii) on the variance (`hC`), its only property that the proof uses; the
  constant of `Incognita.Statements.P015.family_regularity` is one.
* `P_r` is `trajMeasure alg (Environment.banditSeq _)`, with the instance `μ^{(r n)}` at the round
  `n`. The Markov kernels follow from the hypotheses. As in the paper, no grid appears in (i), and
  the learner is arbitrary.
* `N_a(v) - N_a(u) ≤ n` is written without a subtraction in `ℕ`. -/
theorem Incognita.Statements.P015.llr_deviation {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
        (ρ.expFamily id (ρ.natParam id r)) ≤ C * (m - m') ^ 2)
    (alg : Algorithm Unit α ℝ) {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁) (a : α)
    {r m : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Icc j₀ j₁) (hm : ∀ n, m n ∈ Set.Icc j₀ j₁)
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))]
    {u v : ℕ} (huv : u < v) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (r n)))).real
      {ω | y ≤ |(∑ s ∈ Finset.Ico u v, if IT.action s ω = a then
              llr (ρ.expFamily id (ρ.natParam id (r s))) (ρ.expFamily id (ρ.natParam id (m s)))
                (IT.feedback s ω) else 0) -
            ∑ s ∈ Finset.Ico u v, if IT.action s ω = a then
              ρ.expFamilyDiv id (r s) (m s) else 0| ∧
          pullCount IT.action a v ω ≤ pullCount IT.action a u ω + n} ≤
      C * n * (⨆ s : Set.Ico u v, (r s - m s) ^ 2) / y ^ 2 := by
  sorry
