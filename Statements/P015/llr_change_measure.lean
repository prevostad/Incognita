/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched
public import Incognita.BatchedBandits.MeanBandit
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # P015, `lem:llr`: (ii), the change of measure at a batch end

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:llr`(ii)] Let `r, m` be two sequences in `J`, let `t_j` be a batch end of
the grid of a batched learner, and let `E` be an event determined by the rewards up to `t_j` and the
actions up to `t_{j+1}`. With `Λ = ∑_{s ≤ t_j} 1(A_s = a) log (dν_{r_s} / dν_{m_s})(Y_s)`, for every
real `y`, `P_r(E, Λ ≤ y) ≤ e^y P_m(E)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The laws `P_r` and `P_m` are written as in `Incognita.Statements.P015.llr_deviation`. The paper's
  case `u = 0`, `v = t_j` with `u < v` gives `1 ≤ j`.
* "Determined by the rewards up to `t_j` and the actions up to `t_{j+1}`" is measurability with
  respect to the σ-algebra of P012's `batchObs` at `t_j` and `t_{j+1}`: the actions and rewards of
  the first `t_j` rounds and the actions of the next batch.
* The constant `C_J` does not appear in (ii). -/
theorem Incognita.Statements.P015.llr_change_measure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁) (a : α)
    {r m : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Icc j₀ j₁) (hm : ∀ n, m n ∈ Set.Icc j₀ j₁)
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n)))]
    [∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (m n)))]
    {j : ℕ} (hj1 : 1 ≤ j) {E : Set (ℕ → Round Unit α ℝ)}
    (hE : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t j) (g.t (j + 1))) inferInstance] E) (y : ℝ) :
    (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (r n)))).real
      (E ∩ {ω | (∑ s ∈ Finset.range (g.t j), if IT.action s ω = a then
        llr (ρ.expFamily id (ρ.natParam id (r s))) (ρ.expFamily id (ρ.natParam id (m s)))
          (IT.feedback s ω) else 0) ≤ y}) ≤
      Real.exp y * (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (Function.update μ a (m n)))).real E := by
  sorry
