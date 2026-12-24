/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure

/-! # P012, `lem:stackQ`: reward stacks under the tilted measure

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:stackQ`] In the setting of Definition `def:tilted`, let `ℓ ≥ 2`. There is
a probability space that carries independent variables `X_{c,k} ∼ θ_c` and `X'_{c,k} ∼ λ⁰_c` (`c` an
arm, `k ≥ 1`) and a sequence `(A_u, Y_u)_{u ≤ t_{ℓ+1}}` with the law of the first `t_{ℓ+1}` rounds
under `𝐐_ℓ`, such that the `k`-th pull of `c` among the rounds `u ≤ t_{ℓ-1}` receives `X_{c,k}`, and
the `k`-th pull of `c` among the rounds `u > t_{ℓ-1}` receives `X'_{c,k}`. In particular, for `ρ` as
in Definition `def:tilted`, `S^ρ_1 = ∑_{c ≠ a} ∑_{k ≤ N_c(t_{ℓ-1})} log g^ρ_c(X_{c,k})` and
`S^ρ_2 = ∑_{c ≠ a} ∑_{k ≤ M_c} log h^ρ_c(X'_{c,k})`.

Differences of form with the paper: the setting is that of
`Incognita.Statements.P012.tiltedMeasure_change_of_measure`.
* The stacks are indexed from `0`: `X c k` is the paper's `X_{c,k+1}`. All the variables of the two
  families are independent (one family indexed by a disjoint union). The pull of `c` at the round
  `n` is the pull number `N_c(n)` (from `0`) of `c` among the rounds `< t_{ℓ-1}`, and, for
  `n ≥ t_{ℓ-1}`, the pull number `N_c(n) - N_c(t_{ℓ-1})` among the rounds `≥ t_{ℓ-1}`.
* `A` and `Y` are defined at every round of `ℕ`; only the rounds `n < t_{ℓ+1}` are constrained. The
  probability space is in `Type`, as in `Incognita.Statements.P000.stacks_realization`.
* `S^ρ_1`, `S^ρ_2` are formed with the processes `A`, `Y` of the new space; the two formulas hold at
  every point, for every `ρ` and every choice of the versions. `M_c = N_c(t_ℓ) - N_c(t_{ℓ-1})` is a
  subtraction of natural numbers that never truncates -/
theorem Incognita.Statements.P012.exists_stacks_tiltedMeasure {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (hθ : θ ∈ Θ)
    (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (X X' : α → ℕ → Ω → ℝ) (A : ℕ → Ω → α)
      (Y : ℕ → Ω → ℝ),
      -- the two families of stacks
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun p : α × ℕ ↦ X p.1 p.2) (fun p : α × ℕ ↦ X' p.1 p.2)) P ∧
      (∀ c k, ProbabilityTheory.HasLaw (X c k) (θ c) P) ∧
      (∀ c k, ProbabilityTheory.HasLaw (X' c k) (l0 c) P) ∧
      -- the law of the first `t_{ℓ+1}` rounds
      (∀ n, Measurable (A n)) ∧ (∀ n, Measurable (Y n)) ∧
      P.map (fun ω (i : Fin (g.t (ℓ + 1))) ↦ (A i ω, Y i ω)) =
        (Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0).map
          (fun ω (i : Fin (g.t (ℓ + 1))) ↦ (Learning.IT.action i ω, Learning.IT.feedback i ω)) ∧
      -- the rewards are read on the stacks
      (∀ ω, ∀ n < g.t (ℓ - 1), Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω) ω) ∧
      (∀ ω, ∀ n, g.t (ℓ - 1) ≤ n → n < g.t (ℓ + 1) →
        Y n ω = X' (A n ω) (Learning.pullCount A (A n ω) n ω -
          Learning.pullCount A (A n ω) (g.t (ℓ - 1)) ω) ω) ∧
      -- the log-likelihood ratios
      ∀ (ρ : ProbabilityTheory.Kernel α ℝ) (gd hd : α → ℝ → NNReal),
        Incognita.BatchedBandits.IsTiltComparable θ l0 ρ (Bandits.bestArm θ) gd hd → ∀ ω,
        Incognita.BatchedBandits.logLikelihoodRatio A Y gd (Finset.range (g.t (ℓ - 1))) ω =
          ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
            ∑ k ∈ Finset.range (Learning.pullCount A c (g.t (ℓ - 1)) ω),
              ENNReal.log (gd c (X c k ω)) ∧
        Incognita.BatchedBandits.logLikelihoodRatio A Y hd
            (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω =
          ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
            ∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω -
                Learning.pullCount A c (g.t (ℓ - 1)) ω),
              ENNReal.log (hd c (X' c k ω)) := by
  sorry
