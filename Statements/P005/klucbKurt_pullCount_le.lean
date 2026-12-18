/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `thm:main`(i): the finite-time bound on the pulls of a suboptimal arm

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Theorem `thm:main`(i)] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. There is a constant `C_a(ε) ∈ [0, ∞)`, depending only on
`ν_a`, `m⋆`, `ε` and `κ`, such that for every `T ≥ 3` `KL-UCB-Kurt` satisfies, with
`k_ε = 𝒦_a - ε`, `L_T = log T + 2 log log T + 1` and
`n_T(ε) = max {n ≥ 0 : n (𝒦_a - ε) ≤ g(T, n)}`,
`E N_a(T) ≤ n_T(ε) + 5/2 + C_a(ε)
  ≤ (L_T + 2 log (1 + 2 (L_T + 2 log (4/k_ε))/k_ε))/k_ε + 5/2 + C_a(ε)`.

Differences of form with the paper:
* "Depending only on `ν_a`, `m⋆`, `ε` and `κ`" is written by the order of the quantifiers, as the
  constants of `kinf_lower_deviation` (decision 15 of `blueprint.md`): the law `P = ν_a`, the best
  mean `m = m⋆` (with `m(P) < m`: the arm is suboptimal) and `ε` come first, then the constant
  `C`, and only then the arms (a finite type `α : Type u` with at least two elements, `K ≥ 2`,
  universe-polymorphic in `u`), the instance `ν : Kernel α ℝ` (Markov) of `𝓗_κ^α`
  (`productClass fun _ ↦ kurtosisLaws κ`), the arm `a` with `ν a = P` and
  `⨆ b, ∫ x, id x ∂(ν b) = m`, the learner and the horizon `T`. So `C` depends on none of them.
* `𝒦_a` is `dInf (kurtosisLaws κ) P m` in `ℝ≥0∞`, used through `ENNReal.toReal`: it is at most
  `𝒦_∞(κ) < ∞` (`kinf_le_kinfInfty`), so `toReal` is `𝒦_a` itself.
* The paper's "`k_ε ∈ (0, 1)`" is not a conjunct of the statement. `k_ε > 0` is the hypothesis
  `ε < 𝒦_a`, and `k_ε < 1` follows from other frozen statements: `𝒦_a ≤ 𝒦_∞(κ)`
  (`kinf_le_kinfInfty`) and `𝒦_∞(κ) < 1/κ < 1` for `κ > 1` (`kinfInfty_bounds`,
  [INC-P005, Proposition `prop:kinfty`(iv)]).
* "`KL-UCB-Kurt` (with any order of the first pulls and any tie rule)" is every LML learner `alg`
  with `IsKLUCBKurt κ alg` (decision 7), run by `trajMeasure alg (Environment.bandit ν)`; `N_a(T)`
  is `pullCount IT.action a T`, the pulls of the rounds `0, …, T - 1`, the paper's rounds
  `1, …, T` (decision 6); `E N_a(T)` is its integral, a real number.
* `n_T(ε)` is the `sSup` in `ℕ` of `{n | n (𝒦_a - ε) ≤ g(T, n)}`, with `g = klucbKurtThreshold`;
  this set contains `0` and is bounded (`klucbKurt_termB`, [INC-P005, Lemma `lem:termB`]), so the
  `sSup` is its maximum. For `T ≥ 3`, `g(T, n) = L_T + 2 log (1 + n)`.
* `5/2` and the chain of two inequalities are the paper's. -/
theorem Incognita.Statements.P005.klucbKurt_pullCount_le.{u} {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {m : ℝ} (hm : ∫ x, id x ∂P < m) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α] (ν : ProbabilityTheory.Kernel α ℝ)
        [ProbabilityTheory.IsMarkovKernel ν],
        ν ∈ Incognita.StochasticBandits.productClass
            (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ) →
        ∀ a : α, ν a = P → (⨆ b, ∫ x, id x ∂(ν b)) = m →
        ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsKLUCBKurt κ alg →
        ∀ T : ℕ, 3 ≤ T →
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤
            (sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) ≤
                Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) + 5 / 2 + C ∧
          ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) ≤
                Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) + 5 / 2 + C ≤
            (Real.log T + 2 * Real.log (Real.log T) + 1 +
                2 * Real.log (1 + 2 * (Real.log T + 2 * Real.log (Real.log T) + 1 +
                  2 * Real.log (4 / ((LMLExplore.Bandits.dInf
                    (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε))) /
                  ((LMLExplore.Bandits.dInf
                    (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε))) /
              ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) + 5 / 2 + C := by
  sorry
