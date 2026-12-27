/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax

/-! # The worst-case regret of one policy

`worstCaseRegret alg E T` is `sup_{ν ∈ E} R_T(π, ν)`, the largest regret of the policy `π` at
horizon `T` over a class `E` of instances. It is the quantity whose infimum over the policies is
`minimaxRegret E T`. The statements about one anytime policy need it by itself: the infimum over the
policies is then outside the upper limit in `T` [INC-P017, Theorems `thm:main` and `thm:attain`].

## Main statements (the checks of AGENTS.md §6.4)

* `iInf_worstCaseRegret` (known case: the infimum over the policies is the minimax regret).
* `worstCaseRegret_le_iff`: a bound on the worst case is a bound on every instance.
* `worstCaseRegret_gaussian_ne_zero` (exclusion: it is not identically `0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*} [MeasurableSpace α]

/-- The **worst-case regret** `sup_{ν ∈ E} R_T(π, ν)` of the policy `alg` over the class `E` of
instances at horizon `T`, in `ℝ≥0∞`, with the conventions of `minimaxRegret`: the policy is LML's
learner `Algorithm Unit α ℝ`, `R_T(π, ν)` is the expectation of LML's `regret ν IT.action T` (rounds
`0, …, T - 1`), and the supremum runs over the Markov kernels of `E`. -/
noncomputable def worstCaseRegret (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) (T : ℕ) :
    ℝ≥0∞ :=
  ⨆ ν ∈ E, ⨆ h : IsMarkovKernel ν,
    letI := h
    ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)))

/-- **Known case**: the infimum of the worst-case regret over the policies is the minimax
regret. -/
lemma iInf_worstCaseRegret (E : Set (Kernel α ℝ)) (T : ℕ) :
    ⨅ alg : Algorithm Unit α ℝ, worstCaseRegret alg E T = minimaxRegret E T := rfl

/-- The worst-case regret is at most `c` if and only if the regret in every instance of the class
is at most `c`. -/
lemma worstCaseRegret_le_iff {alg : Algorithm Unit α ℝ} {E : Set (Kernel α ℝ)} {T : ℕ}
    {c : ℝ≥0∞} :
    worstCaseRegret alg E T ≤ c ↔ ∀ ν ∈ E, ∀ [IsMarkovKernel ν],
      ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)))
        ≤ c := by
  simp only [worstCaseRegret, iSup_le_iff]

/-- **Exclusion**: no policy has worst-case regret `0` on the Gaussian laws of variance `1` with
means in `[0, 1]`, for `K ≥ 2` arms and `T ≥ K - 1`. -/
lemma worstCaseRegret_gaussian_ne_zero [Fintype α] [MeasurableSingletonClass α]
    (alg : Algorithm Unit α ℝ) {T : ℕ} (hK : 2 ≤ Fintype.card α)
    (hT : (Fintype.card α - 1 : ℝ) ≤ T) :
    worstCaseRegret alg
      (productClass (fun _ : α ↦ {Q | ∃ m ∈ Set.Icc (0 : ℝ) 1, Q = gaussianReal m 1})) T ≠ 0 :=
  ne_bot_of_le_ne_bot (minimaxRegret_gaussian_ne_zero hK hT) (iInf_le _ alg)

end Incognita.StochasticBandits
