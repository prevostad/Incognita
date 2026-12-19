/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:continuity`: the expected counts at a fixed horizon are continuous on `Θ^K`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:continuity`, continuity] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. Then `θ ↦ E_θ[N_k(T)]` is continuous on `Θ^K`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `Θ = interior (integrableExpSet id 𝔪)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); the learner is an LML `Algorithm Unit α ℝ`.
* "Continuous on `Θ^K`" is the continuity of the map on the subtype `{θ // ∀ j, θ j ∈ Θ}` (with the
  topology induced by `α → ℝ`), which is `ContinuousOn` on the set `Θ^K`. The map is written on the
  subtype because the run `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))` needs the
  instance to be a Markov kernel: it is, for `θ ∈ Θ^K`, by `isMarkovKernel_expFamilyBandit`, which
  the statement uses (`letI`) to build the instance. -/
theorem Incognita.Statements.P009.counts_continuous (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      Continuous fun θ : {θ : α → ℝ //
          ∀ j, θ j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)} ↦
        letI : ProbabilityTheory.IsMarkovKernel
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ.1) :=
          Incognita.StochasticBandits.isMarkovKernel_expFamilyBandit
            fun j ↦ interior_subset (θ.2 j)
        ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ.1))) := by
  sorry
