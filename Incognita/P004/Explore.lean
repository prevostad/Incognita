/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.CounterexampleSquare

/-! # P004, Lemma `lem:explore`: a point mass is explored logarithmically often

`Incognita.P004.imed_explore` ([INC-P004, Lemma `lem:explore`]): on two arms with `ν_{a₂} = δ_0`
and `ν_{a₁} ∈ 𝒮` of mean `m ∈ (0, 1)`, every IMED learner satisfies, almost surely under
`trajMeasure`, `liminf_T N₂(T)/log T ≥ 1/log (1/(1 - m))` (in eventual form).

The pathwise argument is `Incognita.P004.ae_eventually_pullCount_ge` (`CounterexampleSquare.lean`),
in LML's array model, for one `ε ∈ (0, 1)`. Here it is taken for the countably many
`ε_n = 1/(n + 2)` at once, and transferred to `trajMeasure` through the law of the trajectory of
the array model (`Learning.IsAlgEnvSeq.map_trajectory`), on a measurable event of trajectories.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits.ArrayModel
  Incognita.StochasticBandits

namespace Incognita.P004

/-- [INC-P004, Lemma `lem:explore`] In the setting of Theorem `thm:counter` (the arms `{1, 2}`,
`ν_2 = δ_0`, `ν_1 = P ∈ 𝒮`, IMED with any tie rule), with any `P ∈ 𝒮` such that
`m(P) ∈ (0, 1)` and no assumption on its tail, almost surely
`liminf_{T → ∞} N_2(T) / log T ≥ 1 / log (1 / (1 - m(P)))`, in eventual form: for almost every
trajectory and every `c < 1/d⋆`, eventually `c log T ≤ N₂(T)`. The array-model statement
`ae_eventually_pullCount_ge` for `ε_n = 1/(n + 2)` gives a measurable event of trajectories of
full measure, and every `c < 1/d⋆` is below some `(1 - ε_n)/d⋆`. -/
theorem imed_explore {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)),
      ∀ c : ℝ, c < 1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) →
        ∀ᶠ T : ℕ in Filter.atTop,
          c * Real.log T ≤ (Learning.pullCount Learning.IT.action a₂ T ω : ℝ) := by
  have : Fintype α := Fintype.ofFinite α
  have : DiscreteMeasurableSpace α := inferInstance
  have : StandardBorelSpace α := inferInstance
  have : Nonempty α := ⟨a₁⟩
  set dStar := Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) with hdStar
  have hdStar_pos : 0 < dStar := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  have hT := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hA := LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit alg ν
  -- the event of the trajectories, for the countably many `ε_n = 1/(n + 2)`
  set S : Set (ℕ → Round Unit α ℝ) := {τ | ∀ n : ℕ, ∀ᶠ T : ℕ in atTop,
      (1 - 1 / ((n : ℝ) + 2)) * Real.log T / dStar ≤ (pullCount IT.action a₂ T τ : ℝ)} with hS
  have hSm : MeasurableSet S := by
    have hSeq : S = ⋂ n : ℕ, ⋃ T₀ : ℕ, ⋂ T ∈ Set.Ici T₀, {τ : ℕ → Round Unit α ℝ |
        (1 - 1 / ((n : ℝ) + 2)) * Real.log T / dStar ≤ (pullCount IT.action a₂ T τ : ℝ)} := by
      ext τ
      simp [hS, eventually_atTop]
    rw [hSeq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun T₀ ↦
      MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
        (measurable_from_top.comp (measurable_pullCount hT.measurable_action a₂ T))
  -- it has full measure in the array model, hence under `trajMeasure`
  have harr : ∀ᵐ ω ∂(arrayMeasure ν), trajectory (noObs _) (action alg) (reward alg) ω ∈ S := by
    have hn : ∀ n : ℕ, ∀ᵐ ω ∂(arrayMeasure ν), ∀ᶠ T : ℕ in atTop,
        (1 - 1 / ((n : ℝ) + 2)) * Real.log T / dStar ≤ (pullCount (action alg) a₂ T ω : ℝ) :=
      fun n ↦ ae_eventually_pullCount_ge h12 hα h1 hm0 hm1 h2 halg (by positivity)
        ((div_lt_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    filter_upwards [ae_all_iff.2 hn] with ω hω
    exact hω
  have htraj : ∀ᵐ τ ∂(trajMeasure alg (Environment.bandit ν)), τ ∈ S := by
    rw [← hA.map_trajectory]
    exact (ae_map_iff (p := fun τ ↦ τ ∈ S) hA.measurable_trajectory.aemeasurable hSm).2 harr
  -- every `c < 1/d⋆` is below some `(1 - ε_n)/d⋆`
  filter_upwards [htraj] with τ hτ c hc
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop 1] with T hT1
    exact (mul_nonpos_of_nonpos_of_nonneg hc0
      (Real.log_nonneg (by exact_mod_cast hT1))).trans (Nat.cast_nonneg _)
  · have hcd : c * dStar < 1 := (lt_div_iff₀ hdStar_pos).1 hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - c * dStar by linarith)
    filter_upwards [hτ n, eventually_ge_atTop 1] with T hTn hT1
    refine le_trans ?_ hTn
    have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT1)
    have hεn : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [le_div_iff₀ hdStar_pos]
    nlinarith

end Incognita.P004
