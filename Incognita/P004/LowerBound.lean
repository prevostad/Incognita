/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.MomentClass
public import Incognita.StochasticBandits.IMED
public import Incognita.StochasticBandits.LaiRobbinsUFC

/-! # P004, Corollary `cor:optimal`(b): the lower bounds on `ℳ_r`

[INC-P004, Corollary `cor:optimal`(b), lower bounds]: the Lai–Robbins bound for the learners
uniformly fast convergent on `ℳ_r^α` [GMS19, Theorem 1]
(`Incognita.StochasticBandits.eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent`),
with the constant identified by Lemma `lem:class` (`Incognita.P004.dInf_moment_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Real

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- [INC-P004, Corollary `cor:optimal`(b), lower bounds] Let `r ≥ 2` and `ν ∈ ℳ_r^α`. Every
learner uniformly fast convergent on `ℳ_r^α` has, for every suboptimal arm `i`,
`liminf_T E N_i(T) / log T ≥ 1 / 𝒦_inf(ν_i, m⋆; ℳ_r)`, and
`liminf_T R_T / log T ≥ ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`, in eventual form. Proof: [GMS19,
Theorem 1] on the unstructured class `ℳ_r^α`, and `𝒦_inf(ν_i, m⋆; ℳ_r) = 𝒦_inf(ν_i, m⋆)`
(Lemma `lem:class`). -/
theorem ufc_lower_bound {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : Incognita.StochasticBandits.IsUniformlyFastConvergent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}))
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}) :
    (∀ i, 0 < Bandits.gap ν i → ∀ c : ℝ,
      c < 1 / (LMLExplore.Bandits.dInf
        (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
        (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
    ∀ c : ℝ, c < ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i),
        Bandits.gap ν i / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  set M := semiBoundedMomentLaws r \ {Measure.dirac 1}
  set m := ⨆ a, ∫ x, id x ∂(ν a)
  have hM : ∀ Q ∈ M, IsProbabilityMeasure Q := fun Q hQ ↦ hQ.1.1.1
  -- the bound on the pulls of one arm, with the real constant `1 / 𝒦_inf(ν_i, m⋆; ℳ_r)`
  have hpull : ∀ i, ∀ c : ℝ, c < 1 / (LMLExplore.Bandits.dInf M (ν i) m).toReal →
      ∀ᶠ T : ℕ in atTop, c * log T ≤
        ∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
    intro i c hc
    rcases le_or_gt c 0 with hc0 | hc0
    · exact Eventually.of_forall fun T ↦ (mul_nonpos_of_nonpos_of_nonneg hc0
        (log_natCast_nonneg T)).trans (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    set d := LMLExplore.Bandits.dInf M (ν i) m
    have hdpos : 0 < d.toReal := by
      by_contra h
      rw [le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg, div_zero] at hc
      linarith
    have hdtop : d ≠ ∞ := fun h ↦ by simp [h] at hdpos
    refine eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent (M := fun _ ↦ M)
      hM halg (fun b _ ↦ hν b) ?_
    show ENNReal.ofReal c < d⁻¹
    rw [← ENNReal.ofReal_toReal hdtop, ← ENNReal.ofReal_inv_of_pos hdpos,
      ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hdpos), ← one_div]
    exact hc
  refine ⟨fun i _ c hc ↦ hpull i c hc, fun c hc ↦ ?_⟩
  rcases le_or_gt c 0 with hc0 | hc0
  · exact Eventually.of_forall fun T ↦ (mul_nonpos_of_nonpos_of_nonneg hc0
      (log_natCast_nonneg T)).trans (integral_nonneg fun _ ↦ regret_nonneg)
  -- the regret, from the pulls, with `𝒦_inf(ν_i, m⋆; ℳ_r) = 𝒦_inf(ν_i, m⋆)` (Lemma `lem:class`)
  have hdInf : ∀ a, LMLExplore.Bandits.dInf M (ν a) m =
      LMLExplore.Bandits.dInf semiBoundedLaws (ν a) m :=
    fun a ↦ dInf_moment_eq (by linarith) (hν a) m
  refine LMLExplore.Bandits.eventually_le_integral_regret_of_forall_eventually_le_integral_pullCount
    (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
    (.of_forall log_natCast_nonneg)
    (fun a ↦ ENNReal.ofReal (1 / (LMLExplore.Bandits.dInf semiBoundedLaws (ν a) m).toReal))
    (fun a _ c' hc' ↦ hpull a c' ?_) ?_
  · rw [hdInf]
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hc').1
  · have hS : ∑ a ∈ Finset.univ.filter (fun i ↦ 0 < gap ν i), ENNReal.ofReal (gap ν a) *
          ENNReal.ofReal (1 / (LMLExplore.Bandits.dInf semiBoundedLaws (ν a) m).toReal) =
        ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun i ↦ 0 < gap ν i),
          gap ν a / (LMLExplore.Bandits.dInf semiBoundedLaws (ν a) m).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg gap_nonneg ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← ENNReal.ofReal_mul gap_nonneg, mul_one_div]
    rw [hS, ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)]
    exact hc

end Incognita.P004
