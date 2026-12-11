/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInfClass
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.SemiBounded
public import Incognita.StochasticBandits.UCB

/-! # P004, Corollary `cor:optimal`(b): the lower bounds on `ℳ_r`

The first claim of the frozen statement `Incognita.Statements.P004.ufc_lower_bound`, in its form:
a learner uniformly fast convergent on `ℳ_r^α` has, at every instance of `ℳ_r^α` and every arm
`i`, `liminf_T E N_i(T) / log T ≥ 1 / 𝒦_inf(ν_i, m⋆; ℳ_r)` [INC-P004, Corollary `cor:optimal`(b);
GMS19, Theorem 1], from LMLExplore's Lai–Robbins bound
`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent`: with finitely many
arms, a uniformly fast convergent learner is consistent
(`Incognita.StochasticBandits.IsUniformlyFastConvergent.isConsistent`).

The second claim (the regret, with `𝒦_inf(ν_i, m⋆) = 𝒦_inf(ν_i, m⋆; 𝒮)`) is LMLExplore's
`LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent` on `ℳ_r^α`, whose
constant is identified by Lemma `lem:class` (`Incognita.P004.kinf_moment_class`); both claims
together are the frozen statement, proved as `Incognita.P004.ufc_lower_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits

namespace Incognita.P004

/-- [INC-P004, Corollary `cor:optimal`(b), the lower bound on the counts; GMS19, Theorem 1] Let
`ν ∈ ℳ_r^α` and `alg` a learner uniformly fast convergent on `ℳ_r^α`. For every arm `i` and every
real `c < 1 / 𝒦_inf(ν_i, m⋆; ℳ_r)` (through `ENNReal.toReal`), eventually
`c log T ≤ E N_i(T)`. The real `r` is arbitrary and the arm `i` need not be suboptimal (when the
divergence is `0` or `∞`, `c < 0` and the claim is trivial). This is the first claim of the
frozen statement `Incognita.Statements.P004.ufc_lower_bound`. -/
theorem ufc_lower_bound_pullCount {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {r : ℝ} {alg : Learning.Algorithm Unit α ℝ}
    (halg : Incognita.StochasticBandits.IsUniformlyFastConvergent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}))
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    (i : α) {c : ℝ}
    (hc : c < 1 / (LMLExplore.Bandits.dInf
        (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
        (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal) :
    ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
      ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  set d := LMLExplore.Bandits.dInf
    (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    (ν i) (⨆ a, ∫ x, id x ∂(ν a))
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards with T
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 (Real.log_natCast_nonneg T)).trans
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have hd : 0 < d.toReal := one_div_pos.1 (hc0.trans hc)
  refine LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent
    (M := fun _ ↦ Incognita.StochasticBandits.semiBoundedMomentLaws r \
      {MeasureTheory.Measure.dirac 1}) (fun Q hQ ↦ hQ.1.1.1) halg.isConsistent (fun b _ ↦ hν b) ?_
  change ENNReal.ofReal c < d⁻¹
  rw [← ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hd).2.ne,
    ← ENNReal.ofReal_inv_of_pos hd, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hd)]
  rwa [one_div] at hc

/-- [INC-P004, Corollary `cor:optimal`(b), lower bounds; GMS19, Theorem 1] Let `r ≥ 2` and
`ν ∈ ℳ_r^α`. Every learner uniformly fast convergent on `ℳ_r` has, for every suboptimal arm `i`,
`liminf_T E N_i(T) / log T ≥ 1 / 𝒦_inf(ν_i, m⋆; ℳ_r)` (`ufc_lower_bound_pullCount`), and
`liminf_T R_T / log T ≥ ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`: LMLExplore's Lai–Robbins regret
bound over `ℳ_r^α`, with `𝒦_inf(ν_i, m⋆; ℳ_r) = 𝒦_inf(ν_i, m⋆)` (Lemma `lem:class`,
`kinf_moment_class`, at the level `m⋆ < 1` of `best_mean_lt_one`). A divergence `0` or `∞` only
makes the real sum smaller than the sum in `ℝ≥0∞` of LMLExplore's bound. -/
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
  refine ⟨fun i _ c hc ↦ ufc_lower_bound_pullCount halg hν i hc, fun c hc ↦ ?_⟩
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards with T
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 (Real.log_natCast_nonneg T)).trans
      (integral_nonneg fun _ ↦ regret_nonneg)
  refine LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent
    (M := fun _ ↦ Incognita.StochasticBandits.semiBoundedMomentLaws r \
      {MeasureTheory.Measure.dirac 1}) (fun _ Q hQ ↦ hQ.1.1.1) halg.isConsistent hν ?_
  set m := ⨆ a, ∫ x, id x ∂(ν a)
  have hm : m < 1 := best_mean_lt_one hr hν
  calc ENNReal.ofReal c
      < ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i),
          Bandits.gap ν i /
            (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i) m).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)).2 hc
    _ = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i), ENNReal.ofReal
          (Bandits.gap ν i /
            (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i) m).toReal) :=
        ENNReal.ofReal_sum_of_nonneg fun i hi ↦
          div_nonneg (Finset.mem_filter.1 hi).2.le ENNReal.toReal_nonneg
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [kinf_moment_class (by linarith) (hν i) hm]
        set d := LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i) m
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := d)) with hd | hd
        · rw [← hd, div_zero, ENNReal.ofReal_zero]
          exact bot_le
        rw [ENNReal.ofReal_div_of_pos hd,
          ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hd).2.ne]

end Incognita.P004
