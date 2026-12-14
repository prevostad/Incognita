/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Counterexample
public import Incognita.P004.Moments

/-! # P004, Corollary `cor:pareto`(a): Pareto lower tails and inconsistency of IMED

Proofs of the two frozen statements of [INC-P004, Corollary `cor:pareto`(a)]:

* `Incognita.P004.pareto_regret_power`: for `1 < q < 2` and `0 < ϖ < (q - 1)/(2q - 1)`, IMED on
  `(P_{q,ϖ}, δ_0)` has regret `R_T ≥ m ϖ 2^q e^(-q) T^(2 - q) / 64` for every large `T`;
* `Incognita.P004.imed_not_isConsistent`: for every `p ∈ (0, 1)`, IMED with any tie rule is not
  consistent on `𝒮_{1+p}` with two arms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits LMLExplore.Bandits
  Incognita.StochasticBandits

open scoped Topology

namespace Incognita.P004

/-- On two arms `{a₁, a₂}` with `ν a₂ = δ_0` and `0 ≤ m(ν a₁)`, the expected regret of any learner
is `m(ν a₁) * E N_{a₂}(T)`. -/
lemma integral_regret_two_arm_dirac_zero {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hm0 : 0 ≤ ∫ x, id x ∂(ν a₁)) (h2 : ν a₂ = Measure.dirac 0)
    (alg : Algorithm Unit α ℝ) (T : ℕ) :
    ∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)) =
      (∫ x, id x ∂(ν a₁)) *
        ∫ ω, (pullCount IT.action a₂ T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  have : Fintype α := Fintype.ofFinite α
  have : Nonempty α := ⟨a₁⟩
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hm2 : ∫ x, id x ∂(ν a₂) = 0 := by rw [h2, integral_dirac]; rfl
  have hbest : (⨆ a, ∫ x, id x ∂(ν a)) = ∫ x, id x ∂(ν a₁) := by
    refine le_antisymm (ciSup_le fun a ↦ ?_)
      (le_ciSup (f := fun a ↦ ∫ x, id x ∂(ν a)) (Set.finite_range _).bddAbove a₁)
    rcases hα a with rfl | rfl
    · exact le_rfl
    · rw [hm2]; exact hm0
  have hgap1 : gap ν a₁ = 0 := by rw [gap, hbest, sub_self]
  have hgap2 : gap ν a₂ = ∫ x, id x ∂(ν a₁) := by rw [gap, hbest, hm2, sub_zero]
  have huniv : (Finset.univ : Finset α) = {a₁, a₂} := by ext a; simp [hα a]
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount hseq.measurable_action, huniv,
    Finset.sum_pair h12, hgap1, hgap2, zero_mul, zero_add]

/-- [INC-P004, Corollary `cor:pareto`(a), the regret] For `1 < q < 2` and
`0 < ϖ < (q - 1)/(2q - 1)`, IMED with any tie rule on `(P_{q,ϖ}, δ_0)` satisfies
`R_T ≥ m ϖ 2^q e^(-q) T^(2 - q) / 64` for every large `T`. -/
theorem pareto_regret_power {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {q ϖ : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hϖ0 : 0 < ϖ)
    (hϖ1 : ϖ < (q - 1) / (2 * q - 1))
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ = Incognita.StochasticBandits.paretoLowerLaw q ϖ)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) * (T : ℝ) ^ (2 - q) / 64 ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  have : Fintype α := Fintype.ofFinite α
  have hlaw := pareto_law hq1 hϖ0 hϖ1
  have h1S : ν a₁ ∈ semiBoundedLaws := h1 ▸ hlaw.1
  have hm0 : 0 < ∫ x, id x ∂(ν a₁) := by rw [h1, hlaw.2.1]; exact hlaw.2.2.1
  have hm1 : ∫ x, id x ∂(ν a₁) < 1 := by rw [h1, hlaw.2.1]; exact hlaw.2.2.2.1
  have htail : ∀ y, (1 : ℝ) ≤ y → ϖ * y ^ (-q) ≤ (ν a₁).real (Set.Iic (-y)) := fun y hy ↦ by
    rw [h1, paretoLowerLaw_real_Iic_neg (by linarith) hϖ0.le hy]
  obtain ⟨T₀, hT₀⟩ := counter_power h12 hα h1S hm0 hm1 h2 hq1 hq2 hϖ0 zero_lt_one htail
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rw [integral_regret_two_arm_dirac_zero h12 hα hm0.le h2 alg T]
  have hpull := hT₀ alg halg T hT
  have heq : (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) * (T : ℝ) ^ (2 - q) / 64 =
      (∫ x, id x ∂(ν a₁)) * (ϖ * 2 ^ q / (64 * Real.exp q) * (T : ℝ) ^ (2 - q)) := by
    rw [Real.exp_neg]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpull hm0.le

/-- [INC-P004, Corollary `cor:pareto`(a), not consistent] For every `p ∈ (0, 1)`, IMED with any
tie rule is not consistent on `𝒮_{1+p}` with two arms. -/
theorem imed_not_isConsistent {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ¬ LMLExplore.Bandits.IsConsistent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Incognita.StochasticBandits.semiBoundedMomentLaws (1 + p)) := by
  have : Countable α := Finite.to_countable
  have : DiscreteMeasurableSpace α := inferInstance
  set q := (1 + p + 2) / 2
  have hq_gt : 1 + p < q := by simp only [q]; linarith
  have hq1 : 1 < q := by linarith
  have hq2 : q < 2 := by simp only [q]; linarith
  have h2q : 0 < 2 * q - 1 := by linarith
  set ϖ := (q - 1) / (2 * (2 * q - 1))
  have hϖ0 : 0 < ϖ := by simp only [ϖ]; positivity
  have hϖ1 : ϖ < (q - 1) / (2 * q - 1) := by
    simp only [ϖ]
    have hpos : 0 < (q - 1) / (2 * q - 1) := by positivity
    have hhalf : (q - 1) / (2 * (2 * q - 1)) = ((q - 1) / (2 * q - 1)) / 2 := by
      rw [div_div, mul_comm]
    linarith
  have hϖle : ϖ ≤ 1 := hϖ1.le.trans ((div_le_one h2q).2 (by linarith))
  have hlaw := pareto_law hq1 hϖ0 hϖ1
  let ν : Kernel α ℝ :=
    Kernel.ofFunOfCountable fun a ↦ if a = a₁ then paretoLowerLaw q ϖ else Measure.dirac 0
  have h1 : ν a₁ = paretoLowerLaw q ϖ := by simp [ν]
  have h2 : ν a₂ = Measure.dirac 0 := by simp [ν, h12.symm]
  have : IsMarkovKernel ν := ⟨fun a ↦ by
    rcases hα a with rfl | rfl
    · rw [h1]; exact isProbabilityMeasure_paretoLowerLaw (by linarith) hϖ0.le hϖle
    · rw [h2]; infer_instance⟩
  have hν_mem : ν ∈ productClass fun _ : α ↦ semiBoundedMomentLaws (1 + p) := fun a ↦ by
    rcases hα a with rfl | rfl
    · rw [h1]; exact ⟨hlaw.1, (hlaw.2.2.2.2 (1 + p)).2 hq_gt⟩
    · rw [h2]; exact dirac_mem_semiBoundedMomentLaws zero_le_one (1 + p)
  intro hcons
  have hlim := (isConsistent_def alg _).1 hcons ν hν_mem (2 - q) (by linarith)
  have hreg := pareto_regret_power h12 hα hq1 hq2 hϖ0 hϖ1 h1 h2 halg
  have hm0 : 0 < ∫ x, id x ∂(ν a₁) := by rw [h1, hlaw.2.1]; exact hlaw.2.2.1
  set c := (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) / 64
  have hcpos : 0 < c := by positivity
  have hev_ge : ∀ᶠ T : ℕ in atTop,
      c ≤ (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))) /
        (T : ℝ) ^ (2 - q) := by
    filter_upwards [hreg, eventually_ge_atTop 1] with T hT hT1
    have hTpos : 0 < (T : ℝ) ^ (2 - q) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < T by omega)) _
    rw [le_div_iff₀ hTpos]
    simpa only [c, show (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) / 64 * (T : ℝ) ^ (2 - q) =
      (∫ x, id x ∂(ν a₁)) * ϖ * 2 ^ q * Real.exp (-q) * (T : ℝ) ^ (2 - q) / 64 by ring] using hT
  have h0_ge : c ≤ 0 := ge_of_tendsto hlim hev_ge
  linarith

end Incognita.P004
