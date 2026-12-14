/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.CounterexampleSquare
public import Incognita.P004.Moments

/-! # P004, Corollary `cor:pareto`: Pareto lower tails and failure of IMED

Proofs of the three frozen statements of [INC-P004, Corollary `cor:pareto`(a)–(b)] on runs:

* `Incognita.P004.pareto_regret_power` (`cor:pareto`(a)): for `1 < q < 2` and
  `0 < ϖ < (q - 1)/(2q - 1)`, IMED on `(P_{q,ϖ}, δ_0)` has regret
  `R_T ≥ m ϖ 2^q e^(-q) T^(2 - q) / 64` for every large `T`;
* `Incognita.P004.imed_not_isConsistent` (`cor:pareto`(a)): for every `p ∈ (0, 1)`, IMED with any
  tie rule is not consistent on `𝒮_{1+p}` with two arms;
* `Incognita.P004.pareto_square` (`cor:pareto`(b)): for `q = 2` and `0 < ϖ < 1/3`, IMED on
  `(P_{2,ϖ}, δ_0)` misses the lower-bound constant by `ϖ / (4e)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits LMLExplore.Bandits
  Incognita.StochasticBandits

open scoped Topology ENNReal NNReal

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

/-- [INC-P004, Corollary `cor:pareto`(b)] For `q = 2` and `0 < ϖ < 1 / 3`, IMED with any tie rule
on `(P_{2,ϖ}, δ_0)` satisfies `liminf_T R_T / log T ≥ m (1 / log (1/(1 - m)) + ϖ/(4e))`. Moreover,
for every `𝒞 ⊆ 𝒮` containing `P_{2,ϖ}` and every probability law supported on `{0, 1}`,
`𝒦_inf(δ_0, m; 𝒞) = log (1/(1 - m))` and
`liminf_T E N_2(T) / log T ≥ 1 / 𝒦_inf(δ_0, m; 𝒞) + ϖ/(4e)`. -/
theorem pareto_square {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {ϖ : ℝ} (hϖ0 : 0 < ϖ) (hϖ1 : ϖ < 1 / 3)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ = Incognita.StochasticBandits.paretoLowerLaw 2 ϖ)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    (∀ c : ℝ, c < (∫ x, id x ∂(ν a₁)) *
        (1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) + ϖ / (4 * Real.exp 1)) →
      ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
    ∀ C : Set (MeasureTheory.Measure ℝ), C ⊆ Incognita.StochasticBandits.semiBoundedLaws →
      Incognita.StochasticBandits.paretoLowerLaw 2 ϖ ∈ C →
      (∀ Q : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure Q →
        Q ({0, 1} : Set ℝ)ᶜ = 0 → Q ∈ C) →
      LMLExplore.Bandits.dInf C (MeasureTheory.Measure.dirac 0) (∫ x, id x ∂(ν a₁)) =
          ENNReal.ofReal (Real.log (1 / (1 - ∫ x, id x ∂(ν a₁)))) ∧
        ∀ c : ℝ, c < 1 / (LMLExplore.Bandits.dInf C (MeasureTheory.Measure.dirac 0)
            (∫ x, id x ∂(ν a₁))).toReal + ϖ / (4 * Real.exp 1) →
          ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
            ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  have hlaw := pareto_law (q := 2) one_lt_two hϖ0 (by norm_num; linarith)
  have h1S : ν a₁ ∈ semiBoundedLaws := h1 ▸ hlaw.1
  set m := ∫ x, id x ∂(ν a₁)
  have hm0 : 0 < m := by simp only [m, h1, hlaw.2.1]; exact hlaw.2.2.1
  have hm1 : m < 1 := by simp only [m, h1, hlaw.2.1]; exact hlaw.2.2.2.1
  have htail : ∀ y, (1 : ℝ) ≤ y →
      ϖ * y ^ (-2 : ℝ) ≤ (ν a₁).real (Set.Iic (-y)) ∧
        (ν a₁).real (Set.Iic (-y)) ≤ ϖ * y ^ (-2 : ℝ) := fun y hy ↦ by
    rw [h1, paretoLowerLaw_real_Iic_neg (by norm_num) hϖ0.le hy]
    exact ⟨le_rfl, le_rfl⟩
  have hcs := (counter_square h12 hα h1S hm0 hm1 h2 hϖ0 le_rfl zero_lt_one htail).2 alg halg
  refine ⟨fun c hc ↦ ?_, fun C hCsub _ hC01 ↦ ?_⟩
  · have hc' : c / m < 1 / Real.log (1 / (1 - m)) + ϖ / (4 * Real.exp 1) := by
      rw [div_lt_iff₀ hm0]; linarith
    filter_upwards [hcs (c / m) hc'] with T hT
    rw [integral_regret_two_arm_dirac_zero h12 hα hm0.le h2 alg T]
    have hmul := mul_le_mul_of_nonneg_left hT hm0.le
    refine le_trans ?_ hmul
    rw [show m * (c / m * Real.log T) = c * Real.log T by field_simp]
  · have hdInf : dInf C (Measure.dirac 0) m = ENNReal.ofReal (Real.log (1 / (1 - m))) := by
      refine le_antisymm ?_
        ((dInf_semiBoundedLaws_dirac_zero hm0.le hm1).symm.le.trans (dInf_anti hCsub))
      have hbound : ∀ u ∈ Set.Ioo m 1,
          dInf C (Measure.dirac 0) m ≤ ENNReal.ofReal (Real.log (1 / (1 - u))) := fun u hu ↦ by
        set v : ℝ≥0 := ⟨u, hm0.le.trans hu.1.le⟩
        have hv1 : v < 1 := NNReal.coe_lt_coe.1 hu.2
        set Q : Measure ℝ := (1 - v) • Measure.dirac 0 + v • Measure.dirac 1
        have hQprob : IsProbabilityMeasure Q := by
          constructor
          simp only [Q, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
            Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.smul_def,
            ← ENNReal.coe_add, tsub_add_cancel_of_le hv1.le, ENNReal.coe_one]
        have hQsupp : Q ({0, 1} : Set ℝ)ᶜ = 0 := by
          have h0 : (0 : ℝ) ∉ ({0, 1} : Set ℝ)ᶜ := by simp
          have h1' : (1 : ℝ) ∉ ({0, 1} : Set ℝ)ᶜ := by simp
          simp [Q, h0, h1']
        have hQmem : Q ∈ C := hC01 Q hQprob hQsupp
        have hQmean : m < ∫ x, id x ∂Q := by
          have hI0 : Integrable id ((1 - v) • Measure.dirac (0 : ℝ)) :=
            (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
          have hI1 : Integrable id (v • Measure.dirac (1 : ℝ)) :=
            (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
          rw [integral_add_measure hI0 hI1, integral_smul_nnreal_measure,
            integral_smul_nnreal_measure, integral_dirac, integral_dirac]
          simp only [id_eq, NNReal.smul_def, smul_eq_mul, mul_zero, mul_one, zero_add]
          exact hu.1
        calc dInf C (Measure.dirac 0) m ≤ InformationTheory.klDiv (Measure.dirac 0) Q :=
              dInf_le hQmem hQmean
          _ ≤ ENNReal.ofReal (-Real.log ((1 - v : ℝ≥0) : ℝ)) :=
              Incognita.klDiv_le_ofReal_neg_log_smul_add_smul _ hv1
          _ = ENNReal.ofReal (Real.log (1 / (1 - u))) := by
              rw [NNReal.coe_sub hv1.le, one_div, Real.log_inv]; rfl
      have hcont_inv : ContinuousAt (fun x : ℝ ↦ 1 / (1 - x)) m :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
      have hlim : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (Real.log (1 / (1 - u)))) (𝓝[>] m)
          (𝓝 (ENNReal.ofReal (Real.log (1 / (1 - m))))) :=
        (ENNReal.continuous_ofReal.continuousAt.comp
          (hcont_inv.log (one_div_pos.2 (by linarith)).ne')).tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hm1) hbound)
    refine ⟨hdInf, fun c hc ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log (1 / (1 - m)) :=
      Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    rw [hdInf, ENNReal.toReal_ofReal hlog_nn] at hc
    exact hcs c hc

end Incognita.P004
