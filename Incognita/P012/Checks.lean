/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.FEML
public import LMLExplore.SequentialLearning.HistoryDensity
public import Statlib.Divergence.Renyi.Basic
public import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.IntegralRPowRNDeriv
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-! # P012: checks of the definitions

The checks of AGENTS.md §6.4 (witness, known case, exclusion) of the definitions of
`Incognita/BatchedBandits/StructuredClass.lean` and `Incognita/BatchedBandits/BernoulliClasses.lean`
[INC-P012, Section 2 and Definitions `def:two`, `def:bernoulli`, `def:unimodal`, `def:lipschitz`,
`def:regular`]. Most use the two-armed instances `twoArmInstance q = (Ber(1/2), Ber(q))` of the
class `Θ_p = {twoArmInstance 0, twoArmInstance p}` of Definition `def:two`. The Chernoff
coefficient is related to Statlib's Rényi divergence `renyiDiv` (`chernoffCoeff_eq_mul_renyiDiv`,
`chernoffCoeff_eq_mul_renyiDiv_one_sub`) and to Tau Ceti's Hellinger affinity
(`chernoffCoeff_half`), and the likelihood of `FEML` to LMLExplore's `histLikelihoodRatio`
(`likelihood_eq_histLikelihoodRatio`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P012

/-! ### The two-armed instances -/

/-- The parameter `1/2` as an element of `[0, 1]`. -/
noncomputable abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

lemma meanVec_twoArmInstance (q : I) (b : Bool) :
    meanVec (twoArmInstance q) b = if b then 1 / 2 else (q : ℝ) := by
  cases b <;> simp [meanVec, twoArmInstance]

lemma iSup_meanVec_twoArmInstance (q : I) :
    (⨆ b, (twoArmInstance q b)[id]) = max (1 / 2) (q : ℝ) := by
  rw [StochasticBandits.iSup_bool_real (fun b ↦ (twoArmInstance q b)[id])]
  have h1 := meanVec_twoArmInstance q true
  have h2 := meanVec_twoArmInstance q false
  simp only [meanVec, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  rw [h1, h2]

lemma gap_twoArmInstance (q : I) (b : Bool) :
    gap (twoArmInstance q) b = max (1 / 2) (q : ℝ) - if b then 1 / 2 else (q : ℝ) := by
  rw [gap, iSup_meanVec_twoArmInstance, ← meanVec_twoArmInstance]
  rfl

lemma twoArmInstance_mem_unitBandits {q : I} (hq : (q : ℝ) < 1) :
    twoArmInstance q ∈ unitBandits Bool :=
  bernoulliBandit_mem_unitBandits_of_lt_one _ fun b ↦ by cases b <;> simp [hq]; norm_num

/-- For `q < 1/2`, the arm `true` (mean `1/2`) is the unique optimal arm. -/
lemma gap_pos_of_lt_half {q : I} (hq : (q : ℝ) < 1 / 2) :
    ∀ b ≠ true, 0 < gap (twoArmInstance q) b := by
  intro b hb
  cases b
  · rw [gap_twoArmInstance, max_eq_left hq.le]
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · exact absurd rfl hb

/-- For `q > 1/2`, the arm `false` (mean `q`) is the unique optimal arm. -/
lemma gap_pos_of_half_lt {q : I} (hq : 1 / 2 < (q : ℝ)) :
    ∀ b ≠ false, 0 < gap (twoArmInstance q) b := by
  intro b hb
  cases b
  · exact absurd rfl hb
  · rw [gap_twoArmInstance, max_eq_right hq.le]
    simp only [ite_true]
    linarith

lemma bestArm_of_lt_half {q : I} (hq : (q : ℝ) < 1 / 2) : bestArm (twoArmInstance q) = true :=
  bestArm_eq_of_forall_gap_pos (gap_pos_of_lt_half hq)

lemma bestArm_of_half_lt {q : I} (hq : 1 / 2 < (q : ℝ)) : bestArm (twoArmInstance q) = false :=
  bestArm_eq_of_forall_gap_pos (gap_pos_of_half_lt hq)

lemma twoArmInstance_true (q q' : I) : twoArmInstance q true = twoArmInstance q' true := by
  simp [twoArmInstance]

/-! ### `IsStructuredClass` -/

/-- **Witness** for `IsStructuredClass` [INC-P012, Corollary `cor:two`, first claim]: the
two-instance class `Θ_p = {θ°, θ^p}`, `p ∈ (1/2, 1)`, satisfies Assumption `ass:class`. -/
lemma isStructuredClass_twoInstance {p : I} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsStructuredClass {twoArmInstance 0, twoArmInstance p} := by
  refine ⟨?_, ?_⟩
  · rintro θ (rfl | rfl)
    · exact twoArmInstance_mem_unitBandits (by simp)
    · exact twoArmInstance_mem_unitBandits hp1
  · rintro θ (rfl | rfl)
    · exact ⟨true, gap_pos_of_lt_half (by simp)⟩
    · exact ⟨false, gap_pos_of_half_lt hp⟩

/-- **Exclusion** for `IsStructuredClass`: the instance `(Ber(1/2), Ber(1/2))` has two optimal arms,
so the class it forms alone does not satisfy Assumption `ass:class`. -/
lemma not_isStructuredClass_twoArmInstance_half :
    ¬ IsStructuredClass {twoArmInstance half} := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha⟩ := h _ rfl
  have h0 (b : Bool) : gap (twoArmInstance half) b = 0 := by
    rw [gap_twoArmInstance]; cases b <;> simp
  exact (ha (!a) (by cases a <;> simp)).ne' (h0 _)

/-! ### `confusing` and `structuredConstant` -/

/-- **Witness** for `confusing`: on `Θ_p`, the instance `θ^p` is confusing for `θ°`: it gives the
optimal arm `true` of `θ°` the same law `Ber(1/2)`, and its optimal arm is `false`. -/
lemma twoArmInstance_mem_confusing {p : I} (hp : 1 / 2 < (p : ℝ)) :
    twoArmInstance p ∈
      confusing {twoArmInstance 0, twoArmInstance p} (twoArmInstance 0) := by
  have h0 : ((0 : I) : ℝ) < 1 / 2 := by simp
  refine ⟨⟨Or.inr rfl, by rw [bestArm_of_lt_half h0]; exact twoArmInstance_true _ _⟩, ?_⟩
  intro a ha
  cases a
  · exact absurd ha (gap_pos_of_lt_half h0 false (by simp)).ne'
  · exact gap_pos_of_half_lt hp true (by simp)

/-- **Exclusion** for `confusing`: an instance is never confusing for itself. -/
lemma not_mem_confusing_self {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]
    (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : θ ∉ confusing Θ θ :=
  StochasticBandits.not_mem_alt_self

/-- **Witness** for `structuredConstant`: without confusing instances, `C(θ) = 0`. -/
lemma structuredConstant_eq_zero_of_confusing_eq_empty {α : Type*} [MeasurableSpace α]
    [Fintype α] [Nonempty α] {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ}
    (h : confusing Θ θ = ∅) : structuredConstant Θ θ = 0 :=
  StochasticBandits.gravesLai_eq_zero_of_alt_eq_empty h

/-- **Known case** for `structuredConstant` (the Lai–Robbins constraint): a confusing instance that
differs from `θ` only at the arm `b` gives `C(θ) ≥ Δ_b(θ) / KL(θ_b, λ_b)`. -/
lemma div_klDiv_le_structuredConstant {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]
    {Θ : Set (Kernel α ℝ)} {θ l : Kernel α ℝ} [IsFiniteKernel θ] (hl : l ∈ confusing Θ θ) {b : α}
    (hb : ∀ a ≠ b, l a = θ a) :
    ENNReal.ofReal (gap θ b) / klDiv (θ b) (l b) ≤ structuredConstant Θ θ :=
  StochasticBandits.div_klDiv_le_gravesLai hl hb

/-- **Exclusion** for `structuredConstant`: the constant is not identically `0`; on `Θ_p`,
`C(θ°) ≥ Δ_2(θ°) / KL(Ber(0), Ber(p)) = 1 / (2 log (1/(1-p))) > 0`. -/
lemma structuredConstant_twoInstance_ne_zero {p : I} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    structuredConstant {twoArmInstance 0, twoArmInstance p} (twoArmInstance 0) ≠ 0 := by
  have h := div_klDiv_le_structuredConstant (twoArmInstance_mem_confusing hp) (b := false)
    (fun a ha ↦ by
      cases a with
      | false => exact absurd rfl ha
      | true => exact twoArmInstance_true _ _)
  have hkl : klDiv (twoArmInstance 0 false) (twoArmInstance p false) ≠ ∞ := by
    simp only [twoArmInstance, LMLExplore.Bandits.bernoulliBandit_apply, Bool.false_eq_true,
      ite_false]
    rw [LMLExplore.klDiv_bernoulliMeasure one_ne_zero, Set.Icc.coe_zero,
      LMLExplore.klBer_zero_left hp1]
    exact ENNReal.ofReal_ne_top
  have hgap : gap (twoArmInstance 0) false = 1 / 2 := by
    rw [gap_twoArmInstance]; simp
  rw [hgap] at h
  refine (lt_of_lt_of_le ?_ h).ne'
  exact ENNReal.div_pos (by simp) hkl

/-! ### `boundaryAlternatives`, `boundaryConstant`, `twoLevelConstant` -/

section Boundary

variable {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]

/-- **Exclusion** for `boundaryAlternatives`: a class with a single instance has no alternative at
the boundary (condition (b) needs an instance of the class with another optimal arm). -/
lemma boundaryAlternatives_singleton (θ : Kernel α ℝ) : boundaryAlternatives {θ} θ = ∅ := by
  ext l0
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, -, h⟩
  obtain ⟨lm, -, lp, hlp, -, -, -, hne, -⟩ := h 1 one_pos
  rw [Set.mem_singleton_iff] at hlp
  exact hne (by rw [hlp])

/-- **Witness** for `boundaryConstant`: without alternatives at the boundary, the zero weight is
feasible and `C_∂(θ) = 0`. -/
lemma boundaryConstant_eq_zero_of_eq_empty {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ}
    (h : boundaryAlternatives Θ θ = ∅) : boundaryConstant Θ θ = 0 := by
  refine le_antisymm ?_ zero_le
  calc boundaryConstant Θ θ ≤ ∑ b, ((0 : α → ℝ≥0) b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) :=
        iInf₂_le (0 : α → ℝ≥0) (by simp [h])
    _ = 0 := by simp

/-- **Witness** for `twoLevelConstant`: without confusing instances and without alternatives at the
boundary, the zero weight is feasible and `C_x(θ) = 0`. -/
lemma twoLevelConstant_eq_zero_of_eq_empty {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ} (x : ℝ)
    (h : confusing Θ θ = ∅) (h' : boundaryAlternatives Θ θ = ∅) : twoLevelConstant Θ x θ = 0 := by
  refine le_antisymm ?_ zero_le
  calc twoLevelConstant Θ x θ ≤ ∑ b, ((0 : α → ℝ≥0) b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) :=
        iInf₂_le (0 : α → ℝ≥0) (by simp [h, h'])
    _ = 0 := by simp

end Boundary

/-! ### `chernoffCoeff` -/

/-- **Known case** for `chernoffCoeff`: `Ch_s(P, P) = 0` for a probability measure `P` and every
`s` (the density of `P` with respect to `P + P` is `1/2`, and `∫ (1/2)^{1-s} (1/2)^s d(2P) = 1`). -/
lemma chernoffCoeff_self {𝓧 : Type*} [MeasurableSpace 𝓧] (s : ℝ) (P : Measure 𝓧)
    [IsProbabilityMeasure P] : chernoffCoeff s P P = 0 := by
  have h2 : P + P = (2 : ℝ≥0∞) • P := (two_smul ℝ≥0∞ P).symm
  have hd : P.rnDeriv (P + P) =ᵐ[P + P] fun _ ↦ 2⁻¹ := by
    rw [h2, Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq two_ne_zero]
    filter_upwards [Measure.rnDeriv_smul_right_of_ne_top' P P (r := 2) two_ne_zero
      ENNReal.ofNat_ne_top, Measure.rnDeriv_self P] with y hy1 hy3
    rw [hy1, Pi.smul_apply, hy3, smul_eq_mul, mul_one]
  have hS : {y | 0 < P.rnDeriv (P + P) y ∧ 0 < P.rnDeriv (P + P) y} =ᵐ[P + P]
      (Set.univ : Set 𝓧) := by
    filter_upwards [hd] with y hy
    simp [hy]
  have hI : ∫⁻ y in {y | 0 < P.rnDeriv (P + P) y ∧ 0 < P.rnDeriv (P + P) y},
      P.rnDeriv (P + P) y ^ (1 - s) * P.rnDeriv (P + P) y ^ s ∂(P + P) = 1 := by
    rw [setLIntegral_congr hS, Measure.restrict_univ,
      lintegral_congr_ae (g := fun _ ↦ (2⁻¹ : ℝ≥0∞)) ?_, lintegral_const, h2]
    · simp [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · filter_upwards [hd] with y hy
      rw [hy, ← ENNReal.rpow_add _ _ (by simp) (by simp)]
      simp
  simp only [chernoffCoeff, hI]
  simp

section Chernoff

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The Chernoff coefficient is symmetric: `Ch_s(P, Q) = Ch_{1-s}(Q, P)`. -/
lemma chernoffCoeff_comm (s : ℝ) (P Q : Measure 𝓧) :
    chernoffCoeff s P Q = chernoffCoeff (1 - s) Q P := by
  simp only [chernoffCoeff, add_comm Q P, sub_sub_cancel, and_comm (a := 0 < Q.rnDeriv _ _),
    mul_comm (Q.rnDeriv _ _ ^ s)]

/-- `-log J = c R` in `[0, ∞]` when `J = exp (-c R)`, with `-log 0 = ∞`. -/
private lemma ite_neg_log_eq {J R : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hJ : J = EReal.exp (-((c : EReal) * R))) :
    (if J = 0 then ∞ else ENNReal.ofReal (-Real.log J.toReal)) = ENNReal.ofReal c * R := by
  rcases eq_or_ne R ∞ with rfl | hR
  · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (by exact_mod_cast hc), EReal.neg_top,
      EReal.exp_bot] at hJ
    rw [ite_eq_left hJ, ENNReal.mul_top (by simpa using hc)]
  · rw [← EReal.coe_ennreal_toReal hR, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe] at hJ
    rw [hJ, ite_eq_right (by simp [Real.exp_pos]), ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_exp, neg_neg, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hR]

omit [MeasurableSpace 𝓧] in
/-- For `s ∈ (0, 1)`, `p ^ (1 - s) * q ^ s` vanishes where `p = 0` or `q = 0`. -/
private lemma support_rpow_mul_rpow_subset {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (p q : 𝓧 → ℝ≥0∞) :
    (fun y ↦ p y ^ (1 - s) * q y ^ s).support ⊆ {y | 0 < p y ∧ 0 < q y} := by
  intro y hy
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, ENNReal.rpow_eq_zero_iff,
    not_and, not_lt] at hy
  exact ⟨pos_iff_ne_zero.2 fun h ↦ by linarith [hy.1.1 h],
    pos_iff_ne_zero.2 fun h ↦ by linarith [hy.2.1 h]⟩

/-- **Known case** for `chernoffCoeff` (link with Statlib's Rényi divergence): for probability
measures and `s ∈ [0, 1)`, `Ch_s(P, Q) = (1 - s) R_s(Q, P)`. At `s = 0` both sides are
`-log P(∂Q/∂P > 0)`. -/
lemma chernoffCoeff_eq_mul_renyiDiv (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    chernoffCoeff s P Q = ENNReal.ofReal (1 - s) * renyiDiv s Q P := by
  set ν := P + Q
  have hP : P ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right Q
  suffices hI : ∫⁻ y in {y | 0 < P.rnDeriv ν y ∧ 0 < Q.rnDeriv ν y},
      P.rnDeriv ν y ^ (1 - s) * Q.rnDeriv ν y ^ s ∂ν =
        EReal.exp (-(((1 - s : ℝ) : EReal) * renyiDiv s Q P)) by
    simp only [chernoffCoeff]
    exact ite_neg_log_eq (by linarith) hI
  rcases hs0.eq_or_lt with rfl | hs0
  · -- `s = 0`: the integral is `P({q > 0}) = P({∂Q/∂P > 0})`
    simp only [sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one, EReal.coe_one, one_mul,
      renyiDiv_zero, measure_univ, div_one]
    rw [Measure.setLIntegral_rnDeriv hP, EReal.coe_toENNReal, neg_neg, ENNReal.exp_log]
    · refine measure_congr ?_
      filter_upwards [Measure.rnDeriv_pos hP, hP.ae_le (Measure.rnDeriv_lt_top P ν),
        Measure.rnDeriv_eq_div (Measure.AbsolutelyContinuous.rfl.add_right' P) hP] with y hp hpt hd
      rw [hd, ENNReal.div_pos_iff]
      exact ⟨fun h ↦ ⟨h.2.ne', hpt.ne⟩, fun h ↦ ⟨hp, pos_iff_ne_zero.2 h.1⟩⟩
    · rw [EReal.neg_nonneg, ENNReal.log_le_zero_iff]
      exact prob_le_one
  · -- `s ∈ (0, 1)`: the integrand vanishes outside the set, and Statlib computes the integral
    rw [setLIntegral_eq_of_support_subset (support_rpow_mul_rpow_subset hs0 hs1 _ _),
      show ν = Q + P from add_comm P Q]
    simp_rw [mul_comm (P.rnDeriv _ _ ^ (1 - s))]
    rw [lintegral_rpow_rnDeriv_add_mul_rpow_rnDeriv_add hs0.le hs1,
      lintegral_rpow_rnDeriv_eq_mul_exp_renyiDiv hs0 hs1]
    simp

/-- **Known case** for `chernoffCoeff` (link with Statlib's Rényi divergence, from the other
side): for probability measures and `s ∈ (0, 1]`, `Ch_s(P, Q) = s R_{1-s}(P, Q)`. -/
lemma chernoffCoeff_eq_mul_renyiDiv_one_sub (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    chernoffCoeff s P Q = ENNReal.ofReal s * renyiDiv (1 - s) P Q := by
  rw [chernoffCoeff_comm, chernoffCoeff_eq_mul_renyiDiv Q P (by linarith) (by linarith),
    sub_sub_cancel]

/-- **Known case** for `chernoffCoeff` (link with Tau Ceti's Hellinger affinity): for probability
measures, `Ch_{1/2}(P, Q) = -log ∫ √(p q) d(P + Q)` is the Bhattacharyya distance, `-log` of
`TauCeti.hellingerAffinity P Q` (with `-log 0 = ∞`). -/
lemma chernoffCoeff_half (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    chernoffCoeff (1 / 2) P Q = if TauCeti.hellingerAffinity P Q = 0 then ∞
      else ENNReal.ofReal (-Real.log (TauCeti.hellingerAffinity P Q)) := by
  have hI : ∫⁻ y in {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y},
      P.rnDeriv (P + Q) y ^ (1 - 1 / 2 : ℝ) * Q.rnDeriv (P + Q) y ^ (1 / 2 : ℝ) ∂(P + Q) =
        ENNReal.ofReal (TauCeti.hellingerAffinity P Q) := by
    rw [setLIntegral_eq_of_support_subset
        (support_rpow_mul_rpow_subset (by norm_num) (by norm_num) _ _),
      TauCeti.hellingerAffinity_def,
      ofReal_integral_eq_lintegral_ofReal (Measure.integrable_sqrt_toReal_rnDeriv_mul P Q _)
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P (P + Q), Measure.rnDeriv_lt_top Q (P + Q)]
      with y hp hq
    rw [Real.sqrt_eq_rpow, ← ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hp.ne hq.ne)),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    norm_num
  have h0 := TauCeti.hellingerAffinity_nonneg P Q
  have h0' : TauCeti.hellingerAffinity P Q ≤ 0 ↔ TauCeti.hellingerAffinity P Q = 0 :=
    ⟨fun h ↦ le_antisymm h h0, fun h ↦ h.le⟩
  simp only [chernoffCoeff]
  rw [hI]
  simp only [ENNReal.ofReal_eq_zero, h0', ENNReal.toReal_ofReal h0]

end Chernoff

/-! ### `IsCovering` -/

/-- **Witness** for `IsCovering`: every allocation covers a class whose instances all have the same
optimal arm (there is no pair to cover), for example a single instance. -/
lemma isCovering_singleton {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]
    (θ : Kernel α ℝ) (w : α → ℝ≥0) : IsCovering {θ} w := by
  rintro θ₁ rfl l rfl h
  exact absurd rfl h

/-- **Exclusion** for `IsCovering`: the zero allocation does not cover `Θ_p`, whose two instances
have different optimal arms. -/
lemma not_isCovering_zero_twoInstance {p : I} (hp : 1 / 2 < (p : ℝ)) :
    ¬ IsCovering {twoArmInstance 0, twoArmInstance p} 0 := by
  intro h
  have h0 : ((0 : I) : ℝ) < 1 / 2 := by simp
  obtain ⟨s, -, hs⟩ := h _ (Or.inl rfl) _ (Or.inr rfl)
    (by rw [bestArm_of_lt_half h0, bestArm_of_half_lt hp]; simp)
  simp at hs

/-! ### `allocationCost` -/

/-- **Known case** for `allocationCost`: at `θ° = (Ber(1/2), Ber(0))` the optimal arm `true` costs
nothing and the arm `false` has gap `1/2`, so `c_w(θ°) = w_false / 2`. -/
lemma allocationCost_twoArmInstance_zero (w : Bool → ℝ≥0) :
    allocationCost w (twoArmInstance 0) = (w false : ℝ) / 2 := by
  simp [allocationCost, gap_twoArmInstance, div_eq_mul_inv]

/-! ### `batchEndConstant` -/

/-- **Known case** for `batchEndConstant`: `κ(θ)` is at most the batch-end constant of every learner
batched on the grid and consistent at its batch ends on the class. -/
lemma batchEndConstant_le {α : Type*} [MeasurableSpace α] [Fintype α] [DecidableEq α] {K : ℕ}
    {Θ : Set (Kernel α ℝ)} {g : Grid K} {θ : Kernel α ℝ} [IsMarkovKernel θ]
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) (hc : IsConsistentAtBatchEnds alg g Θ) :
    batchEndConstant Θ g θ ≤ limsup (fun ℓ ↦ ENNReal.ofReal ((∑ b, gap θ b *
      ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
        Real.log (g.t ℓ))) atTop :=
  iInf₂_le (f := fun alg (_ : IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ) ↦
    limsup (fun ℓ ↦ ENNReal.ofReal ((∑ b, gap θ b *
      ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
        Real.log (g.t ℓ))) atTop) alg ⟨hb, hc⟩

/-! ### Bernoulli classes -/

/-- **Witness** for `bernoulliClass`: `(Ber(1/2), Ber(q))` with `0 < q < 1/2` is in `Θ_B`. -/
lemma twoArmInstance_mem_bernoulliClass {q : I} (hq0 : 0 < (q : ℝ)) (hq : (q : ℝ) < 1 / 2) :
    twoArmInstance q ∈ bernoulliClass Bool := by
  refine ⟨_, fun b ↦ ?_, ⟨true, fun b hb ↦ ?_⟩, rfl⟩
  · cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨hq0, by linarith⟩
    · norm_num
  · cases b
    · simpa using hq
    · exact absurd rfl hb

/-- **Exclusion** for `bernoulliClass`: `θ° = (Ber(1/2), Ber(0))`, whose mean `0` is not in
`(0, 1)`, is not in `Θ_B`; so `Θ_p ⊄ Θ_B`. -/
lemma twoArmInstance_zero_not_mem_bernoulliClass : twoArmInstance 0 ∉ bernoulliClass Bool := by
  rintro ⟨p, hp, -, hθ⟩
  have h := congrArg (fun θ : Kernel Bool ℝ ↦ (θ false)[id]) hθ
  simp only [twoArmInstance, LMLExplore.Bandits.integral_id_bernoulliBandit] at h
  have := (hp false).1
  simp only [Bool.false_eq_true, ite_false, Set.Icc.coe_zero] at h
  linarith

/-- **Witness** for `linearClass`: `(Ber(1/2), Ber(q))`, `0 < q < 1/2`, is a linear Bernoulli
instance for the canonical features of `ℝ²` (arm `true` ↦ `e₀`, arm `false` ↦ `e₁`) and the
parameter `β = (1/2, q)` (here `D = ℝ²`). -/
lemma twoArmInstance_mem_linearClass {q : I} (hq0 : 0 < (q : ℝ)) (hq : (q : ℝ) < 1 / 2) :
    twoArmInstance q ∈ linearClass
      (fun b : Bool ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ)) Set.univ := by
  refine ⟨twoArmInstance_mem_bernoulliClass hq0 hq,
    EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (q : ℝ), Set.mem_univ _,
    fun b ↦ ?_⟩
  rw [meanVec_twoArmInstance]
  cases b <;> simp [EuclideanSpace.inner_single_left]

/-- **Known case** for `allLawsConstant`: an instance with no sub-optimal arm has
`C_𝒫(θ) = 0` (the sum is empty). -/
lemma allLawsConstant_eq_zero_of_forall_gap_eq_zero {α : Type*} [MeasurableSpace α] [Fintype α]
    {θ : Kernel α ℝ} (h : ∀ b, gap θ b = 0) : allLawsConstant θ = 0 := by
  unfold allLawsConstant
  rw [Finset.filter_false_of_mem (fun b _ ↦ by simp [h b]), Finset.sum_empty]

section Classes

variable {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- **Known case** for `unimodalClass`: on the complete graph every arm is a neighbour of the
optimal arm, and the unimodal class is the whole Bernoulli class `Θ_B`. -/
lemma unimodalClass_top : unimodalClass (⊤ : SimpleGraph α) = bernoulliClass α := by
  ext θ
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun c hc ↦ Relation.TransGen.single
    ⟨(SimpleGraph.top_adj c _).2 hc, meanVec_lt_bestArm_of_mem_bernoulliClass h hc⟩⟩⟩

omit [Fintype α] [Nonempty α] in
/-- **Known case** for `lipschitzClass`: for the distance `1` between distinct arms and `L = 1`, the
Lipschitz constraint is void on means in `(0, 1)`, and the class is the whole Bernoulli class. -/
lemma lipschitzClass_discrete [Finite α] [DecidableEq α] :
    lipschitzClass (fun b c : α ↦ if b = c then 0 else 1) 1 = bernoulliClass α := by
  ext θ
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun b c ↦ ?_⟩⟩
  obtain ⟨p, hp, -, rfl⟩ := h
  have hm (b : α) : meanVec (LMLExplore.Bandits.bernoulliBandit p) b = p b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  rw [hm, hm]
  by_cases hbc : b = c
  · simp [hbc]
  · simp only [hbc, ite_false, one_mul]
    rw [abs_le]
    constructor <;> linarith [(hp b).1, (hp b).2, (hp c).1, (hp c).2]

omit [Fintype α] [Nonempty α] [MeasurableSingletonClass α] in
/-- **Known case** for `tent`: the tent at `c` raises the arm `c` to the best mean
`m⋆(θ)`, when `d(c, c) = 0`. -/
lemma tent_self [Finite α] (d : α → α → ℝ) (L : ℝ) (θ : Kernel α ℝ) (c : α) (hc : d c c = 0) :
    tent d L θ c c = ⨆ a, meanVec θ a := by
  simp only [tent, hc, mul_zero, sub_zero]
  exact max_eq_right (le_ciSup (Finite.bddAbove_range _) c)

omit [MeasurableSingletonClass α] in
/-- **Witness** for `IsRegularIn`: an instance is regular in a class in which no instance has
another optimal arm (the left-hand side is empty). -/
lemma isRegularIn_of_forall_bestArm_eq {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ}
    (h : ∀ l ∈ Θ, bestArm l = bestArm θ) : IsRegularIn Θ θ := by
  have : {l | l ∈ Θ ∧ bestArm l ≠ bestArm θ} = ∅ := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact h l
  simp [IsRegularIn, this]

end Classes

/-! ### `FEML.likelihood` -/

/-- **Known case** for `FEML.likelihood`: over a whole history it is LMLExplore's likelihood ratio
of the history between `θ` and the sum of the instances of `Θ`, as a real number. -/
lemma likelihood_eq_histLikelihoodRatio {α : Type*} [MeasurableSpace α] (Θ : Set (Kernel α ℝ))
    (θ : Kernel α ℝ) [Countable Θ] {n : ℕ} (h : Hist Unit α ℝ n) :
    FEML.likelihood Θ θ h n = (LMLExplore.histLikelihoodRatio θ
      (Kernel.sum fun θ' : Θ ↦ (θ' : Kernel α ℝ)) n h).toReal := by
  simp [FEML.likelihood, FEML.armDensity, LMLExplore.histLikelihoodRatio_def, ENNReal.toReal_prod,
    LMLExplore.toReal_armLikelihoodRatio, Kernel.sum_apply]

end Incognita.P012
