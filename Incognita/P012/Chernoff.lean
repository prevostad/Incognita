/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Checks
public import Incognita.P012.Lower
public import Statlib.Divergence.Renyi.Order

/-! # P012, Lemma `lem:chernoff`: Chernoff coefficients and covering allocations

Proofs of the frozen statements of [INC-P012, Lemma `lem:chernoff`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `chernoff_lintegral_eq_exp` (i): `∫ f_P^(1-s) f_Q^s dγ = e^{-Ch_s(P, Q)} ≤ 1` for every dominating
  measure `γ` (change of dominating measure, then Hölder's inequality);
* `chernoffCoeff_le_klDiv` (ii): `Ch_s(P, Q) ≤ KL(P, Q)`. For `s ∈ (0, 1]`,
  `Ch_s(P, Q) = s R_(1-s)(P, Q)` and Statlib's monotonicity of the Rényi divergence in its order
  replaces the paper's use of Jensen's inequality;
* `chernoffCoeff_half_pos` (iii): `Ch_{1/2}(P, Q) > 0` for `P ≠ Q`, from Tau Ceti's Hellinger
  affinity;
* `exists_isCovering`, `structuredConstant_le_allocationCost` (iv): a finite class has a covering
  allocation, and `C(θ) ≤ c_w(θ)` for every covering allocation `w`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

/-- For two probability measures and `s ∈ [0, 1]`, the integral that defines `Ch_s(P, Q)` is at most
`1` (Hölder's inequality), hence equal to `e^{-Ch_s(P, Q)}` [INC-P012, Lemma `lem:chernoff`(i)]. -/
lemma setLIntegral_rnDeriv_eq_exp_neg_chernoffCoeff {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ y in {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y},
        P.rnDeriv (P + Q) y ^ (1 - s) * Q.rnDeriv (P + Q) y ^ s ∂(P + Q) =
      EReal.exp (-(chernoffCoeff s P Q : EReal)) := by
  have hle : ∫⁻ y in {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y},
      P.rnDeriv (P + Q) y ^ (1 - s) * Q.rnDeriv (P + Q) y ^ s ∂(P + Q) ≤ 1 := by
    refine (setLIntegral_le_lintegral _ _).trans ((ENNReal.lintegral_mul_norm_pow_le
      (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable
      (by linarith [hs.2]) hs.1 (by ring)).trans ?_)
    rw [Measure.lintegral_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Q),
      Measure.lintegral_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' P)]
    simp
  simp only [chernoffCoeff]
  set J := ∫⁻ y in {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y},
    P.rnDeriv (P + Q) y ^ (1 - s) * Q.rnDeriv (P + Q) y ^ s ∂(P + Q)
  rcases eq_or_ne J 0 with h0 | h0
  · simp [h0]
  · have htop : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hpos : 0 < J.toReal := ENNReal.toReal_pos h0 htop
    have hle1 : J.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    rw [ite_eq_right h0, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_nonneg.2 (Real.log_nonpos hpos.le hle1)), ← EReal.coe_neg, neg_neg,
      EReal.exp_coe, Real.exp_log hpos, ENNReal.ofReal_toReal htop]

/-- [INC-P012, Lemma `lem:chernoff`(i)] Let `P, Q ∈ 𝓜` and `s ∈ [0, 1]`. For every `σ`-finite
measure `γ` dominating `P` and `Q`, with densities `f_P` and `f_Q`, the integral of
`f_P^{1-s} f_Q^s` over `{f_P > 0, f_Q > 0}` with respect to `γ` equals `e^{-Ch_s(P, Q)}`, and this
value is at most `1`. -/
theorem chernoff_lintegral_eq_exp {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (γ : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite γ] {fP fQ : ℝ → ENNReal}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    (hPγ : P = γ.withDensity fP) (hQγ : Q = γ.withDensity fQ) :
    (∫⁻ y in {y | 0 < fP y ∧ 0 < fQ y}, fP y ^ (1 - s) * fQ y ^ s ∂γ) =
        EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff s P Q : EReal)) ∧
      EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff s P Q : EReal)) ≤ 1 := by
  have := hP.1
  have := hQ.1
  refine ⟨?_, EReal.exp_le_one_iff.2 (EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _))⟩
  rw [← setLIntegral_rnDeriv_eq_exp_neg_chernoffCoeff P Q hs]
  have hPν : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQν : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hνγ : P + Q ≪ γ := Measure.AbsolutelyContinuous.add_left
    (hPγ ▸ withDensity_absolutelyContinuous γ fP) (hQγ ▸ withDensity_absolutelyContinuous γ fQ)
  -- `f_P = p g` and `f_Q = q g` with `g = d(P + Q)/dγ`
  have hp : P.rnDeriv (P + Q) * (P + Q).rnDeriv γ =ᵐ[γ] fP :=
    (Measure.rnDeriv_mul_rnDeriv hPν).trans (by rw [hPγ]; exact Measure.rnDeriv_withDensity γ hfP)
  have hq : Q.rnDeriv (P + Q) * (P + Q).rnDeriv γ =ᵐ[γ] fQ :=
    (Measure.rnDeriv_mul_rnDeriv hQν).trans (by rw [hQγ]; exact Measure.rnDeriv_withDensity γ hfQ)
  have hpm := Measure.measurable_rnDeriv P (P + Q)
  have hqm := Measure.measurable_rnDeriv Q (P + Q)
  have hS : MeasurableSet {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y} :=
    (measurableSet_lt measurable_const hpm).inter (measurableSet_lt measurable_const hqm)
  have hSf : MeasurableSet {y | 0 < fP y ∧ 0 < fQ y} :=
    (measurableSet_lt measurable_const hfP).inter (measurableSet_lt measurable_const hfQ)
  rw [← setLIntegral_rnDeriv_mul hνγ (by fun_prop) hS, ← lintegral_indicator hS,
    ← lintegral_indicator hSf]
  refine lintegral_congr_ae ?_
  filter_upwards [hp, hq, Measure.rnDeriv_ne_top (P + Q) γ] with y hpy hqy hgy
  simp only [Pi.mul_apply] at hpy hqy
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hpy, ← hqy]
  set p := P.rnDeriv (P + Q) y
  set q := Q.rnDeriv (P + Q) y
  set g := (P + Q).rnDeriv γ y
  rcases eq_or_ne g 0 with hg | hg
  · simp [hg]
  · have hgpos : 0 < g := pos_iff_ne_zero.2 hg
    simp only [ENNReal.mul_pos_iff, hgpos, and_true]
    refine if_congr Iff.rfl ?_ rfl
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith [hs.2]), ENNReal.mul_rpow_of_nonneg _ _ hs.1,
      mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hg hgy, sub_add_cancel, ENNReal.rpow_one, mul_comm]

/-- [INC-P012, Lemma `lem:chernoff`(ii)] For `P, Q ∈ 𝓜` and `s ∈ [0, 1]`,
`Ch_s(P, Q) ≤ KL(P, Q)`. For `s > 0`, `Ch_s(P, Q) = s R_(1-s)(P, Q) ≤ s R_1(P, Q)`; for `s = 0`,
`Ch_0(P, Q) = -log P(dQ/dP > 0)` is `0` when `P ≪ Q`. -/
theorem chernoffCoeff_le_klDiv {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Incognita.BatchedBandits.chernoffCoeff s P Q ≤ InformationTheory.klDiv P Q := by
  have := hP.1
  have := hQ.1
  rcases hs.1.eq_or_lt with rfl | hs0
  · rcases eq_or_ne (klDiv P Q) ∞ with h | h
    · exact h ▸ le_top
    have h1 : P {x | 0 < Q.rnDeriv P x} = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
        (Measure.measurable_rnDeriv Q P))).1 (Measure.rnDeriv_pos' (klDiv_ne_top_iff.1 h).1)
    rw [chernoffCoeff_eq_mul_renyiDiv P Q le_rfl one_pos, renyiDiv_zero, h1]
    simp
  · rw [chernoffCoeff_eq_mul_renyiDiv_one_sub P Q hs0 hs.2,
      ← renyiDiv_one_of_isProbabilityMeasure P Q]
    calc ENNReal.ofReal s * renyiDiv (1 - s) P Q ≤ 1 * renyiDiv 1 P Q :=
          mul_le_mul' (ENNReal.ofReal_le_one.2 hs.2)
            (renyiDiv_le_renyiDiv_of_le (by linarith [hs.2]) (by linarith))
      _ = _ := one_mul _

/-- [INC-P012, Lemma `lem:chernoff`(iii)] For `P, Q ∈ 𝓜` with `P ≠ Q`, `Ch_{1/2}(P, Q) > 0`. -/
theorem chernoffCoeff_half_pos {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    (hPQ : P ≠ Q) :
    0 < Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q := by
  have := hP.1
  have := hQ.1
  rw [chernoffCoeff_half]
  split_ifs with h0
  · exact ENNReal.zero_lt_top
  have h1 : TauCeti.hellingerAffinity P Q ≠ 1 := fun h ↦
    hPQ (TauCeti.sqHellinger_eq_zero_iff.1 (by rw [TauCeti.sqHellinger_def, h]; ring))
  rw [ENNReal.ofReal_pos, neg_pos]
  exact Real.log_neg ((TauCeti.hellingerAffinity_nonneg P Q).lt_of_ne' h0)
    ((TauCeti.hellingerAffinity_le_one P Q).lt_of_ne h1)

/-- [INC-P012, Lemma `lem:chernoff`(iv), existence] A finite class satisfying Assumption `ass:class`
has a covering allocation: a constant weight `n`, with `s = 1/2`, for `n` large enough for each of
the finitely many pairs of instances with different optimal arms. -/
theorem exists_isCovering {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (hfin : Θ.Finite) :
    ∃ w : α → NNReal, Incognita.BatchedBandits.IsCovering Θ w := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ∀ θ ∈ Θ, ∀ l ∈ Θ, bestArm θ ≠ bestArm l →
      1 ≤ ∑ b, ((n : ℝ≥0) : ℝ≥0∞) * chernoffCoeff (1 / 2) (θ b) (l b) := by
    refine hfin.eventually_all.2 fun θ hθ ↦ hfin.eventually_all.2 fun l hl ↦ ?_
    by_cases hne : bestArm θ = bestArm l
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
    obtain ⟨c, hc⟩ : ∃ c, θ c ≠ l c := by
      by_contra! h
      exact hne (by rw [Kernel.ext h])
    have hpos := chernoffCoeff_half_pos ((hΘ.1 hθ).1 c) ((hΘ.1 hl).1 c) hc
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos.ne' ENNReal.one_ne_top
    filter_upwards [Filter.eventually_ge_atTop n] with m hm _
    calc (1 : ℝ≥0∞) ≤ n * chernoffCoeff (1 / 2) (θ c) (l c) := hn.le
      _ ≤ ((m : ℝ≥0) : ℝ≥0∞) * chernoffCoeff (1 / 2) (θ c) (l c) := by
          gcongr
          exact_mod_cast hm
      _ ≤ _ := Finset.single_le_sum
          (f := fun b ↦ ((m : ℝ≥0) : ℝ≥0∞) * chernoffCoeff (1 / 2) (θ b) (l b))
          (fun _ _ ↦ zero_le) (Finset.mem_univ c)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨fun _ ↦ n, fun θ hθ l hl hne ↦ ⟨1 / 2, by norm_num, hn θ hθ l hl hne⟩⟩

/-- [INC-P012, Lemma `lem:chernoff`(iv), the bound; Theorem `thm:main`(iii), first claim] For a
class satisfying Assumption `ass:class`, every covering allocation `w` satisfies
`C(θ) ≤ c_w(θ)` for every `θ ∈ Θ`: by (ii), `w` satisfies the constraints of `C(θ)`. The finiteness
of `Θ` is not used. -/
theorem structuredConstant_le_allocationCost {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (_hfin : Θ.Finite)
    {w : α → NNReal} (hw : Incognita.BatchedBandits.IsCovering Θ w)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.structuredConstant Θ θ ≤
      ENNReal.ofReal (Incognita.BatchedBandits.allocationCost w θ) := by
  have hcost : ENNReal.ofReal (allocationCost w θ) =
      ∑ b, (w b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) := by
    rw [allocationCost, ENNReal.ofReal_sum_of_nonneg
      fun b _ ↦ mul_nonneg (w b).coe_nonneg gap_nonneg]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [ENNReal.ofReal_mul (w b).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hcost]
  refine iInf₂_le (fun b ↦ (w b : ℝ≥0∞)) fun l hl ↦ ?_
  obtain ⟨s, hs, h1⟩ := hw θ hθ l hl.1.1 (bestArm_ne_of_mem_confusing hl).symm
  exact h1.trans (Finset.sum_le_sum fun b _ ↦ by
    dsimp only
    gcongr
    exact chernoffCoeff_le_klDiv ((hΘ.1 hθ).1 b) ((hΘ.1 hl.1.1).1 b) hs)

end Incognita.P012
