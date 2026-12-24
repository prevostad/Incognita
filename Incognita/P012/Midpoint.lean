/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.CommonMinorant
public import Incognita.P012.Chernoff

/-! # P012, Lemma `lem:midpoint` and the divergences of Theorem `thm:fluct`

For two laws `P ≪ Q` with densities `p`, `q`, the law `H` of density proportional to `√(p q)` is `P`
tilted by `-llr P Q / 2` (Mathlib's `Measure.tilted`), so that the log-likelihood ratios of `H`
against `P` and `Q`, and of `P` against `H`, are given by Mathlib's `llr_tilted_left` and
`llr_tilted_right`.

* `withDensity_sqrt_mul_eq_tilted`: this identification, with the normalising constant;
* `bhattacharyya_midpoint`: [INC-P012, Lemma `lem:midpoint`];
* `two_mul_chernoffCoeff_half_le_klDiv`: the claims of [INC-P012, Theorem `thm:fluct`] that do not
  involve a learner.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

section General

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {P Q ν : Measure 𝓧} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [SigmaFinite ν] {p q : 𝓧 → ℝ≥0∞}

/-- `e^{-llr P Q / 2} = √(dQ/dP)` is integrable under `P`. -/
lemma integrable_exp_neg_llr_div_two (hPQ : P ≪ Q) :
    Integrable (fun y ↦ Real.exp (-llr P Q y / 2)) P := by
  refine ((integrable_const 1).add (integrable_exp_neg_llr hPQ)).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  have h : Real.exp (-llr P Q y) = Real.exp (-llr P Q y / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h]
  nlinarith [sq_nonneg (Real.exp (-llr P Q y / 2) - 1)]

/-- `√(p q) = p e^{-llr P Q / 2}` for densities `p`, `q` of `P ≪ Q` with respect to a common
measure `ν`. -/
lemma sqrt_mul_ae_eq (hPQ : P ≪ Q) (hp : Measurable p) (hq : Measurable q)
    (hPp : P = ν.withDensity p) (hQq : Q = ν.withDensity q) :
    (fun y ↦ (p y * q y) ^ (1 / 2 : ℝ)) =ᵐ[ν]
      p * fun y ↦ ENNReal.ofReal (Real.exp (-llr P Q y / 2)) := by
  have hPν : P ≪ ν := hPp ▸ withDensity_absolutelyContinuous ν p
  have hQν : Q ≪ ν := hQq ▸ withDensity_absolutelyContinuous ν q
  have hpP : P.rnDeriv ν =ᵐ[ν] p := by rw [hPp]; exact Measure.rnDeriv_withDensity ν hp
  have hqQ : Q.rnDeriv ν =ᵐ[ν] q := by rw [hQq]; exact Measure.rnDeriv_withDensity ν hq
  suffices h : ∀ᵐ y ∂P, (p y * q y) ^ (1 / 2 : ℝ) =
      p y * ENNReal.ofReal (Real.exp (-llr P Q y / 2)) by
    rw [hPp, ae_withDensity_iff hp] at h
    rw [← hPp] at h
    filter_upwards [h] with y hy
    by_cases h0 : p y = 0
    · simp [h0]
    · exact hy h0
  filter_upwards [hPν.ae_le hpP, hPν.ae_le hqQ, hPQ.ae_le (Measure.rnDeriv_eq_div hPν hQν),
    Measure.rnDeriv_pos hPν, hPQ.ae_le (Measure.rnDeriv_pos hQν),
    hPν.ae_le (Measure.rnDeriv_lt_top P ν), hPν.ae_le (Measure.rnDeriv_lt_top Q ν)]
    with y h1 h2 h3 h4 h5 h6 h7
  rw [h1] at h3 h4 h6
  rw [h2] at h3 h5 h7
  have ha : 0 < (p y).toReal := ENNReal.toReal_pos h4.ne' h6.ne
  have hb : 0 < (q y).toReal := ENNReal.toReal_pos h5.ne' h7.ne
  rw [llr, h3, ENNReal.toReal_div, ← ENNReal.ofReal_toReal h6.ne, ← ENNReal.ofReal_toReal h7.ne,
    ← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_rpow_of_pos (mul_pos ha hb),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb.le, Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne',
    Real.log_div ha.ne' hb.ne']
  congr 1
  nth_rw 2 [← Real.exp_log ha]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The normalising constant `∫ √(p q) dν` is `∫ e^{-llr P Q / 2} dP`. -/
lemma lintegral_sqrt_mul_eq (hPQ : P ≪ Q) (hp : Measurable p) (hq : Measurable q)
    (hPp : P = ν.withDensity p) (hQq : Q = ν.withDensity q) :
    ∫⁻ y, (p y * q y) ^ (1 / 2 : ℝ) ∂ν =
      ENNReal.ofReal (∫ y, Real.exp (-llr P Q y / 2) ∂P) := by
  rw [lintegral_congr_ae (sqrt_mul_ae_eq hPQ hp hq hPp hQq),
    ← lintegral_withDensity_eq_lintegral_mul _ hp (by fun_prop), ← hPp,
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_llr_div_two hPQ)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- **The midpoint is a tilt**: the law of density `√(p q) / Z` is `P` tilted by `-llr P Q / 2`. -/
lemma withDensity_sqrt_mul_eq_tilted (hPQ : P ≪ Q) (hp : Measurable p) (hq : Measurable q)
    (hPp : P = ν.withDensity p) (hQq : Q = ν.withDensity q) {Z : ℝ≥0∞}
    (hZ : Z = ∫⁻ y, (p y * q y) ^ (1 / 2 : ℝ) ∂ν) :
    (ν.withDensity fun y ↦ (p y * q y) ^ (1 / 2 : ℝ) / Z) = P.tilted fun y ↦ -llr P Q y / 2 := by
  rw [lintegral_sqrt_mul_eq hPQ hp hq hPp hQq] at hZ
  have hg : Measurable fun y ↦ ENNReal.ofReal
      (Real.exp (-llr P Q y / 2) / ∫ y, Real.exp (-llr P Q y / 2) ∂P) := by fun_prop
  have h := withDensity_mul ν hp hg
  rw [← hPp] at h
  rw [Measure.tilted, ← h]
  refine withDensity_congr_ae ?_
  filter_upwards [sqrt_mul_ae_eq hPQ hp hq hPp hQq] with y hy
  rw [hy, hZ, Pi.mul_apply, Pi.mul_apply, mul_div_assoc,
    ENNReal.ofReal_div_of_pos (integral_exp_pos (integrable_exp_neg_llr_div_two hPQ))]

/-- `llr P Q` is integrable under the midpoint of `P ≪ Q`, without any assumption on `KL(P, Q)`:
`|t| e^{t} ≤ 1 + e^{2 t}`. -/
lemma integrable_llr_tilted_neg_llr_div_two (hPQ : P ≪ Q) :
    Integrable (fun y ↦ -llr P Q y / 2) (P.tilted fun y ↦ -llr P Q y / 2) := by
  rw [integrable_tilted_iff (integrable_exp_neg_llr_div_two hPQ)]
  refine ((integrable_const 1).add (integrable_exp_neg_llr hPQ)).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  set t := -llr P Q y / 2 with ht
  have h : Real.exp (-llr P Q y) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    rw [ht]
    ring
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    Pi.add_apply, h]
  have h0 := Real.exp_pos t
  rcases le_total 0 t with h1 | h1
  · rw [abs_of_nonneg h1]
    nlinarith [Real.add_one_le_exp t]
  · rw [abs_of_nonpos h1]
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.add_one_le_exp (-t)]

/-- **The divergences from the midpoint** `H` of `P ≪ Q` to `P` and to `Q` are finite and sum to
`-2 log Z`, with `Z = ∫ e^{-llr P Q / 2} dP` [INC-P012, Lemma `lem:midpoint`(i)]. -/
lemma klDiv_tilted_neg_llr_div_two_add (hPQ : P ≪ Q) :
    klDiv (P.tilted fun y ↦ -llr P Q y / 2) P ≠ ∞ ∧
      klDiv (P.tilted fun y ↦ -llr P Q y / 2) Q ≠ ∞ ∧
      (klDiv (P.tilted fun y ↦ -llr P Q y / 2) P).toReal +
          (klDiv (P.tilted fun y ↦ -llr P Q y / 2) Q).toReal =
        -2 * Real.log (∫ y, Real.exp (-llr P Q y / 2) ∂P) := by
  have hexp := integrable_exp_neg_llr_div_two hPQ
  have hint := integrable_llr_tilted_neg_llr_div_two hPQ
  have hHP := tilted_absolutelyContinuous P fun y ↦ -llr P Q y / 2
  have := isProbabilityMeasure_tilted hexp
  set f : 𝓧 → ℝ := fun y ↦ -llr P Q y / 2 with hf
  set H := P.tilted f
  set c := Real.log (∫ y, Real.exp (f y) ∂P)
  have h1 : llr H P =ᵐ[H] fun y ↦ f y - c := by
    filter_upwards [hHP.ae_le (llr_tilted_left (Measure.AbsolutelyContinuous.refl P) hexp
      (by fun_prop)), hHP.ae_le (llr_self P)] with y hy h0
    rw [hy, h0, Pi.zero_apply, add_zero]
  have h2 : llr H Q =ᵐ[H] fun y ↦ -f y - c := by
    filter_upwards [hHP.ae_le (llr_tilted_left hPQ hexp (by fun_prop))] with y hy
    rw [hy, hf]
    ring
  refine ⟨klDiv_ne_top hHP ((integrable_congr h1).2 (hint.sub (integrable_const c))),
    klDiv_ne_top (hHP.trans hPQ) ((integrable_congr h2).2 (hint.neg.sub (integrable_const c))), ?_⟩
  rw [toReal_klDiv_of_measure_eq hHP (by simp), toReal_klDiv_of_measure_eq (hHP.trans hPQ)
    (by simp), integral_congr_ae h1, integral_congr_ae h2, integral_sub hint (integrable_const c),
    integral_sub (f := fun y ↦ -f y) hint.neg (integrable_const c), integral_neg]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **The divergence to the midpoint** `H`: `KL(P, H) = KL(P, Q) / 2 + log Z` when `KL(P, Q) < ∞`
[INC-P012, Lemma `lem:midpoint`(ii)]. -/
lemma toReal_klDiv_tilted_neg_llr_div_two (h : klDiv P Q ≠ ∞) :
    klDiv P (P.tilted fun y ↦ -llr P Q y / 2) ≠ ∞ ∧
      (klDiv P (P.tilted fun y ↦ -llr P Q y / 2)).toReal =
        (klDiv P Q).toReal / 2 + Real.log (∫ y, Real.exp (-llr P Q y / 2) ∂P) := by
  obtain ⟨hPQ, hint⟩ := klDiv_ne_top_iff.1 h
  have hexp := integrable_exp_neg_llr_div_two hPQ
  have hPH := absolutelyContinuous_tilted hexp
  have := isProbabilityMeasure_tilted hexp
  have hf : Integrable (fun y ↦ -llr P Q y / 2) P := hint.neg.div_const 2
  have hself : Integrable (llr P P) P := (integrable_congr (llr_self P)).2 (integrable_zero _ _ _)
  refine ⟨klDiv_ne_top hPH (integrable_llr_tilted_right .rfl hf hself hexp), ?_⟩
  rw [toReal_klDiv_of_measure_eq hPH (by simp), integral_llr_tilted_right .rfl hf hexp hself,
    toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae (llr_self P), integral_div,
    integral_neg]
  simp only [Pi.zero_apply, integral_zero]
  ring

end General

/-- [INC-P012, Lemma `lem:midpoint`] Let `P, Q ∈ 𝓜` with `KL(P, Q) < ∞`, with densities `p, q` with
respect to `P + Q`, let `Z = ∫ √(p q) d(P + Q)` and let `H` be the law of density `√(p q) / Z`. Then
`Z = e^{-Ch_{1/2}(P, Q)} ∈ (0, 1]`; (i) `KL(H, P)`, `KL(H, Q)` are finite with sum
`2 Ch_{1/2}(P, Q)`; (ii) `KL(P, Q) = 2 KL(P, H) + 2 Ch_{1/2}(P, Q)`, with
`2 Ch_{1/2}(P, Q) = KL(P, Q)` if and only if `P = H`, if and only if `q = Z² p` on `{p > 0}`. -/
theorem bhattacharyya_midpoint {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    (hPQ : InformationTheory.klDiv P Q ≠ ⊤) {p q : ℝ → ENNReal} (hp : Measurable p)
    (hq : Measurable q) (hPp : P = (P + Q).withDensity p) (hQq : Q = (P + Q).withDensity q)
    {Z : ENNReal} (hZ : Z = ∫⁻ y, (p y * q y) ^ (1 / 2 : ℝ) ∂(P + Q))
    {H : MeasureTheory.Measure ℝ}
    (hH : H = (P + Q).withDensity fun y ↦ (p y * q y) ^ (1 / 2 : ℝ) / Z) :
    (Z = EReal.exp (-(Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q : EReal)) ∧ 0 < Z ∧
      Z ≤ 1 ∧ MeasureTheory.IsProbabilityMeasure H) ∧
    -- (i)
    (InformationTheory.klDiv H P ≠ ⊤ ∧ InformationTheory.klDiv H Q ≠ ⊤ ∧
      InformationTheory.klDiv H P + InformationTheory.klDiv H Q =
        2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q) ∧
    -- (ii)
    InformationTheory.klDiv P Q = 2 * InformationTheory.klDiv P H +
      2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q ≤ InformationTheory.klDiv P Q ∧
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q = InformationTheory.klDiv P Q ↔
      P = H) ∧
    (P = H ↔ ∀ᵐ y ∂(P + Q), 0 < p y → q y = Z ^ 2 * p y) := by
  have := hP.1
  have := hQ.1
  have hac := (klDiv_ne_top_iff.1 hPQ).1
  have hexp := integrable_exp_neg_llr_div_two hac
  have hZr := lintegral_sqrt_mul_eq hac hp hq hPp hQq
  have hHt := withDensity_sqrt_mul_eq_tilted hac hp hq hPp hQq hZ
  rw [← hH] at hHt
  rw [← hZ] at hZr
  have hz0 := integral_exp_pos hexp
  obtain ⟨hHP, hHQ, hsum⟩ := klDiv_tilted_neg_llr_div_two_add hac
  obtain ⟨hPH, hdiv⟩ := toReal_klDiv_tilted_neg_llr_div_two hPQ
  rw [← hHt] at hHP hHQ hsum hPH hdiv
  have hHprob : IsProbabilityMeasure H := hHt ▸ isProbabilityMeasure_tilted hexp
  set z := ∫ y, Real.exp (-llr P Q y / 2) ∂P
  -- `Z = e^{-Ch}`
  obtain ⟨hZe, hZ1⟩ := chernoff_lintegral_eq_exp hP hQ (s := 1 / 2) (by norm_num) (P + Q) hp hq
    hPp hQq
  have hS : MeasurableSet {y | 0 < p y ∧ 0 < q y} :=
    (measurableSet_lt measurable_const hp).inter (measurableSet_lt measurable_const hq)
  have hZe' : Z = EReal.exp (-(chernoffCoeff (1 / 2) P Q : EReal)) := by
    rw [← hZe, hZ, ← lintegral_indicator hS]
    refine lintegral_congr fun y ↦ ?_
    rw [Set.indicator_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    split_ifs with h
    · norm_num
    · rw [Set.mem_ofPred_eq, not_and_or, not_lt, not_lt, nonpos_iff_eq_zero,
        nonpos_iff_eq_zero] at h
      rcases h with h | h <;> simp [h]
  rw [← hZe'] at hZ1
  have hZ0 : 0 < Z := hZr ▸ ENNReal.ofReal_pos.2 hz0
  have hZt : Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ1
  have hCt : chernoffCoeff (1 / 2) P Q ≠ ∞ :=
    ne_top_of_le_ne_top hPQ (chernoffCoeff_le_klDiv hP hQ (by norm_num))
  have hC : (chernoffCoeff (1 / 2) P Q).toReal = -Real.log z := by
    rw [← EReal.coe_ennreal_toReal hCt, ← EReal.coe_neg, EReal.exp_coe, hZr,
      ENNReal.ofReal_eq_ofReal_iff hz0.le (Real.exp_pos _).le] at hZe'
    rw [hZe', Real.log_exp, neg_neg]
  -- the two identities
  have h1 : klDiv H P + klDiv H Q = 2 * chernoffCoeff (1 / 2) P Q := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hHP, hHQ⟩)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCt), ENNReal.toReal_add hHP hHQ, hsum,
      ENNReal.toReal_mul, hC, ENNReal.toReal_ofNat]
    ring
  have h2 : klDiv P Q = 2 * klDiv P H + 2 * chernoffCoeff (1 / 2) P Q := by
    have hx := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hPH
    have hy := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hCt
    rw [← ENNReal.toReal_eq_toReal_iff' hPQ (ENNReal.add_ne_top.2 ⟨hx, hy⟩),
      ENNReal.toReal_add hx hy, ENNReal.toReal_mul, ENNReal.toReal_mul, hC, hdiv,
      ENNReal.toReal_ofNat]
    ring
  refine ⟨⟨hZe', hZ0, hZ1, hHprob⟩, ⟨hHP, hHQ, h1⟩, h2, h2 ▸ le_add_self, ?_, ?_⟩
  · rw [← klDiv_eq_zero_iff (μ := P) (ν := H)]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h2, h, mul_zero, zero_add]⟩
    have h3 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, hC, ENNReal.toReal_ofNat] at h3
    exact (ENNReal.toReal_eq_zero_iff _).1 (by rw [hdiv]; linarith) |>.resolve_right hPH
  · have hplt : ∀ᵐ y ∂(P + Q), p y < ∞ := ae_lt_top hp (by
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hPp]; simp)
    have hm : Measurable fun y ↦ (p y * q y) ^ (1 / 2 : ℝ) / Z := by fun_prop
    have hiff : P = H ↔ p =ᵐ[P + Q] fun y ↦ (p y * q y) ^ (1 / 2 : ℝ) / Z := by
      rw [← withDensity_eq_iff_of_sigmaFinite hp.aemeasurable hm.aemeasurable, ← hPp, ← hH]
    rw [hiff]
    refine Filter.eventually_congr (hplt.mono fun y hy ↦ ?_)
    rcases eq_or_ne (p y) 0 with h0 | h0
    · simp [h0]
    rw [ENNReal.eq_div_iff hZ0.ne' hZt]
    have hsq : ((p y * q y) ^ (1 / 2 : ℝ)) ^ 2 = p y * q y := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hinj : ((Z * p y) ^ 2 = ((p y * q y) ^ (1 / 2 : ℝ)) ^ 2) ↔ q y = Z ^ 2 * p y := by
      rw [hsq, mul_pow, sq (p y), mul_left_comm, ENNReal.mul_right_inj h0 hy.ne, eq_comm]
    simp only [pos_iff_ne_zero, ne_eq, h0, not_false_eq_true, true_imp_iff, ← hinj]
    have h := (ENNReal.strictMono_rpow_of_pos (z := 2) two_pos).injective.eq_iff
      (a := Z * p y) (b := (p y * q y) ^ (1 / 2 : ℝ))
    simp only [ENNReal.rpow_two] at h
    exact h.symm

/-- `Q` coincides with `c P` on `{dP/d(P + Q) > 0}` if and only if the densities satisfy `q = c p`
there [INC-P012, proof of Theorem `thm:fluct`, Step 1]. -/
lemma restrict_eq_smul_iff {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : ℝ≥0) :
    Q.restrict {y | 0 < P.rnDeriv (P + Q) y} = c • P ↔
      ∀ᵐ y ∂(P + Q), 0 < P.rnDeriv (P + Q) y →
        Q.rnDeriv (P + Q) y = c * P.rnDeriv (P + Q) y := by
  have hPν : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQν : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hpm := Measure.measurable_rnDeriv P (P + Q)
  have hqm := Measure.measurable_rnDeriv Q (P + Q)
  have hS : MeasurableSet {y | 0 < P.rnDeriv (P + Q) y} := measurableSet_lt measurable_const hpm
  have hQ : Q.restrict {y | 0 < P.rnDeriv (P + Q) y} =
      ((P + Q).restrict {y | 0 < P.rnDeriv (P + Q) y}).withDensity (Q.rnDeriv (P + Q)) := by
    rw [← restrict_withDensity hS, Measure.withDensity_rnDeriv_eq _ _ hQν]
  have hP : c • P = ((P + Q).restrict {y | 0 < P.rnDeriv (P + Q) y}).withDensity
      fun y ↦ c * P.rnDeriv (P + Q) y := by
    have h : ((P + Q).restrict {y | 0 < P.rnDeriv (P + Q) y}).withDensity
        (fun y ↦ c * P.rnDeriv (P + Q) y) = (c : ℝ≥0∞) •
          ((P + Q).restrict {y | 0 < P.rnDeriv (P + Q) y}).withDensity (P.rnDeriv (P + Q)) :=
      withDensity_smul _ hpm
    rw [h, ← restrict_withDensity hS, Measure.withDensity_rnDeriv_eq _ _ hPν,
      Measure.restrict_eq_self_of_ae_mem (Measure.rnDeriv_pos hPν)]
    rfl
  rw [hQ, hP, withDensity_eq_iff_of_sigmaFinite hqm.aemeasurable (by fun_prop),
    Filter.EventuallyEq, ae_restrict_iff' hS]
  rfl

/-- [INC-P012, Theorem `thm:fluct`, the arm `b`, the comparison of the two divergences and the case
of equality] Let `λ ∈ Λ(θ)` differ from `θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. Then
`b ≠ a⋆(θ)`, `2 Ch_{1/2}(θ_b, λ_b) ≤ KL(θ_b, λ_b)`, with equality if and only if `λ_b` is a multiple
of `θ_b` where the density of `θ_b` is positive; the inequality is strict when the two laws are
mutually absolutely continuous, and then the bound of the theorem is larger than
`x Δ_b(θ) / KL(θ_b, λ_b)`. That `λ` agrees with `θ` on the other arms is not used (frozen type). -/
@[nolint unusedArguments]
theorem two_mul_chernoffCoeff_half_le_klDiv {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {x : ℝ} (hx : 1 < x) {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (_hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    b ≠ Bandits.bestArm θ ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) ≤
      InformationTheory.klDiv (θ b) (l b) ∧
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) =
        InformationTheory.klDiv (θ b) (l b) ↔
      ∃ c : NNReal, (l b).restrict {y | 0 < (θ b).rnDeriv (θ b + l b) y} = c • θ b) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous (θ b) (l b) →
      MeasureTheory.Measure.AbsolutelyContinuous (l b) (θ b) →
      2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) <
        InformationTheory.klDiv (θ b) (l b) ∧
      ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) <
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
          (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
            Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b))) := by
  have hb : b ≠ bestArm θ := fun h ↦ hlb (h ▸ hl.1.2)
  have hgap : 0 < gap θ b := by
    obtain ⟨a, ha⟩ := hΘ.2 θ hθ
    exact ha b (bestArm_eq_of_forall_gap_pos ha ▸ hb)
  have hP := (hΘ.1 hθ).1 b
  have hQ := (hΘ.1 hl.1.1).1 b
  set P := θ b
  set Q := l b
  have := hP.1
  have := hQ.1
  have hPν : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQν : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hpm := Measure.measurable_rnDeriv P (P + Q)
  have hqm := Measure.measurable_rnDeriv Q (P + Q)
  obtain ⟨⟨-, -, hZ1, -⟩, -, -, hle, heq, hiff⟩ := bhattacharyya_midpoint hP hQ hkl hpm hqm
    (Measure.withDensity_rnDeriv_eq _ _ hPν).symm (Measure.withDensity_rnDeriv_eq _ _ hQν).symm
    rfl rfl
  set p := P.rnDeriv (P + Q)
  set q := Q.rnDeriv (P + Q)
  set Z := ∫⁻ y, (p y * q y) ^ (1 / 2 : ℝ) ∂(P + Q)
  have hZt : Z ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hZ1)
  -- the case of equality
  have hcase : 2 * chernoffCoeff (1 / 2) P Q = klDiv P Q ↔
      ∃ c : ℝ≥0, Q.restrict {y | 0 < p y} = c • P := by
    simp only [heq, hiff, p, restrict_eq_smul_iff P Q]
    refine ⟨fun h ↦ ⟨(Z ^ 2).toNNReal, by rwa [ENNReal.coe_toNNReal hZt]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    -- `q = c p` on `{p > 0}` gives `Z = √c`
    have hZc : Z = (c : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      have h1 : ∀ᵐ y ∂(P + Q), (p y * q y) ^ (1 / 2 : ℝ) = (c : ℝ≥0∞) ^ (1 / 2 : ℝ) * p y := by
        filter_upwards [hc] with y hy
        rcases eq_or_ne (p y) 0 with h0 | h0
        · simp [h0]
        have hy' : q y = c * p y := hy (pos_iff_ne_zero.2 h0)
        rw [hy', mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
      rw [show Z = _ from lintegral_congr_ae h1, lintegral_const_mul _ hpm,
        Measure.lintegral_rnDeriv hPν, measure_univ, mul_one]
    have hZ2 : Z ^ 2 = c := by
      rw [hZc, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rwa [hZ2]
  refine ⟨hb, hle, hcase, fun hPQ hQP ↦ ?_⟩
  have hlt : 2 * chernoffCoeff (1 / 2) P Q < klDiv P Q := by
    refine hle.lt_of_ne fun h ↦ hlb ?_
    obtain ⟨c, hc⟩ := hcase.1 h
    have hS : ∀ᵐ y ∂Q, y ∈ {y | 0 < p y} := hQP.ae_le (Measure.rnDeriv_pos hPν)
    rw [Measure.restrict_eq_self_of_ae_mem hS] at hc
    have h1 : (1 : ℝ≥0∞) = c := by simpa using congrArg (· Set.univ) hc
    rw [hc, show c = 1 by exact_mod_cast h1.symm, one_smul]
  refine ⟨hlt, ?_⟩
  have hCt : chernoffCoeff (1 / 2) P Q ≠ ∞ :=
    ne_top_of_le_ne_top hkl (chernoffCoeff_le_klDiv hP hQ (by norm_num))
  have hltr : 2 * (chernoffCoeff (1 / 2) P Q).toReal < (klDiv P Q).toReal := by
    simpa using (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCt) hkl).2 hlt
  rw [← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_toReal hCt]
  set v := (klDiv P Q).toReal
  set k := (chernoffCoeff (1 / 2) P Q).toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hv : 0 < v := by linarith
  have hx1 : 0 < x - 1 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hv.le (by positivity),
    ← ENNReal.ofReal_div_of_pos hv, ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity), div_lt_div_iff₀ hv (by positivity)]
  have h1 : 0 < x * gap θ b * (x - 1) * (v - 2 * k) := by
    have : 0 < v - 2 * k := by linarith
    positivity
  nlinarith

end Incognita.P012
