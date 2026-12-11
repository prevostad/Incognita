/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInf
public import Mathlib.Probability.CDF
public import Statlib.Divergence.KullbackLeibler.Basic
public import Statlib.ForMathlib.InformationTheory.KullbackLeibler.Basic

/-! # P004, Lemma `lem:class`: `𝒦_inf` does not depend on the moment class

`Incognita.P004.kinf_moment_class` ([INC-P004, Lemma `lem:class`]): for `r ≥ 1`, `P ∈ ℳ_r` and
`μ < 1`, `𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)`, where `ℳ_r = 𝒮_r \ {δ_1}`.

Since `ℳ_r ⊆ 𝒮`, only `≤` needs a proof. The paper builds the optimal law `G⋆` of the dual formula
([HT15, Theorem 2], through Lemma `lem:optimizer`) and mixes it with `δ_1`. The proof here is
primal and needs no dual formula: a competitor `G ∈ 𝒮` of mean `> μ` is replaced by
`G' = (1 - u) H + u P`, where `H = G|_{(a, ∞)} + G((-∞, a]) δ_1` moves the lower tail of `G` below
a level `a ≤ 0` to the point `1` (its mean does not decrease, and it is carried by `[a, 1]`, so it
has every moment), and the small weight `u` of `P` covers the lower tail of `P`. Splitting at `a`
(Statlib's `klDiv_add_add_le` and joint convexity `klDiv_smul_add_smul_le`),
`KL(P, G') ≤ KL(P, G) + G((-∞, a]) + log (1/u) P((-∞, a])`, which tends to `KL(P, G)` as
`a → -∞` (`ProbabilityTheory.tendsto_cdf_atBot`).

The hypothesis `μ < 1` is not used (both sides are `∞` otherwise); `r ≥ 1` is used through `r ≥ 0`
(the moment of order `r` of a law carried by a bounded interval is finite).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology LMLExplore.Bandits

open scoped ENNReal NNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- **Relative entropy to a rescaled measure**: for a finite measure `μ` and `u ∈ (0, 1]`,
`KL(μ, u μ) ≤ log (1/u) μ(univ)` (the exact value is `(u - 1) μ(univ) - log u μ(univ)`, Mathlib's
`toReal_klDiv_smul_right`). -/
lemma klDiv_smul_self_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {u : ℝ≥0} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    klDiv μ (u • μ) ≤ ENNReal.ofReal (-Real.log u * μ.real Set.univ) := by
  have hu0' : (u : ℝ≥0∞) ≠ 0 := by simpa using hu0.ne'
  have hne : klDiv μ (u • μ) ≠ ∞ := by
    rw [ENNReal.smul_def, ne_eq, klDiv_smul_right_eq_top_iff hu0' ENNReal.coe_ne_top, klDiv_self]
    exact ENNReal.zero_ne_top
  rw [← ENNReal.ofReal_toReal hne,
    toReal_klDiv_smul_right (Measure.AbsolutelyContinuous.refl _)
      (integrable_zero _ _ _ |>.congr (llr_self μ).symm) hu0.ne', klDiv_self]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((u : ℝ) - 1) * μ.real Set.univ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by simpa using hu1) measureReal_nonneg
  simp only [ENNReal.toReal_zero, zero_add]
  linarith

/-- The truncated competitor `H = G|_{(a, ∞)} + G((-∞, a]) δ_1` of a law `G ∈ 𝒮` at a level
`a ≤ 0` is a law of `𝒮_r` for `r ≥ 0` (it is carried by `[a, 1]`), and its mean is at least that
of `G` (the mass of `(-∞, a]` moves up to `1`). -/
lemma truncate_mem_semiBoundedMomentLaws {G : Measure ℝ} (hG : G ∈ semiBoundedLaws) {a : ℝ}
    (ha : a ≤ 0) {r : ℝ} (hr : 0 ≤ r) :
    G.restrict (Set.Iic a)ᶜ + G (Set.Iic a) • Measure.dirac (1 : ℝ) ∈ semiBoundedMomentLaws r ∧
      G[id] ≤ (G.restrict (Set.Iic a)ᶜ + G (Set.Iic a) • Measure.dirac (1 : ℝ))[id] := by
  have := hG.1
  have hGt : G (Set.Iic a) ≠ ∞ := measure_ne_top _ _
  have hint : Integrable id (G.restrict (Set.Iic a)ᶜ + G (Set.Iic a) • Measure.dirac (1 : ℝ)) :=
    hG.2.2.restrict.add_measure ((integrable_dirac (by simp)).smul_measure hGt)
  have hprob : IsProbabilityMeasure
      (G.restrict (Set.Iic a)ᶜ + G (Set.Iic a) • Measure.dirac (1 : ℝ)) := by
    constructor
    rw [add_apply, Measure.restrict_apply_univ, smul_apply, measure_univ, smul_eq_mul, mul_one,
      add_comm, measure_add_measure_compl measurableSet_Iic, measure_univ]
  refine ⟨⟨⟨hprob, ?_, hint⟩, ?_⟩, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨ae_restrict_of_ae hG.2.1, Measure.ae_smul_measure (by simp) _⟩
  · -- carried by `[a, 1]`: the moment of order `r` is bounded by `max |a| 1 ^ r`
    refine Integrable.mono' (integrable_const (max |a| 1 ^ r)) (by fun_prop) ?_
    rw [ae_add_measure_iff]
    have hb : ∀ x : ℝ, a < x → x ≤ 1 → ‖|x| ^ r‖ ≤ max |a| 1 ^ r := fun x hax hx1 ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (abs_nonneg x) ?_ hr
      rw [abs_le]
      constructor <;> cases abs_le.1 (le_refl |a|) <;>
        nlinarith [le_max_left |a| 1, le_max_right |a| 1, neg_abs_le a]
    refine ⟨?_, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_restrict_iff' measurableSet_Iic.compl]
      filter_upwards [hG.2.1] with x hx hxa
      exact hb x (not_le.1 hxa) hx
    · rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
      exact hb 1 (by linarith) le_rfl
  · -- the mean: `∫_{(-∞, a]} x dG ≤ G((-∞, a])`
    rw [integral_add_measure hG.2.2.restrict ((integrable_dirac (by simp)).smul_measure hGt),
      integral_smul_measure, integral_dirac, id, smul_eq_mul, mul_one,
      ← integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic a)) hG.2.2]
    have h1 : ∫ x in Set.Iic a, id x ∂G ≤ ∫ _ in Set.Iic a, (1 : ℝ) ∂G :=
      setIntegral_mono_on hG.2.2.integrableOn (integrable_const _).integrableOn measurableSet_Iic
        fun x hx ↦ by simp only [id]; linarith [Set.mem_Iic.1 hx]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    linarith

/-- [INC-P004, proof of Lemma `lem:class`, the competitor] Let `P ∈ 𝒮_r \ {δ_1}` with `r ≥ 0`,
and `G ∈ 𝒮` a competitor of mean `> μ`. Then `𝒦_inf(P, μ; ℳ_r) ≤ KL(P, G)`: the laws
`(1 - u) H + u P`, with `H` the truncation of `G` at a level `a → -∞`
(`truncate_mem_semiBoundedMomentLaws`) and `u > 0` fixed small, are competitors in `ℳ_r` at a
relative entropy at most `KL(P, G) + G((-∞, a]) + log (1/u) P((-∞, a])`. -/
lemma dInf_moment_le_klDiv {r : ℝ} (hr : 0 ≤ r) {P : Measure ℝ}
    (hP : P ∈ semiBoundedMomentLaws r \ {Measure.dirac 1}) {μ : ℝ} {G : Measure ℝ}
    (hG : G ∈ semiBoundedLaws) (hGm : μ < G[id]) :
    dInf (semiBoundedMomentLaws r \ {Measure.dirac 1}) P μ ≤ klDiv P G := by
  have := hG.1
  have hPS : P ∈ semiBoundedLaws := hP.1.1
  have := hPS.1
  have hP1 : P[id] < 1 := integral_id_lt_one_of_ne_dirac hPS hP.2
  -- the weight `u` of `P`: small enough to keep the mean above `μ`
  set d := G[id] - μ with hd
  set e := |G[id] - P[id]| with he
  have hd0 : 0 < d := sub_pos.2 hGm
  have he0 : 0 ≤ e := abs_nonneg _
  set u : ℝ≥0 := ⟨d / (2 * (e + d)), by positivity⟩ with hu
  have hur : (u : ℝ) = d / (2 * (e + d)) := rfl
  have hu0 : 0 < u := by rw [← NNReal.coe_pos, hur]; positivity
  have hu1 : u < 1 := by
    rw [← NNReal.coe_lt_coe, hur, NNReal.coe_one, div_lt_one (by positivity)]
    linarith
  have hue : (u : ℝ) * e < d := by
    rw [hur, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set L := -Real.log u with hL
  -- the level `a` of the truncation
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlim : Tendsto (fun a ↦ cdf G a + L * cdf P a) atBot (𝓝 (0 + L * 0)) :=
    (tendsto_cdf_atBot G).add ((tendsto_cdf_atBot P).const_mul L)
  rw [mul_zero, add_zero] at hlim
  obtain ⟨a, haε, ha0⟩ :=
    ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))).and
      (eventually_le_atBot 0)).exists
  rw [cdf_eq_real, cdf_eq_real] at haε
  set t : Set ℝ := Set.Iic a with ht
  obtain ⟨hHmem, hHmean⟩ := truncate_mem_semiBoundedMomentLaws hG ha0 hr
  set H := G.restrict tᶜ + G t • Measure.dirac (1 : ℝ) with hH
  have := hHmem.1.1
  have hmix := smul_add_smul_mem_semiBoundedLaws hHmem.1 hPS hu1.le
  have hmean := integral_id_smul_add_smul hHmem.1 hPS hu1.le
  have hH1 := integral_id_le_one hHmem.1
  -- the competitor `(1 - u) H + u P` is in `ℳ_r`, of mean `> μ`
  have hmem : (1 - u) • H + u • P ∈ semiBoundedMomentLaws r \ {Measure.dirac 1} := by
    refine ⟨⟨hmix, hHmem.2.smul_measure_nnreal.add_measure hP.1.2.smul_measure_nnreal⟩, ?_⟩
    intro h
    rw [Set.mem_singleton_iff.1 h, integral_dirac, id] at hmean
    have hu0' : (0 : ℝ) < u := hu0
    have hu1' : (u : ℝ) < 1 := hu1
    nlinarith [mul_nonneg (sub_nonneg.2 hu1'.le) (sub_nonneg.2 hH1),
      mul_pos hu0' (sub_pos.2 hP1)]
  have hmean' : μ < ((1 - u) • H + u • P)[id] := by
    rw [hmean]
    have hu0' : (0 : ℝ) < u := hu0
    have h1u : (0 : ℝ) ≤ 1 - u := by have : (u : ℝ) < 1 := hu1; linarith
    have hGH : (1 - (u : ℝ)) * G[id] ≤ (1 - u) * H[id] := mul_le_mul_of_nonneg_left hHmean h1u
    have hGP : (u : ℝ) * (G[id] - P[id]) ≤ u * e :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hu0'.le
    nlinarith
  refine (dInf_le hmem hmean').trans ?_
  -- the relative entropy, split at `a`
  have hGt : IsFiniteMeasure (G t • Measure.dirac (1 : ℝ)) :=
    (Measure.dirac (1 : ℝ)).smul_finite (measure_ne_top _ _)
  have hPdec : P.restrict tᶜ + P.restrict t = P := by
    rw [add_comm]
    exact Measure.restrict_add_restrict_compl measurableSet_Iic
  have hsplit : (1 - u) • H + u • P = ((1 - u) • H + u • P.restrict tᶜ) + u • P.restrict t := by
    conv_lhs => rw [← hPdec]
    rw [smul_add u (P.restrict tᶜ) (P.restrict t), add_assoc]
  have hPs : (1 - u) • P.restrict tᶜ + u • P.restrict tᶜ = P.restrict tᶜ := by
    rw [← add_smul, tsub_add_cancel_of_le hu1.le, one_smul]
  have h1 : klDiv P ((1 - u) • H + u • P) ≤
      klDiv (P.restrict tᶜ) ((1 - u) • H + u • P.restrict tᶜ) +
        klDiv (P.restrict t) (u • P.restrict t) := by
    calc klDiv P ((1 - u) • H + u • P)
        = klDiv (P.restrict tᶜ + P.restrict t)
            (((1 - u) • H + u • P.restrict tᶜ) + u • P.restrict t) := by rw [hPdec, ← hsplit]
      _ ≤ _ := klDiv_add_add_le _ _ _ _
  have h2 : klDiv (P.restrict tᶜ) ((1 - u) • H + u • P.restrict tᶜ) ≤
      klDiv (P.restrict tᶜ) H := by
    calc klDiv (P.restrict tᶜ) ((1 - u) • H + u • P.restrict tᶜ)
        = klDiv ((1 - u) • P.restrict tᶜ + u • P.restrict tᶜ)
            ((1 - u) • H + u • P.restrict tᶜ) := by rw [hPs]
      _ ≤ (1 - u : ℝ≥0) * klDiv (P.restrict tᶜ) H + u * klDiv (P.restrict tᶜ) (P.restrict tᶜ) :=
          klDiv_smul_add_smul_le _ _ _ _ _ _
      _ ≤ klDiv (P.restrict tᶜ) H := by
          rw [klDiv_self, mul_zero, add_zero]
          exact mul_le_of_le_one_left bot_le (by exact_mod_cast tsub_le_self)
  have h3 : klDiv (P.restrict tᶜ) H ≤ klDiv P G + G t := by
    have hH' : klDiv (P.restrict tᶜ) H ≤ klDiv (P.restrict tᶜ) (G.restrict tᶜ) + G t := by
      have h := klDiv_add_add_le (P.restrict tᶜ) 0 (G.restrict tᶜ) (G t • Measure.dirac (1 : ℝ))
      rw [add_zero, klDiv_zero_left, smul_apply, measure_univ, smul_eq_mul, mul_one] at h
      exact h
    refine hH'.trans ?_
    gcongr
    rw [klDiv_eq_klDiv_restrict_add_klDiv_restrict_compl P G measurableSet_Iic]
    exact le_add_self
  have h4 := klDiv_smul_self_le (P.restrict t) hu0 hu1.le
  rw [measureReal_restrict_apply_univ] at h4
  calc klDiv P ((1 - u) • H + u • P)
      ≤ klDiv P G + G t + ENNReal.ofReal (L * P.real t) := h1.trans (add_le_add (h2.trans h3) h4)
    _ = klDiv P G + ENNReal.ofReal (G.real t + L * P.real t) := by
        rw [add_assoc, ENNReal.ofReal_add measureReal_nonneg
          (mul_nonneg (by rw [hL]; exact neg_nonneg.2 (Real.log_nonpos (by positivity)
            (by exact_mod_cast hu1.le))) measureReal_nonneg), ofReal_measureReal]
    _ ≤ klDiv P G + ε := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal haε.le).trans_eq (by simp)

/-- [INC-P004, Lemma `lem:class`] Let `r ≥ 1`, `P ∈ ℳ_r` and `μ < 1`. Then
`𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)`. The inequality `≥` holds because `ℳ_r ⊆ 𝒮`; `≤` is
`dInf_moment_le_klDiv` for every competitor `G ∈ 𝒮`. The hypothesis `μ < 1` is not used. -/
theorem kinf_moment_class {r : ℝ} (hr : 1 ≤ r)
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws r \
      {MeasureTheory.Measure.dirac 1})
    {μ : ℝ} (_hμ : μ < 1) :
    LMLExplore.Bandits.dInf
        (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
        P μ =
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ :=
  le_antisymm (le_dInf_iff.2 fun _ hG hGm ↦ dInf_moment_le_klDiv (by linarith) hP hG hGm)
    (dInf_anti fun _ hQ ↦ hQ.1.1)

end Incognita.P004
