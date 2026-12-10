/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Moments
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic

/-! # P004: the primal properties of `𝒦_inf` over the semi-bounded laws

The properties of `𝒦_inf(P, μ) = dInf semiBoundedLaws P μ` (LMLExplore's `dInf`: the infimum of
`KL(P ‖ Q)` over the laws `Q ∈ 𝒮` of mean `> μ`) that follow from the primal definition, by mixing
a competitor with a point mass:

* `Incognita.P004.kinf_mono` ([INC-P004, Lemma `lem:dualfacts`(a)]): monotone in the level;
* `Incognita.P004.kinf_eq_zero_or_top` ([INC-P004, Lemma `lem:dualfacts`(b)]): `0` at or below the
  mean (at the mean when it is below `1`), `∞` from `1` on;
* `Incognita.P004.kinf_dirac_zero` ([INC-P004, Lemma `lem:dualfacts`(d)]):
  `𝒦_inf(δ_0, μ) = log (1/(1-μ))`, the library check
  `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero`;
* `Incognita.P004.kinf_shift` ([INC-P004, Lemma `lem:shift`]): shifting the level from `μ'` to
  `μ` costs at most `log ((1 - μ')/(1 - μ)) ≤ (μ - μ')/(1 - μ)`;
* `Incognita.P004.kinf_eq_inf_ge` ([INC-P004, Lemma `lem:pa-assumptions`(c)]): the same value over
  `ℳ_1 = 𝒮 \ {δ_1}` with the non-strict inequality on the mean.

The tools: a mixture `(1 - u) P + u R` of two laws of `𝒮` is in `𝒮`, with the mixed mean
(`smul_add_smul_mem_semiBoundedLaws`, `integral_id_smul_add_smul`); it costs at most
`log (1/(1 - u))` in relative entropy (`Incognita.klDiv_smul_add_smul_le_add`), which vanishes as
`u ↓ 0` (`le_of_forall_le_add_neg_log`).

The paper proves Lemma `lem:shift` through the dual formula (its Lemma `cite:HT15-thm2`); the proof
here mixes a competitor at the level `μ'` with `δ_1`, which needs no dual formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology LMLExplore.Bandits

open scoped ENNReal NNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-! ### Mixtures of semi-bounded laws -/

/-- `𝒮` is convex: the mixture `(1 - u) P + u R` of two semi-bounded laws, `u ∈ [0, 1]`, is
semi-bounded. -/
lemma smul_add_smul_mem_semiBoundedLaws {P R : Measure ℝ} (hP : P ∈ semiBoundedLaws)
    (hR : R ∈ semiBoundedLaws) {u : ℝ≥0} (hu : u ≤ 1) :
    (1 - u) • P + u • R ∈ semiBoundedLaws := by
  have := hP.1
  have := hR.1
  refine ⟨?_, ?_, hP.2.2.smul_measure_nnreal.add_measure hR.2.2.smul_measure_nnreal⟩
  · rw [ENNReal.smul_def, ENNReal.smul_def]
    exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.coe_add, tsub_add_cancel_of_le hu, ENNReal.coe_one]) P R
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hP.2.1 _, Measure.ae_smul_measure hR.2.1 _⟩

/-- The mean of the mixture `(1 - u) P + u R` of two semi-bounded laws is
`(1 - u) m(P) + u m(R)`. -/
lemma integral_id_smul_add_smul {P R : Measure ℝ} (hP : P ∈ semiBoundedLaws)
    (hR : R ∈ semiBoundedLaws) {u : ℝ≥0} (hu : u ≤ 1) :
    ((1 - u) • P + u • R)[id] = (1 - (u : ℝ)) * P[id] + u * R[id] := by
  rw [integral_add_measure hP.2.2.smul_measure_nnreal hR.2.2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def, NNReal.coe_sub hu]

/-- The mean of a semi-bounded law is at most `1`. -/
lemma integral_id_le_one {Q : Measure ℝ} (hQ : Q ∈ semiBoundedLaws) : Q[id] ≤ 1 := by
  have := hQ.1
  calc Q[id] ≤ ∫ _, (1 : ℝ) ∂Q := integral_mono_ae hQ.2.2 (integrable_const 1) hQ.2.1
    _ = 1 := by simp

/-- The cost `log (1/(1 - u))` of a mixture vanishes as `u ↓ 0`: if `a ≤ b + log (1/(1 - u))` for
every `u ∈ (0, u₀)` with `u < 1`, then `a ≤ b`. -/
lemma le_of_forall_le_add_neg_log {a b : ℝ≥0∞} {u₀ : ℝ≥0} (hu₀ : 0 < u₀)
    (h : ∀ u : ℝ≥0, 0 < u → u < u₀ → u < 1 →
      a ≤ b + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) : a ≤ b := by
  have hc : Continuous fun u : ℝ≥0 ↦ ((1 - u : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_const.sub continuous_id)
  have hlim : Tendsto (fun u : ℝ≥0 ↦ b + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)))
      (𝓝[>] 0) (𝓝 b) := by
    have hlog : ContinuousAt (fun u : ℝ≥0 ↦ -Real.log ((1 - u : ℝ≥0) : ℝ)) 0 :=
      (hc.continuousAt.log (by simp)).neg
    have h0 : ENNReal.ofReal (-Real.log ((1 - 0 : ℝ≥0) : ℝ)) = 0 := by simp
    have := ((ENNReal.continuous_ofReal.tendsto _).comp hlog.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Function.comp_def, h0] at this
    simpa using tendsto_const_nhds.add this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hu₀ one_pos)] with u hu
  exact h u hu.1 (hu.2.trans_le (min_le_left _ _)) (hu.2.trans_le (min_le_right _ _))

/-! ### The frozen statements -/

/-- [INC-P004, Lemma `lem:dualfacts`(a)] Let `P ∈ 𝒮`. If `μ' ≤ μ`, then
`𝒦_inf(P, μ') ≤ 𝒦_inf(P, μ)`: a competitor at the level `μ` is one at the level `μ'`
(`Incognita.BatchedBandits.dInf_mono`, for every class and every `P`; `hP` is not used). -/
theorem kinf_mono {P : MeasureTheory.Measure ℝ}
    (_hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ' μ : ℝ} (hμ : μ' ≤ μ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ' ≤
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ :=
  BatchedBandits.dInf_mono _ _ hμ

/-- [INC-P004, Lemma `lem:dualfacts`(b)] Let `P ∈ 𝒮`. If `m(P) > μ`, or if `m(P) = μ < 1`, then
`𝒦_inf(P, μ) = 0`. If `μ ≥ 1`, then `𝒦_inf(P, μ) = +∞`. Below the mean, `P` is a competitor; at
the mean, the mixtures `(1 - u) P + u δ_1` are competitors at a cost `log (1/(1 - u)) → 0`; from
`1` on, no law of `𝒮` has a mean above the level. -/
theorem kinf_eq_zero_or_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ} :
    ((μ < ∫ x, id x ∂P ∨ (∫ x, id x ∂P = μ ∧ μ < 1)) →
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = 0) ∧
      (1 ≤ μ → LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = ⊤) := by
  have := hP.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨hm, hμ1⟩
    · exact nonpos_iff_eq_zero.1 ((dInf_le hP h).trans_eq (klDiv_self P))
    refine nonpos_iff_eq_zero.1 (le_of_forall_le_add_neg_log one_pos fun u hu0 _ hu1 ↦ ?_)
    have h1 := dirac_mem_semiBoundedLaws (le_refl (1 : ℝ))
    have hmean : μ < ((1 - u) • P + u • Measure.dirac (1 : ℝ))[id] := by
      rw [integral_id_smul_add_smul hP h1 hu1.le, hm]
      have : (0 : ℝ) < u := hu0
      simp only [integral_dirac, id]
      nlinarith
    rw [zero_add]
    exact (dInf_le (smul_add_smul_mem_semiBoundedLaws hP h1 hu1.le) hmean).trans
      (Incognita.klDiv_le_ofReal_neg_log_smul_add_smul _ hu1)
  · exact top_le_iff.1 <| le_dInf_iff.2 fun Q hQ hm ↦
      absurd (h.trans_lt hm) (not_lt.2 (integral_id_le_one hQ))

/-- [INC-P004, Lemma `lem:dualfacts`(d)] `𝒦_inf(δ_0, μ) = log (1/(1-μ))` for `μ ∈ [0, 1)`: the
library check `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero`. -/
theorem kinf_dirac_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        (MeasureTheory.Measure.dirac 0) μ =
      ENNReal.ofReal (Real.log (1 / (1 - μ))) :=
  dInf_semiBoundedLaws_dirac_zero hμ0 hμ1

/-- [INC-P004, Lemma `lem:shift`] Let `Q ∈ 𝒮` and `μ' < μ < 1`. Then
`𝒦_inf(Q, μ) ≤ 𝒦_inf(Q, μ') + log ((1 - μ')/(1 - μ)) ≤ 𝒦_inf(Q, μ') + (μ - μ')/(1 - μ)`.
A competitor `G` at the level `μ'` gives the competitor `(1 - v) G + v δ_1` at the level `μ`, with
`v = (μ - μ')/(1 - μ')`, so `1 - v = (1 - μ)/(1 - μ')`, at the cost `log (1/(1 - v))`
(`Incognita.klDiv_smul_add_smul_le_add`); the second inequality is `log x ≤ x - 1`. The paper
compares the duals instead. -/
theorem kinf_shift {Q : MeasureTheory.Measure ℝ}
    (hQ : Q ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ' μ : ℝ} (hμ' : μ' < μ)
    (hμ : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ ≤
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ≤
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal ((μ - μ') / (1 - μ)) := by
  have := hQ.1
  have h1μ : 0 < 1 - μ := by linarith
  have h1μ' : 0 < 1 - μ' := by linarith
  refine ⟨?_, ?_⟩
  · set v : ℝ≥0 := ⟨(μ - μ') / (1 - μ'), div_nonneg (by linarith) h1μ'.le⟩ with hv
    -- the coercion of `v` to `ℝ`, by definition of `v`
    have hvr : (v : ℝ) = (μ - μ') / (1 - μ') := rfl
    have h1v : 1 - (v : ℝ) = (1 - μ) / (1 - μ') := by
      rw [hvr]
      field_simp
      ring
    have hv1 : v < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, hvr, div_lt_one h1μ']
      linarith
    have h1 := dirac_mem_semiBoundedLaws (le_refl (1 : ℝ))
    rw [← tsub_le_iff_right]
    refine le_dInf_iff.2 fun G hG hGm ↦ ?_
    have := hG.1
    rw [tsub_le_iff_right]
    have hmean : μ < ((1 - v) • G + v • Measure.dirac (1 : ℝ))[id] := by
      rw [integral_id_smul_add_smul hG h1 hv1.le]
      rw [integral_dirac, id_eq, mul_one]
      have hpos : 0 < 1 - (v : ℝ) := by rw [h1v]; positivity
      have : (1 - (v : ℝ)) * μ' + v = μ := by
        rw [h1v, hvr]
        field_simp
        ring
      nlinarith
    calc dInf semiBoundedLaws Q μ ≤ klDiv Q ((1 - v) • G + v • Measure.dirac (1 : ℝ)) :=
          dInf_le (smul_add_smul_mem_semiBoundedLaws hG h1 hv1.le) hmean
      _ ≤ klDiv Q G + ENNReal.ofReal (-Real.log ((1 - v : ℝ≥0) : ℝ)) :=
          Incognita.klDiv_smul_add_smul_le_add _ hv1
      _ = klDiv Q G + ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) := by
          rw [NNReal.coe_sub hv1.le, NNReal.coe_one, h1v, ← Real.log_inv, inv_div]
  · gcongr
    have h := Real.log_le_sub_one_of_pos (div_pos h1μ' h1μ)
    have : (1 - μ') / (1 - μ) - 1 = (μ - μ') / (1 - μ) := by
      field_simp
      ring
    linarith

/-- [INC-P004, Lemma `lem:pa-assumptions`(c)] For every `Q ∈ 𝒮` and every `μ ∈ ℝ`,
`𝒦_inf(Q, μ) = inf {KL(Q, G) : G ∈ ℳ_1, m(G) ≥ μ}`. For `≤`: a law `G ∈ ℳ_1` has `m(G) < 1`, so
the mixtures `(1 - u) G + u δ_1` have a mean above `m(G) ≥ μ`. For `≥`: a competitor `G ∈ 𝒮` with
`m(G) > μ` gives the laws `(1 - u) G + u δ_0 ∈ ℳ_1` (their mean is at most `1 - u < 1`), of mean
`(1 - u) m(G) ≥ μ` for small `u`. Both cost `log (1/(1 - u)) → 0`. The paper's case split on
`G = δ_1` is not needed. -/
theorem kinf_eq_inf_ge {Q : MeasureTheory.Measure ℝ}
    (hQ : Q ∈ Incognita.StochasticBandits.semiBoundedLaws) (μ : ℝ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ =
      ⨅ G ∈ {G | G ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
          {MeasureTheory.Measure.dirac 1} ∧ μ ≤ ∫ x, id x ∂G},
        InformationTheory.klDiv Q G := by
  have := hQ.1
  refine le_antisymm (le_iInf₂ fun G hG ↦ ?_) (le_dInf_iff.2 fun G hG hGm ↦ ?_)
  · -- `≤`: mix `G` with `δ_1`
    obtain ⟨⟨hGS, hne⟩, hGμ⟩ := hG
    have hG' : G ∈ semiBoundedLaws := semiBoundedMomentLaws_subset 1 hGS
    have := hG'.1
    have hG1 : G[id] < 1 := integral_id_lt_one_of_ne_dirac hG' hne
    have h1 := dirac_mem_semiBoundedLaws (le_refl (1 : ℝ))
    refine le_of_forall_le_add_neg_log one_pos fun u hu0 _ hu1 ↦ ?_
    have hmean : μ < ((1 - u) • G + u • Measure.dirac (1 : ℝ))[id] := by
      rw [integral_id_smul_add_smul hG' h1 hu1.le]
      have : (0 : ℝ) < u := hu0
      rw [integral_dirac, id_eq]
      nlinarith
    exact (dInf_le (smul_add_smul_mem_semiBoundedLaws hG' h1 hu1.le) hmean).trans
      (Incognita.klDiv_smul_add_smul_le_add _ hu1)
  · -- `≥`: mix `G` with `δ_0`
    have := hG.1
    have h0 := dirac_mem_semiBoundedLaws (zero_le_one' ℝ)
    have hpos : 0 < (G[id] - μ) / (|G[id]| + 1) :=
      div_pos (sub_pos.2 hGm) (by positivity)
    refine le_of_forall_le_add_neg_log (u₀ := ⟨_, hpos.le⟩) hpos fun u hu0 huu₀ hu1 ↦ ?_
    have hu0' : (0 : ℝ) < u := hu0
    have huu₀' : (u : ℝ) < (G[id] - μ) / (|G[id]| + 1) := huu₀
    have hu1' : (u : ℝ) < 1 := hu1
    have hmix := smul_add_smul_mem_semiBoundedLaws hG h0 hu1.le
    have hmean : ((1 - u) • G + u • Measure.dirac (0 : ℝ))[id] = (1 - (u : ℝ)) * G[id] := by
      rw [integral_id_smul_add_smul hG h0 hu1.le]
      simp
    have hmem : (1 - u) • G + u • Measure.dirac (0 : ℝ) ∈
        {G | G ∈ semiBoundedMomentLaws 1 \ {Measure.dirac 1} ∧ μ ≤ ∫ x, id x ∂G} := by
      refine ⟨⟨semiBoundedMomentLaws_one ▸ hmix, fun h ↦ ?_⟩, ?_⟩
      · -- the mixture has mean at most `1 - u < 1`, unlike `δ_1`
        have h' : ((1 - u) • G + u • Measure.dirac (0 : ℝ))[id] = 1 := by
          rw [Set.mem_singleton_iff.1 h]
          simp
        have := integral_id_le_one hG
        rw [hmean] at h'
        nlinarith
      · rw [hmean]
        have hlt : (u : ℝ) * (|G[id]| + 1) < G[id] - μ := (lt_div_iff₀ (by positivity)).1 huu₀'
        nlinarith [le_abs_self (G[id]), neg_abs_le (G[id])]
    exact (iInf₂_le _ hmem).trans (Incognita.klDiv_smul_add_smul_le_add _ hu1)

end Incognita.P004
