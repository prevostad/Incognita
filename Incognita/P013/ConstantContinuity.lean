/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Gain

/-! # P013: continuity of the constant in the source ratio

[INC-P013, Lemma `lem:D-cont`]. For `μ_a < μ⋆ < 1`, the constant `c ↦ D_a(c)` is continuous and
nonincreasing on `[0, ∞)`.

The programme `c ↦ J_a(x, c)` is continuous on `[0, ∞)`: it is lower semicontinuous by Lemma
`lem:lsc-unit`, and upper semicontinuous because it is an infimum of functions of `c` that are
continuous where they are finite. Only `c = 0` needs care, as a pair with `KL(ν'_a, Q') = ∞` then
has a finite cost: the pair `(Q, Q')` is replaced by `(S, S)`, where `S` is a mixture of `Q`, with a
weight close to `1`, and of a law of mean at least `μ⋆` that charges `ν'_a`
(`exists_mix_klDiv_lt`). The constant is the first crossing of the level `1`, and the crossing is
strict (Lemma `lem:D-limit`), so its continuity follows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

variable {𝓕 : Set (ℝ → ℝ)} {l μ : ℝ} {P P' : ProbabilityMeasure ℝ}

/-- `-log (1 - u) → 0` as `u → 0`, for weights in `ℝ≥0`. -/
lemma tendsto_ofReal_neg_log_one_sub :
    Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun u : ℝ≥0 ↦ ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.neg (ContinuousAt.log
      (NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).continuousAt (by simp)))
  simpa [ContinuousAt] using h

/-- [INC-P013, proof of Lemma `lem:D-cont`, Step 1] For `μ < 1`, a law `Q` of mean at least `μ` is
replaced by a law `S` of mean at least `μ` whose divergence from `P` is almost that of `Q`, and
whose divergence from `P'` is finite. -/
lemma exists_mix_klDiv_lt (hP' : P' ∈ unitIntervalLaws) (hμ1 : μ < 1)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (P : ProbabilityMeasure ℝ) (x : ℝ) {b : ℝ≥0∞}
    (hb : ENNReal.ofReal x * klDiv (P : Measure ℝ) Q < b) :
    ∃ S ∈ unitIntervalLaws, μ ≤ (S : Measure ℝ)[id] ∧
      ENNReal.ofReal x * klDiv (P : Measure ℝ) S < b ∧ klDiv (P' : Measure ℝ) S ≠ ∞ := by
  -- a law `R` of mean at least `μ` with `KL(P', R) < ∞`
  obtain ⟨R, hR, hRμ, hRK⟩ := exists_klDiv_eq_kInfUpper (μ := μ) P' hμ1.le
  have hRtop : klDiv (P' : Measure ℝ) R ≠ ∞ :=
    hRK.trans_ne (kInfUpper_unitIntervalLaws_lt_top hP' hμ1).ne
  have hlim : Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal x * klDiv (P : Measure ℝ) Q +
      ENNReal.ofReal x * ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal x * klDiv (P : Measure ℝ) Q + ENNReal.ofReal x * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      (tendsto_ofReal_neg_log_one_sub.mono_left nhdsWithin_le_nhds) (.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hlim
  obtain ⟨u, hu, hu0, hu1⟩ := ((hlim.eventually_lt_const hb).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ≥0)))).exists
  obtain ⟨S, hS, hSeq, hSm⟩ := exists_mem_unitIntervalLaws_mix hQ hR (tsub_add_cancel_of_le hu1.le)
  refine ⟨S, hS, ?_, lt_of_le_of_lt ?_ hu, ?_⟩
  · have h1 : ((1 - u : ℝ≥0) : ℝ) + u = 1 := by exact_mod_cast tsub_add_cancel_of_le hu1.le
    rw [hSm]
    nlinarith [(1 - u : ℝ≥0).coe_nonneg, u.coe_nonneg]
  · rw [← mul_add, hSeq]
    gcongr
    exact klDiv_smul_add_smul_le_add (R : Measure ℝ) hu1
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hRtop, ENNReal.ofReal_ne_top⟩)
      (klDiv_le_add_ofReal_neg_log_of_smul_le (c := u) hu0 ?_)
    rw [hSeq]
    exact Measure.le_add_left le_rfl

/-- [INC-P013, proof of Lemma `lem:D-cont`, Step 1] The programme is continuous in the weight of the
source on `[0, ∞)`. -/
lemma continuousOn_unitProgramme (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hl : 0 ≤ l)
    (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws) (hμ1 : μ < 1) (x : ℝ) :
    ContinuousOn (fun c ↦ unitProgramme 𝓕 l P P' μ x c) (Set.Ici 0) := by
  intro c₀ hc₀
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Tendsto (fun c : ℝ ↦ ((P, P', c, μ) :
        ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ)) (𝓝[Set.Ici 0] c₀)
        (𝓝[unitIntervalLaws ×ˢ unitIntervalLaws ×ˢ Set.Ici 0 ×ˢ Set.univ] (P, P', c₀, μ)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)),
        eventually_mem_nhdsWithin.mono fun c hc ↦ ⟨hP, hP', hc, trivial⟩⟩
    exact hlim.eventually (lowerSemicontinuousOn_unitProgramme h𝓕 l x (P, P', c₀, μ)
      ⟨hP, hP', hc₀, trivial⟩ b hb)
  · -- an alternative pair of cost less than `b` at `c₀`, with a finite source divergence
    obtain ⟨p, hp, hpb, hfin⟩ : ∃ p ∈ unitAltPairs 𝓕 l μ,
        ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
          ENNReal.ofReal c₀ * klDiv (P' : Measure ℝ) p.2 < b ∧
        klDiv (P' : Measure ℝ) p.2 ≠ ∞ := by
      obtain ⟨p, hp, hpb⟩ := by simpa only [unitProgramme, iInf_lt_iff, exists_prop] using hb
      by_cases hfin : klDiv (P' : Measure ℝ) p.2 = ∞
      · rcases (Set.mem_Ici.1 hc₀).eq_or_lt with rfl | hc
        · rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hpb
          obtain ⟨S, hS, hSμ, hSb, hSfin⟩ := exists_mix_klDiv_lt hP' hμ1 hp.1 hp.2.2.1 P x hpb
          exact ⟨(S, S), ⟨hS, hS, hSμ, (unitIpm_self 𝓕 S).trans_le hl⟩, by simpa using hSb, hSfin⟩
        · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', add_top] at hpb
          exact absurd hpb not_top_lt
      · exact ⟨p, hp, hpb, hfin⟩
    have hlim : Tendsto (fun c : ℝ ↦ ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
        ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2) (𝓝[Set.Ici 0] c₀)
        (𝓝 (ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
          ENNReal.ofReal c₀ * klDiv (P' : Measure ℝ) p.2)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (.inr hfin))
    exact (hlim.eventually_lt_const hpb).mono fun c hc ↦ (iInf₂_le p hp).trans_lt hc

/-- [INC-P013, Lemma `lem:D-cont`] For `μ_a < μ⋆ < 1`, `c ↦ D_a(c)` is continuous and nonincreasing
on `[0, ∞)`. -/
theorem constant_continuous {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) :
    ContinuousOn (fun c ↦ unitDriftConstant 𝓕 l P P' μ c) (Set.Ici 0) ∧
      AntitoneOn (fun c ↦ unitDriftConstant 𝓕 l P P' μ c) (Set.Ici 0) := by
  have hne := nonempty_setOf_one_le_unitProgramme 𝓕 l (P' : Measure ℝ) hP hμ hμ1.le
  refine ⟨fun c₀ hc₀ ↦ tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun c _ c' _ hcc' ↦
    csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ (hne c) fun x hx ↦
      ⟨hx.1, hx.2.trans (unitProgramme_mono 𝓕 l P P' μ le_rfl hcc')⟩⟩
  · -- a level `x` between `b` and `D_a(c₀)` is not crossed at `c₀`, hence not nearby
    obtain ⟨x, hbx, hx⟩ := exists_between hb
    rcases le_or_gt x 0 with hx0 | hx0
    · exact .of_forall fun c ↦ (hbx.trans_le hx0).trans_le (Real.sInf_nonneg fun y hy ↦ hy.1.le)
    have hlt : unitProgramme 𝓕 l P P' μ x c₀ < 1 := by
      by_contra! h
      exact (unitDriftConstant_le hx0 h).not_gt hx
    filter_upwards [(continuousOn_unitProgramme h𝓕 hl.le hP hP' hμ1 x c₀ hc₀).eventually_lt_const
      hlt] with c hc
    refine hbx.trans_le (le_csInf (hne c) fun y hy ↦ ?_)
    by_contra! hyx
    exact (hy.2.trans (unitProgramme_mono 𝓕 l P P' μ hyx.le le_rfl)).not_gt hc
  · -- a level `x` between `D_a(c₀)` and `b` is strictly crossed at `c₀`, hence crossed nearby
    obtain ⟨x, hx, hxb⟩ := exists_between hb
    have hx0 : 0 < x := (Real.sInf_nonneg fun y (hy : 0 < y ∧ _) ↦ hy.1.le).trans_lt hx
    filter_upwards [(continuousOn_unitProgramme h𝓕 hl.le hP hP' hμ1 x c₀ hc₀).eventually_const_lt
      (one_lt_unitProgramme 𝓕 l P' hP hμ hμ1.le hx)] with c hc
    exact (unitDriftConstant_le hx0 hc.le).trans_lt hxb

end Incognita.P013
