/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.KInf

/-! # P000, `lem:tilts`: boundary tilts and their mixtures

Proofs of the two frozen statements of [INC-P000, Lemma `lem:tilts`], each with exactly the type of
`Incognita.Statements.P000.<name>`:

* `Incognita.P000.boundary_tilts_kl` [INC-P000, Lemma `lem:tilts`(a)]: the infimum of `KL(ν_a, G)`
  over boundary tilts `G` of `ν_a` equals `d_a = 𝒦_inf(ν_a, m⋆)`, with `KL(ν_a, G) ≥ d_a > 0` for
  every boundary tilt `G`. Built from `exists_isMaxOn_dual` and `ofReal_dual_le_dInf` of
  `Incognita.BatchedBandits.KInf.Dual`.
* `Incognita.P000.boundary_tilts_mix` [INC-P000, Lemma `lem:tilts`(b)]: for a boundary tilt `G` and
  `s ∈ (0, 1)`, the mixtures `ρ⁻ = (1 - s) G + s δ_0` and `ρ⁺ = (1 - s) G + s δ_1` satisfy
  `E_(ρ⁻)[X] < m⋆ < E_(ρ⁺)[X] < 1`, absolute continuity with uniformly bounded log-densities, and
  `KL(ν_a, ρ) ≤ KL(ν_a, G) + log (1 / (1 - s))`, `KL(G, ρ) ≤ log (1 / (1 - s))`.

The hypothesis `K ≥ 2` is not used in either proof and is named `_hK`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits
open Incognita.BatchedBandits
open scoped ENNReal NNReal

namespace Incognita.P000

/-- A boundary tilt constructed from a dual maximiser `lam ∈ [0, 1/(1 - μ))` with `D_lam ≤ 0`:
for `D_denom = (1 - μ) + (-D_lam) (1 - lam (1 - μ))`, `r = (1 - μ) / D_denom` and
`c = (-D_lam) / D_denom`, the law `G = (r / (1 - lam (x - μ))) P + c δ_1` is on `[0, 1]` with
exact mean `μ`, density bounded above and below by positive constants, and
`KL(P ‖ G) ≤ E_P[log (1 - lam (X - μ))] - log r`. -/
private lemma exists_boundary_tilt_of_dual {P : Measure ℝ} (hP : P ∈ unitLaws) {μ lam : ℝ}
    (hμ1 : μ < 1) (hl0 : 0 ≤ lam) (hl1 : lam * (1 - μ) < 1)
    (hDle : ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P ≤ 0) :
    ∃ G ∈ unitLaws, ∫ x, x ∂G = μ ∧
      (∃ (h : ℝ → ℝ≥0∞) (cG : ℝ≥0∞) (C : ℝ), Measurable h ∧
        G = P.withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) ∧
      klDiv P G ≤ ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) +
        ENNReal.ofReal ((-(∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P)) *
          (1 - lam * (1 - μ)) / (1 - μ)) := by
  have := hP.1
  set D := ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P with hDdef
  set c₀ := 1 - lam * (1 - μ) with hc₀
  have h1μ : 0 < 1 - μ := by linarith
  have hc₀0 : 0 < c₀ := by linarith
  set Dden := (1 - μ) + (-D) * c₀ with hDden
  have hDden0 : 0 < Dden := by nlinarith
  set r := (1 - μ) / Dden with hr
  have hr0 : 0 < r := div_pos h1μ hDden0
  have hden : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ 1 - lam * (x - μ) ∧ 1 - lam * (x - μ) ≤ 1 + lam * μ := fun _ hx ↦
    one_sub_mul_sub_bounds hl0 hx
  have h1lm : 0 < 1 + lam * μ := by nlinarith
  set g : ℝ → ℝ := fun x ↦ r / (1 - lam * (x - μ)) with hg
  have hgm : Measurable g := by simp only [hg]; fun_prop
  have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x := fun x hx ↦
    div_pos hr0 (hc₀0.trans_le (hden x hx).1)
  have hgl : ∀ x ∈ Set.Icc (0 : ℝ) 1, r / (1 + lam * μ) ≤ g x := fun x hx ↦
    div_le_div_of_nonneg_left hr0.le (hc₀0.trans_le (hden x hx).1) (hden x hx).2
  have hgu : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ r / c₀ := fun x hx ↦
    div_le_div_of_nonneg_left hr0.le hc₀0 (hden x hx).1
  have hgi : Integrable g P := integrable_of_abs_le_of_mem_unitLaws hP hgm (r / c₀) fun x hx ↦ by
    rw [abs_of_pos (hg0 x hx)]; exact hgu x hx
  have hDi : Integrable (fun x ↦ (x - μ) / (1 - lam * (x - μ))) P :=
    integrable_sub_div_one_sub_mul_sub hP hl0 hl1
  -- `E_P[g] = r (1 + lam D)`
  have hgid : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      g x = r + (r * lam) * ((x - μ) / (1 - lam * (x - μ))) := by
    intro x hx
    have hpos := hc₀0.trans_le (hden x hx).1
    simp only [hg]
    field_simp
    ring
  have hEg : ∫ x, g x ∂P = r * (1 + lam * D) := by
    rw [integral_congr_ae (hP.2.mono fun x hx ↦ hgid x hx),
      integral_add (integrable_const _) (hDi.const_mul _),
      integral_const, integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hEg0 : 0 ≤ r * (1 + lam * D) := by
    rw [← hEg]
    exact integral_nonneg_of_ae (hP.2.mono fun x hx ↦ (hg0 x hx).le)
  -- The measure `G = g P + c δ_1` with `c = (-D) / Dden`
  set fN : ℝ → ℝ≥0 := fun x ↦ (g x).toNNReal with hfN
  have hfNm : Measurable fN := hgm.real_toNNReal
  set R := P.withDensity (fun x ↦ (fN x : ℝ≥0∞)) with hR
  set c := (-D) / Dden with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hDden0.le
  set G := R + ENNReal.ofReal c • Measure.dirac (1 : ℝ) with hG
  have hRuniv : R Set.univ = ENNReal.ofReal (r * (1 + lam * D)) := by
    rw [hR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hEg,
      ofReal_integral_eq_lintegral_ofReal hgi (hP.2.mono fun x hx ↦ (hg0 x hx).le)]
    simp only [hfN, ENNReal.ofReal]
  have hmass : r * (1 + lam * D) + c = 1 := by
    have hne : Dden ≠ 0 := hDden0.ne'
    rw [hr, hc]
    field_simp [hne]
    rw [hDden, hc₀]
    ring
  have hGuniv : G Set.univ = 1 := by
    rw [hG, add_apply, smul_apply, hRuniv, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hEg0 hc0, hmass, ENNReal.ofReal_one]
  have hGprob : IsProbabilityMeasure G := ⟨hGuniv⟩
  have hRfin : IsFiniteMeasure R := ⟨by rw [hRuniv]; exact ENNReal.ofReal_lt_top⟩
  have hGunit : G ∈ unitLaws := by
    refine ⟨hGprob, ?_⟩
    rw [hG, ae_add_measure_iff]
    exact ⟨(withDensity_absolutelyContinuous P _).ae_le hP.2, Measure.ae_smul_measure
      ((ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩) _⟩
  refine ⟨G, hGunit, ?_, ?_, ?_⟩
  · -- exact mean `μ`
    have hRi : Integrable (fun x : ℝ ↦ x) R := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable 1
        ((withDensity_absolutelyContinuous P _).ae_le (hP.2.mono fun x hx ↦ ?_))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩
    have hdi : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal c • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hG, integral_add_measure hRi hdi, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hc0, hR, integral_withDensity_eq_integral_smul hfNm]
    have hpt : ∀ᵐ x ∂P, fN x • x = r * ((x - μ) / (1 - lam * (x - μ))) + μ * g x := by
      filter_upwards [hP.2] with x hx
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg0 x hx).le]
      simp only [hg]
      ring
    rw [integral_congr_ae hpt, integral_add (hDi.const_mul r) (hgi.const_mul μ),
      integral_const_mul, integral_const_mul, hEg]
    have hne : Dden ≠ 0 := hDden0.ne'
    simp only [smul_eq_mul, mul_one, hr, hc, ← hDdef]
    field_simp [hne]
    rw [hDden, hc₀]
    ring
  · -- boundary tilt form with bounded density
    set C := max (-Real.log (r / (1 + lam * μ))) (Real.log (r / c₀)) with hC
    refine ⟨fun x ↦ (fN x : ℝ≥0∞), ENNReal.ofReal c, C, hfNm.coe_nnreal_ennreal, rfl, ?_⟩
    filter_upwards [hP.2] with x hx
    have hlow : Real.exp (-C) ≤ g x := by
      have h1 : -C ≤ Real.log (r / (1 + lam * μ)) := by
        linarith [le_max_left (-Real.log (r / (1 + lam * μ))) (Real.log (r / c₀))]
      calc Real.exp (-C) ≤ Real.exp (Real.log (r / (1 + lam * μ))) := Real.exp_le_exp.mpr h1
        _ = r / (1 + lam * μ) := Real.exp_log (div_pos hr0 h1lm)
        _ ≤ g x := hgl x hx
    have hhigh : g x ≤ Real.exp C := by
      have h1 : Real.log (r / c₀) ≤ C := le_max_right _ _
      calc g x ≤ r / c₀ := hgu x hx
        _ = Real.exp (Real.log (r / c₀)) := (Real.exp_log (div_pos hr0 hc₀0)).symm
        _ ≤ Real.exp C := Real.exp_le_exp.mpr h1
    change ENNReal.ofReal (Real.exp (-C)) ≤ ENNReal.ofReal (g x) ∧
      ENNReal.ofReal (g x) ≤ ENNReal.ofReal (Real.exp C)
    exact ⟨ENNReal.ofReal_le_ofReal hlow, ENNReal.ofReal_le_ofReal hhigh⟩
  · -- relative entropy bound
    have hfN0 : ∀ᵐ x ∂P, fN x ≠ 0 := by
      filter_upwards [hP.2] with x hx
      simp only [hfN, ne_eq, Real.toNNReal_eq_zero, not_le]
      exact hg0 x hx
    have hRG : R ≤ G := Measure.le_add_right le_rfl
    have hPG : P ≪ G := (withDensity_absolutelyContinuous' hfNm.coe_nnreal_ennreal.aemeasurable
      (hfN0.mono fun x hx ↦ ENNReal.coe_ne_zero.mpr hx)).trans
      (Measure.absolutelyContinuous_of_le hRG)
    have hllr : ∀ᵐ x ∂P, llr P G x ≤ Real.log (1 - lam * (x - μ)) - Real.log r := by
      filter_upwards [ae_llr_le_neg_log_of_withDensity_le hfNm hfN0 hRG, hP.2] with x hx hxI
      rw [hfN, Real.coe_toNNReal _ (hg0 x hxI).le, hg,
        Real.log_div hr0.ne' (hc₀0.trans_le (hden x hxI).1).ne'] at hx
      linarith
    have hlogi : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P :=
      integrable_log_one_sub_mul_sub hP hl0 hl1
    have hintG : Integrable (llr P G) P :=
      TauCeti.integrable_llr_of_ae_le hPG (hlogi.sub (integrable_const _)) hllr
    rw [klDiv_of_ac_of_integrable hPG hintG]
    simp only [probReal_univ, add_sub_cancel_right]
    have hneglog : -Real.log r ≤ (-D) * c₀ / (1 - μ) := by
      rw [hr, ← Real.log_inv, inv_div, hDden, add_div, div_self h1μ.ne']
      have hpos : 0 < 1 + (-D) * c₀ / (1 - μ) := by
        have : 0 ≤ -D := by linarith
        positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    calc ENNReal.ofReal (∫ x, llr P G x ∂P)
        ≤ ENNReal.ofReal (∫ x, (Real.log (1 - lam * (x - μ)) - Real.log r) ∂P) :=
          ENNReal.ofReal_le_ofReal (integral_mono_ae hintG (hlogi.sub (integrable_const _)) hllr)
      _ = ENNReal.ofReal ((∫ x, Real.log (1 - lam * (x - μ)) ∂P) + (-Real.log r)) := by
          rw [integral_sub hlogi (integrable_const _), integral_const, probReal_univ, one_smul,
            sub_eq_add_neg]
      _ ≤ ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) +
            ENNReal.ofReal (-Real.log r) := ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr

/-- [INC-P000, Lemma `lem:tilts`(a)] Let `ν ∈ 𝒫` and let `a` be a sub-optimal arm. The infimum of
`KL(ν_a, G)` over boundary tilts `G` of `ν_a` equals `d_a = 𝒦_inf(ν_a, m⋆)`, with
`KL(ν_a, G) ≥ d_a > 0` for every boundary tilt `G`. The hypothesis `K ≥ 2` is not used. -/
theorem boundary_tilts_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    (⨅ G ∈ {G : MeasureTheory.Measure ℝ | G ∈ Incognita.BatchedBandits.unitLaws ∧
        ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) ∧
        ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
          G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
          ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)},
        InformationTheory.klDiv (ν a) G) =
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b)) ∧
    (∀ G : MeasureTheory.Measure ℝ, G ∈ Incognita.BatchedBandits.unitLaws →
        ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) →
        (∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
          G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
          ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b)) ≤
          InformationTheory.klDiv (ν a) G) ∧
    0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b)) := by
  set P := ν a with hP_def
  set m := ⨆ b, ∫ y, id y ∂(ν b) with hm_def
  have hP : P ∈ unitLaws := hν.1 a
  have := hP.1
  have hm1 : m < 1 := hν.2
  have hma : P[id] < m := by
    have := ha
    rw [Bandits.gap] at this
    change 0 < m - P[id] at this
    linarith
  have hpIcc := integral_id_mem_Icc_of_mem_unitLaws hP
  have hm0 : 0 < m := hpIcc.1.trans_lt hma
  have hge : ∀ G : Measure ℝ, G ∈ unitLaws → ∫ x, x ∂G = m →
      (∃ (h : ℝ → ℝ≥0∞) (cG : ℝ≥0∞) (C : ℝ), Measurable h ∧
        G = P.withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) →
      dInf unitLaws P m ≤ klDiv P G := fun G hG hGm _ ↦
    dInf_unitLaws_le_klDiv_of_le hP hG hm1 hGm.ge
  refine ⟨le_antisymm ?_ (le_iInf₂ fun G hG ↦ hge G hG.1 hG.2.1 hG.2.2), hge, ?_⟩
  · -- `⨅ ≤ dInf`: for every `ε > 0`, construct a boundary tilt from a dual maximiser on `[0, b]`
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < ε := hε
    have h1m : 0 < 1 - m := by linarith
    set s := min (1 / 2) ((ε : ℝ) * (1 - m) / (m + 1)) with hs_def
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set b := (1 - s) / (1 - m) with hb_def
    have hbs : b * (1 - m) = 1 - s := div_mul_cancel₀ _ h1m.ne'
    have hb0 : 0 ≤ b := div_nonneg (by linarith) h1m.le
    have hb1 : b * (1 - m) < 1 := by rw [hbs]; linarith
    obtain ⟨lam, hlam, _, hDle, hDeq⟩ := exists_isMaxOn_dual hP hm0.le hm1 hb0 hb1 hma.le
    have hl1 : lam * (1 - m) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlam.2 h1m.le) hb1
    obtain ⟨G, hGunit, hGmean, hGtilt, hGkl⟩ :=
      exists_boundary_tilt_of_dual hP hm1 hlam.1 hl1 hDle
    set D := ∫ x, (x - m) / (1 - lam * (x - m)) ∂P with hD_def
    have hrem : (-D) * (1 - lam * (1 - m)) / (1 - m) ≤ (ε : ℝ) := by
      rcases hlam.2.lt_or_eq with hlt | heq
      · rw [hDeq hlt]
        simp [hε'.le]
      · have hDge : -m ≤ D := by
          have hi := integrable_sub_div_one_sub_mul_sub hP hlam.1 hl1
          calc -m = ∫ _x, -m ∂P := by simp
            _ ≤ D := integral_mono_ae (integrable_const _) hi (hP.2.mono fun x hx ↦ by
                by_cases hxm : x < m
                · have hpos : 1 ≤ 1 - lam * (x - m) := by nlinarith [hlam.1]
                  rw [le_div_iff₀ (by linarith)]
                  nlinarith [hx.1]
                · exact (neg_nonpos.mpr hm0.le).trans
                    (div_nonneg (by linarith) (by nlinarith [hx.2])))
        have hc0 : 1 - lam * (1 - m) = s := by rw [heq, hbs]; ring
        rw [hc0, div_le_iff₀ h1m]
        have hsε : s ≤ (ε : ℝ) * (1 - m) / (m + 1) := min_le_right _ _
        have hsm : s * (m + 1) ≤ (ε : ℝ) * (1 - m) := (le_div_iff₀ (by positivity)).mp hsε
        nlinarith [hDge, hs0]
    have hbi : (⨅ G ∈ {G : Measure ℝ | G ∈ unitLaws ∧ ∫ x, x ∂G = m ∧
          ∃ (h : ℝ → ℝ≥0∞) (cG : ℝ≥0∞) (C : ℝ), Measurable h ∧
            G = P.withDensity h + cG • Measure.dirac 1 ∧
            ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧
              h y ≤ ENNReal.ofReal (Real.exp C)}, klDiv P G) ≤ klDiv P G :=
      biInf_le (fun G ↦ klDiv P G) ⟨hGunit, hGmean, hGtilt⟩
    refine hbi.trans (hGkl.trans ?_)
    calc ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - m)) ∂P) +
          ENNReal.ofReal ((-D) * (1 - lam * (1 - m)) / (1 - m))
        ≤ dInf unitLaws P m + ENNReal.ofReal (ε : ℝ) :=
          add_le_add (ofReal_dual_le_dInf hP hlam.1 hl1) (ENNReal.ofReal_le_ofReal hrem)
      _ = dInf unitLaws P m + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
  · -- `0 < dInf unitLaws P m`
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (P[id] - m) ^ 2) :=
      ENNReal.ofReal_pos.mpr (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hma.ne)))
    exact hpos.trans_le ((ofReal_two_mul_sq_le_klBer hpIcc ⟨hm0.le, hm1.le⟩).trans
      (klBer_le_dInf_unitLaws hP hma.le))

/-- If `μ`, `ρ` are probability measures on `ℝ` with `a • μ ≤ ρ` (`a > 0`) and
`ρ.restrict Sᶜ ≤ M • μ.restrict Sᶜ` (`M > 0`) off a finite set `S`, then `log (dμ/dρ)` takes its
values `μ`-almost surely in a bounded interval. -/
private lemma exists_ae_log_rnDeriv_mem_Icc {μ ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hle : ENNReal.ofReal a • μ ≤ ρ) (S : Finset ℝ)
    (hge : ρ.restrict (S : Set ℝ)ᶜ ≤ ENNReal.ofReal M • μ.restrict (S : Set ℝ)ᶜ) :
    ∃ l u : ℝ, ∀ᵐ y ∂μ, Real.log (μ.rnDeriv ρ y).toReal ∈ Set.Icc l u := by
  have haN : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
  have hle' : a.toNNReal • μ ≤ ρ := by
    simpa only [ENNReal.smul_def, ENNReal.ofReal] using hle
  have hμρ : μ ≪ ρ :=
    (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr haN.ne')).trans
      (Measure.absolutelyContinuous_of_le (by rwa [← ENNReal.smul_def]))
  -- Upper bound `log (dμ/dρ) ≤ -log a` `μ`-a.e.
  have hupper : ∀ᵐ y ∂μ, Real.log (μ.rnDeriv ρ y).toReal ≤ -Real.log a := by
    filter_upwards [ae_llr_le_neg_log_of_smul_le haN hle'] with y hy
    rwa [llr_def, Real.coe_toNNReal a ha.le] at hy
  -- Lower bound off `S`: `M⁻¹ ≤ dμ/dρ` `ρ`-a.e. on `Sᶜ`
  have hoff_ρ : ∀ᵐ y ∂ρ, y ∈ (S : Set ℝ)ᶜ → ENNReal.ofReal M⁻¹ ≤ μ.rnDeriv ρ y := by
    set c := ENNReal.ofReal M⁻¹ with hc
    set A := (S : Set ℝ)ᶜ ∩ {y | μ.rnDeriv ρ y < c} with hA_def
    have hAm : MeasurableSet A :=
      S.finite_toSet.measurableSet.compl.inter
        (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
    have hA0 : ρ A = 0 := by
      by_contra hAne
      have hsub : A ⊆ (S : Set ℝ)ᶜ := Set.inter_subset_left
      have hρA : ρ A ≤ ENNReal.ofReal M * μ A := by
        have h1 := Measure.le_iff'.mp hge A
        simp only [Measure.restrict_apply hAm, Set.inter_eq_left.mpr hsub, smul_apply,
          smul_eq_mul] at h1
        exact h1
      have hmul : c * ρ A ≤ μ A := by
        calc c * ρ A ≤ c * (ENNReal.ofReal M * μ A) := by gcongr
          _ = (c * ENNReal.ofReal M) * μ A := (mul_assoc _ _ _).symm
          _ = μ A := by
              rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le), inv_mul_cancel₀ hM.ne',
                ENNReal.ofReal_one, one_mul]
      have hμA : μ A = ∫⁻ y in A, μ.rnDeriv ρ y ∂ρ := (Measure.setLIntegral_rnDeriv hμρ A).symm
      have hsplit : ∫⁻ y in A, μ.rnDeriv ρ y ∂ρ + ∫⁻ y in A, (c - μ.rnDeriv ρ y) ∂ρ = c * ρ A := by
        rw [← lintegral_add_left (Measure.measurable_rnDeriv _ _)]
        calc ∫⁻ y in A, (μ.rnDeriv ρ y + (c - μ.rnDeriv ρ y)) ∂ρ
            = ∫⁻ _y in A, c ∂ρ := setLIntegral_congr_fun hAm fun y hy ↦
                add_tsub_cancel_of_le hy.2.le
          _ = c * ρ A := setLIntegral_const A c
      have hcρ_ne : c * ρ A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ A)
      have hdiff0 : ∫⁻ y in A, (c - μ.rnDeriv ρ y) ∂ρ = 0 := by
        have h1 : c * ρ A + ∫⁻ y in A, (c - μ.rnDeriv ρ y) ∂ρ ≤ c * ρ A + 0 := by
          rw [add_zero]
          calc c * ρ A + ∫⁻ y in A, (c - μ.rnDeriv ρ y) ∂ρ
              ≤ ∫⁻ y in A, μ.rnDeriv ρ y ∂ρ + ∫⁻ y in A, (c - μ.rnDeriv ρ y) ∂ρ := by
                gcongr; rwa [← hμA]
            _ = c * ρ A := hsplit
        exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hcρ_ne h1)
      have hpos_ae := (setLIntegral_eq_zero_iff hAm
        (measurable_const.sub (Measure.measurable_rnDeriv _ _))).mp hdiff0
      have hzero : ρ A = 0 := by
        refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hpos_ae)
        simp only [Set.mem_ofPred_eq, not_imp]
        exact ⟨hy, tsub_pos_of_lt hy.2 |>.ne'⟩
      exact hAne hzero
    exact (ae_iff.mpr (by
      have : {y | ¬(y ∈ (S : Set ℝ)ᶜ → c ≤ μ.rnDeriv ρ y)} = A := by
        ext y; simp [A]
      rw [this, hA0]))
  -- Positive lower bound on `μ`-atoms in `S`
  set bnd : ℝ := S.fold min M⁻¹ (fun x ↦ if μ {x} = 0 then M⁻¹ else (μ {x}).toReal) with hbnd_def
  have hbnd_pos : 0 < bnd := by
    have hfold : ∀ (T : Finset ℝ),
        0 < T.fold min M⁻¹ (fun x ↦ if μ {x} = 0 then M⁻¹ else (μ {x}).toReal) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using inv_pos.mpr hM
      | insert x T hx ih =>
        rw [Finset.fold_insert hx]
        refine lt_min ?_ ih
        split_ifs with h0
        · exact inv_pos.mpr hM
        · exact ENNReal.toReal_pos h0 (measure_ne_top μ _)
    exact hfold S
  have hbnd_le_inv : bnd ≤ M⁻¹ := by
    have hfold : ∀ (T : Finset ℝ),
        T.fold min M⁻¹ (fun x ↦ if μ {x} = 0 then M⁻¹ else (μ {x}).toReal) ≤ M⁻¹ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert x T hx ih =>
        rw [Finset.fold_insert hx]
        exact (min_le_right _ _).trans ih
    exact hfold S
  have hbnd_le_atom : ∀ x ∈ S, μ {x} ≠ 0 → bnd ≤ (μ {x}).toReal := by
    intro x hxS hx0
    have hfold : ∀ (T : Finset ℝ), x ∈ T →
        T.fold min M⁻¹ (fun y ↦ if μ {y} = 0 then M⁻¹ else (μ {y}).toReal) ≤ (μ {x}).toReal := by
      intro T hxT
      induction T using Finset.induction_on with
      | empty => exact absurd hxT (Finset.notMem_empty _)
      | insert y T hy ih =>
        rw [Finset.fold_insert hy]
        rcases Finset.mem_insert.mp hxT with rfl | hxT'
        · simp only [hx0, ↓reduceIte]
          exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hxT')
    exact hfold S hxS
  -- Null atoms in `S` have `μ`-measure `0`
  have hnull : ∀ᵐ y ∂μ, y ∈ S → μ {y} ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ x ∈ S.filter (fun x ↦ μ {x} = 0), ({x} : Set ℝ)) ?_ ?_
    · intro y hy
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hy
      exact Set.mem_biUnion (Finset.mem_filter.mpr hy) rfl
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun x hx ↦
        (Finset.mem_filter.mp hx).2
  refine ⟨Real.log bnd, -Real.log a, ?_⟩
  filter_upwards [hupper, hμρ.ae_le hoff_ρ, hμρ.ae_le (Measure.rnDeriv_lt_top μ ρ), hnull] with
    y hyu hyoff hylt hynull
  refine ⟨Real.log_le_log hbnd_pos ?_, hyu⟩
  by_cases hyS : y ∈ S
  · have hy0 : μ {y} ≠ 0 := hynull hyS
    have hμy : μ {y} = μ.rnDeriv ρ y * ρ {y} := by
      rw [← Measure.setLIntegral_rnDeriv hμρ {y},
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
    have hle_rn : μ {y} ≤ μ.rnDeriv ρ y := by
      calc μ {y} = μ.rnDeriv ρ y * ρ {y} := hμy
        _ ≤ μ.rnDeriv ρ y * 1 := by gcongr; exact prob_le_one
        _ = μ.rnDeriv ρ y := mul_one _
    exact (hbnd_le_atom y hyS hy0).trans (ENNReal.toReal_mono hylt.ne hle_rn)
  · have h1 := ENNReal.toReal_mono hylt.ne (hyoff hyS)
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le)] at h1
    exact hbnd_le_inv.trans h1

/-- [INC-P000, Lemma `lem:tilts`(b)] Let `ν ∈ 𝒫`, let `a` be a sub-optimal arm, let `G` be a
boundary tilt of `ν_a` and `s ∈ (0, 1)`, and let `ρ⁻ = (1 - s) G + s δ_0`,
`ρ⁺ = (1 - s) G + s δ_1`. Then `E_(ρ⁻)[X] < m⋆ < E_(ρ⁺)[X] < 1`; for `ρ ∈ {ρ⁻, ρ⁺}`, `ν_a ≪ ρ`
and `G ≪ ρ` with uniformly bounded log-densities; and
`KL(ν_a, ρ) ≤ KL(ν_a, G) + log (1 / (1 - s))`, `KL(G, ρ) ≤ log (1 / (1 - s))`.
The hypothesis `K ≥ 2` is not used. -/
theorem boundary_tilts_mix {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (G : MeasureTheory.Measure ℝ) (hG : G ∈ Incognita.BatchedBandits.unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
      G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0) <
        ⨆ b, ∫ y, id y ∂(ν b) ∧
      ⨆ b, ∫ y, id y ∂(ν b) <
        ∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) ∧
      ∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) <
        1) ∧
    (∃ D : ℝ, ∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      MeasureTheory.Measure.AbsolutelyContinuous (ν a) ρ ∧
      MeasureTheory.Measure.AbsolutelyContinuous G ρ ∧
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))) ∧
    (∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      InformationTheory.klDiv (ν a) ρ ≤
          InformationTheory.klDiv (ν a) G + ENNReal.ofReal (Real.log (1 / (1 - s))) ∧
        InformationTheory.klDiv G ρ ≤ ENNReal.ofReal (Real.log (1 / (1 - s)))) := by
  set P := ν a with hP_def
  set m := ⨆ b, ∫ y, id y ∂(ν b) with hm_def
  have hP : P ∈ unitLaws := hν.1 a
  have := hP.1
  have := hG.1
  have hm1 : m < 1 := hν.2
  have hma : P[id] < m := by
    have := ha
    rw [Bandits.gap] at this
    change 0 < m - P[id] at this
    linarith
  have hm0 : 0 < m := (integral_id_mem_Icc_of_mem_unitLaws hP).1.trans_lt hma
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  obtain ⟨h, cG, C, hh_meas, hGeq, hh_ae⟩ := hGtilt
  -- Mixtures `ρ⁻`, `ρ⁺` are in `unitLaws` with means `(1 - s) m` and `(1 - s) m + s`
  set ρm := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (0 : ℝ) with hρm_def
  set ρp := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (1 : ℝ) with hρp_def
  obtain ⟨hρm_unit, hρm_mean⟩ :=
    mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs0.le hs1.le
  obtain ⟨hρp_unit, hρp_mean⟩ :=
    mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs0.le hs1.le
  have := hρm_unit.1
  have := hρp_unit.1
  -- Domination bounds for `G` and `P` against `ρ ∈ {ρ⁻, ρ⁺}`
  have hP_le_G : ENNReal.ofReal (Real.exp (-C)) • P ≤ G := by
    rw [hGeq]
    refine le_trans ?_ (Measure.le_add_right le_rfl)
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, ← setLIntegral_const A]
    exact setLIntegral_mono_ae' hA (hh_ae.mono fun y hy _ ↦ hy.1)
  have hG_le_ρ : ∀ z : ℝ, ENNReal.ofReal (1 - s) • G ≤
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z :=
    fun _ ↦ Measure.le_add_right le_rfl
  have hP_le_ρ : ∀ z : ℝ, ENNReal.ofReal ((1 - s) * Real.exp (-C)) • P ≤
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z := fun z ↦ by
    rw [ENNReal.ofReal_mul h1s.le, mul_smul]
    exact le_trans (Measure.le_iff'.mpr fun A ↦ by
      simp only [smul_apply, smul_eq_mul]
      gcongr
      exact Measure.le_iff'.mp hP_le_G A) (hG_le_ρ z)
  have hAC_G : ∀ z : ℝ, G ≪ ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z :=
    fun z ↦ (Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr h1s)).trans
      (Measure.absolutelyContinuous_of_le (hG_le_ρ z))
  have hAC_P : ∀ z : ℝ, P ≪ ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z :=
    fun z ↦ (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos h1s (Real.exp_pos _)))).trans
      (Measure.absolutelyContinuous_of_le (hP_le_ρ z))
  -- Off `{0, 1}`, both `δ_0` and `δ_1` vanish, so `ρ` is dominated by `G` and by `P`
  set S : Finset ℝ := {0, 1} with hS_def
  have hdirac_off : ∀ z ∈ S, (Measure.dirac z).restrict (S : Set ℝ)ᶜ = 0 := fun z hz ↦ by
    rw [Measure.restrict_eq_zero, Measure.dirac_apply' z S.finite_toSet.measurableSet.compl,
      Set.indicator_of_notMem (by simpa using hz)]
  have hρ_off_G : ∀ z ∈ S,
      (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z).restrict (S : Set ℝ)ᶜ ≤
        ENNReal.ofReal (1 - s) • G.restrict (S : Set ℝ)ᶜ := fun z hz ↦ by
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, hdirac_off z hz,
      smul_zero, add_zero]
  have hρ_off_P : ∀ z ∈ S,
      (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac z).restrict (S : Set ℝ)ᶜ ≤
        ENNReal.ofReal ((1 - s) * Real.exp C) • P.restrict (S : Set ℝ)ᶜ := fun z hz ↦ by
    refine (hρ_off_G z hz).trans ?_
    rw [hGeq, Measure.restrict_add, Measure.restrict_smul, hdirac_off 1 (by simp [S]),
      smul_zero, add_zero, ENNReal.ofReal_mul h1s.le, mul_smul]
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      withDensity_apply _ (hA.inter S.finite_toSet.measurableSet.compl),
      ← setLIntegral_const (A ∩ (S : Set ℝ)ᶜ)]
    exact setLIntegral_mono_ae' (hA.inter S.finite_toSet.measurableSet.compl)
      (hh_ae.mono fun y hy _ ↦ hy.2)
  -- Bounded log-densities for each of the four pairs
  obtain ⟨lP0, uP0, hP0⟩ := exists_ae_log_rnDeriv_mem_Icc (mul_pos h1s (Real.exp_pos (-C)))
    (mul_pos h1s (Real.exp_pos C)) (hP_le_ρ 0) S (hρ_off_P 0 (by simp [S]))
  obtain ⟨lG0, uG0, hG0⟩ := exists_ae_log_rnDeriv_mem_Icc h1s h1s (hG_le_ρ 0) S
    (hρ_off_G 0 (by simp [S]))
  obtain ⟨lP1, uP1, hP1⟩ := exists_ae_log_rnDeriv_mem_Icc (mul_pos h1s (Real.exp_pos (-C)))
    (mul_pos h1s (Real.exp_pos C)) (hP_le_ρ 1) S (hρ_off_P 1 (by simp [S]))
  obtain ⟨lG1, uG1, hG1⟩ := exists_ae_log_rnDeriv_mem_Icc h1s h1s (hG_le_ρ 1) S
    (hρ_off_G 1 (by simp [S]))
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Means
    have hGid : G[id] = m := hGmean
    have hm_m : ∫ x, x ∂ρm = (1 - s) * m := by
      change ρm[id] = (1 - s) * m
      rw [hρm_mean, hGid]
      simp
    have hm_p : ∫ x, x ∂ρp = (1 - s) * m + s := by
      change ρp[id] = (1 - s) * m + s
      rw [hρp_mean, hGid]
      simp
    rw [hm_m, hm_p]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · -- (2) Absolute continuity and uniform interval length `D`
    set D := max (max (uP0 - lP0) (uG0 - lG0)) (max (uP1 - lP1) (uG1 - lG1)) with hD_def
    have hDP0 : uP0 - lP0 ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
    have hDG0 : uG0 - lG0 ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
    have hDP1 : uP1 - lP1 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have hDG1 : uG1 - lG1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨D, fun ρ hρ ↦ ?_⟩
    rcases hρ with rfl | rfl
    · exact ⟨hAC_P 0, hAC_G 0,
        ⟨lP0, hP0.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2, hDP0]⟩⟩,
        ⟨lG0, hG0.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2, hDG0]⟩⟩⟩
    · exact ⟨hAC_P 1, hAC_G 1,
        ⟨lP1, hP1.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2, hDP1]⟩⟩,
        ⟨lG1, hG1.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2, hDG1]⟩⟩⟩
  · -- (3) KL bounds
    set cN : ℝ≥0 := (1 - s).toNNReal with hcN
    have hcN0 : 0 < cN := Real.toNNReal_pos.mpr h1s
    have hlog : -Real.log (cN : ℝ) = Real.log (1 / (1 - s)) := by
      rw [hcN, Real.coe_toNNReal _ h1s.le, one_div, Real.log_inv]
    intro ρ hρ
    have hprob : IsProbabilityMeasure ρ := by
      rcases hρ with rfl | rfl <;> assumption
    have hdom : cN • G ≤ ρ := by
      rcases hρ with rfl | rfl
      · rw [hρm_def]
        simpa only [hcN, ENNReal.smul_def, ENNReal.ofReal] using hG_le_ρ 0
      · rw [hρp_def]
        simpa only [hcN, ENNReal.smul_def, ENNReal.ofReal] using hG_le_ρ 1
    rw [← hlog]
    exact ⟨klDiv_le_add_ofReal_neg_log_of_smul_le hcN0 hdom,
      klDiv_le_ofReal_neg_log_of_smul_le hcN0 hdom⟩

end Incognita.P000
