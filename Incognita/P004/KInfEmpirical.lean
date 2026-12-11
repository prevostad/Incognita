/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf.Dual
public import Incognita.P000.Deviations
public import Incognita.P004.KInf

/-! # P004, Lemma `lem:dualfacts`(c): the dual formula of `𝒦_inf` for an empirical law

`Incognita.P004.kinf_empirical_dual` ([INC-P004, Lemma `lem:dualfacts`(c), the identity]): for
`μ < 1` and `s ≥ 1` points `x_l ≤ 1` with empirical law `P̂`,
`exp(s 𝒦_inf(P̂, μ)) = max_{0 ≤ λ ≤ 1/(1-μ)} ∏_l (1 - λ (x_l - μ))`.

The proof reduces to the dual formula on `[0, 1]` of [INC-P000, Lemma `lem:primal`]
(`Incognita.BatchedBandits.dInf_unitLaws_eq_iSup_dual`, [HT10, Theorem 8]). With
`m = min(μ, min_l x_l)` and the affine bijection `ψ(y) = (y - m)/(1 - m)` of `[m, 1]` onto
`[0, 1]`, `𝒦_inf(P̂, μ)` over `𝒮` equals `𝒦_inf(ψ₊P̂, ψ(μ))` over the laws on `[0, 1]`
(`dInf_empirical_eq_dInf_unitLaws`): a competitor `Q'` on `[0, 1]` gives the competitor
`ψ⁻¹₊Q' ∈ 𝒮`, and a competitor `G ∈ 𝒮` gives the competitor `(ψ ∘ max(·, m))₊G` on `[0, 1]`
(its lower tail moved up to `m`), both by data processing (`InformationTheory.klDiv_map_le`), since
`P̂` is carried by `[m, 1]`. The dual variable becomes `λ = λ'/(1 - m)`, and the supremum over
`[0, 1/(1-μ))` of the logarithm of the product is its maximum over the closed interval, by
continuity at a maximiser (the product is at least `1` there).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology LMLExplore.Bandits Finset

open scoped ENNReal NNReal

namespace Incognita.P004

open Incognita.StochasticBandits Incognita.BatchedBandits

/-- The image of the empirical law of `x_0, …, x_{s-1}` by a measurable map `f` is the empirical
law of `f(x_0), …, f(x_{s-1})`. -/
lemma map_empirical {f : ℝ → ℝ} (hf : Measurable f) (s : ℕ) (x : ℕ → ℝ) :
    ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)).map f =
      (s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (f (x l)) := by
  rw [← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]
  simp_rw [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]

/-- [INC-P004, proof of Lemma `lem:dualfacts`(c), the reduction to `[0, 1]`] Let `m ≤ μ < 1` and
`s ≥ 1` points `m ≤ x_l ≤ 1`. With `ψ(y) = (y - m)/(1 - m)`, `𝒦_inf(P̂[x_{1:s}], μ)` over `𝒮`
is `𝒦_inf(P̂[ψ(x)_{1:s}], ψ(μ))` over the laws on `[0, 1]`: the images of the competitors by
`y ↦ m + (1 - m) y` and by `ψ ∘ max(·, m)` are competitors of the other side, and the empirical laws
are images of each other by these maps (data processing, `InformationTheory.klDiv_map_le`). -/
lemma dInf_empirical_eq_dInf_unitLaws {μ m : ℝ} (hm : m ≤ μ) (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s)
    {x : ℕ → ℝ} (hxm : ∀ l < s, m ≤ x l) (hx1 : ∀ l < s, x l ≤ 1) :
    dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ =
      dInf unitLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / (1 - m)))
        ((μ - m) / (1 - m)) := by
  have hc : 0 < 1 - m := by linarith
  set c := 1 - m with hcdef
  have hg : Measurable fun y : ℝ ↦ m + c * y := by fun_prop
  have hφ : Measurable fun y : ℝ ↦ (max y m - m) / c := by fun_prop
  have hy : ∀ l < s, (x l - m) / c ∈ Set.Icc (0 : ℝ) 1 := fun l hl ↦
    ⟨div_nonneg (sub_nonneg.2 (hxm l hl)) hc.le, (div_le_one hc).2 (by linarith [hx1 l hl])⟩
  have hPy := P000.empirical_mem_unitLaws hs hy
  have := hPy.1
  -- the two empirical laws are images of each other
  have hPg : ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c)).map
      (fun y ↦ m + c * y) = (s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l) := by
    rw [map_empirical hg]
    refine congrArg _ (sum_congr rfl fun l _ ↦ congrArg _ ?_)
    field_simp
    ring
  have : IsProbabilityMeasure ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) := by
    rw [← hPg]
    infer_instance
  have hPφ : ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)).map
      (fun y ↦ (max y m - m) / c) =
      (s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c) := by
    rw [map_empirical hφ]
    refine congrArg _ (sum_congr rfl fun l hl ↦ ?_)
    rw [max_eq_left (hxm l (mem_range.1 hl))]
  refine le_antisymm (le_dInf_iff.2 fun Q' hQ' hQ'm ↦ ?_) (le_dInf_iff.2 fun G hG hGm ↦ ?_)
  · -- a competitor `Q'` on `[0, 1]` gives the competitor `(m + c ·)₊Q' ∈ 𝒮`
    have := hQ'.1
    have hQ'i : Integrable id Q' := (unitLaws_subset_semiBoundedLaws hQ').2.2
    have hint : Integrable (fun y ↦ m + c * y) Q' :=
      (integrable_const m).add (hQ'i.const_mul c)
    have hmem : Q'.map (fun y ↦ m + c * y) ∈ semiBoundedLaws := by
      refine ⟨inferInstance, ?_, ?_⟩
      · rw [ae_map_iff hg.aemeasurable (p := fun y ↦ y ≤ 1) measurableSet_Iic]
        filter_upwards [hQ'.2] with y hy
        nlinarith [hy.2]
      · exact (integrable_map_measure (by fun_prop) hg.aemeasurable).2 hint
    have hQ'i' : Integrable (fun y : ℝ ↦ y) Q' := hQ'i
    have hlt : μ < (Q'.map fun y ↦ m + c * y)[id] := by
      rw [integral_map hg.aemeasurable (by fun_prop)]
      simp only [id]
      rw [integral_add (integrable_const m) (hQ'i'.const_mul c), integral_const,
        integral_const_mul]
      have h := (div_lt_iff₀' hc).1 hQ'm
      simp only [id] at h
      simp only [probReal_univ, smul_eq_mul, one_mul]
      linarith
    calc dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ
        ≤ klDiv ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l))
            (Q'.map fun y ↦ m + c * y) := dInf_le hmem hlt
      _ = klDiv (((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c)).map
            (fun y ↦ m + c * y)) (Q'.map fun y ↦ m + c * y) := by rw [hPg]
      _ ≤ _ := klDiv_map_le _ _ hg
  · -- a competitor `G ∈ 𝒮` gives the competitor `(ψ ∘ max(·, m))₊G` on `[0, 1]`
    have := hG.1
    have hmax : Integrable (fun y ↦ max y m) G := hG.2.2.sup (integrable_const m)
    have hmem : G.map (fun y ↦ (max y m - m) / c) ∈ unitLaws := by
      refine ⟨inferInstance, ?_⟩
      rw [ae_map_iff hφ.aemeasurable (p := fun y ↦ y ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
      filter_upwards [hG.2.1] with y hy
      refine ⟨div_nonneg (sub_nonneg.2 (le_max_right _ _)) hc.le, (div_le_one hc).2 ?_⟩
      have := max_le hy (hm.trans hμ.le)
      linarith
    have hlt : (μ - m) / c < (G.map fun y ↦ (max y m - m) / c)[id] := by
      rw [integral_map hφ.aemeasurable (by fun_prop)]
      simp only [id]
      rw [integral_div, integral_sub hmax (integrable_const m), integral_const]
      have : ∫ y, id y ∂G ≤ ∫ y, max y m ∂G :=
        integral_mono hG.2.2 hmax fun y ↦ le_max_left _ _
      simp only [probReal_univ, smul_eq_mul, one_mul]
      exact div_lt_div_of_pos_right (by linarith) hc
    calc dInf unitLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c))
          ((μ - m) / c)
        ≤ klDiv ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c))
            (G.map fun y ↦ (max y m - m) / c) := dInf_le hmem hlt
      _ = klDiv (((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)).map
            (fun y ↦ (max y m - m) / c)) (G.map fun y ↦ (max y m - m) / c) := by rw [hPφ]
      _ ≤ _ := klDiv_map_le _ _ hφ

/-- [INC-P004, Lemma `lem:dualfacts`(c), the identity] Let `μ < 1`, `s ≥ 1` and
`x_1, …, x_s ≤ 1`. Then `𝒦_inf(P̂[x_{1:s}], μ)` is finite and
`exp(s 𝒦_inf(P̂[x_{1:s}], μ)) = max_{0 ≤ λ ≤ 1/(1-μ)} ∏_{l=1}^s (1 - λ (x_l - μ))`. By
`dInf_empirical_eq_dInf_unitLaws` and the dual formula on `[0, 1]`
(`Incognita.BatchedBandits.dInf_unitLaws_eq_iSup_dual`), `𝒦_inf(P̂, μ)` is the supremum over
`λ ∈ [0, 1/(1-μ))` of `s⁻¹ log ∏_l (1 - λ (x_l - μ))`; the product is continuous and at least `1`
at a maximiser on the closed interval, so this supremum is `s⁻¹` times the logarithm of the
maximum. The paper deduces the identity from [HT15, Theorem 2]. -/
theorem kinf_empirical_dual {μ : ℝ} (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s)
    {x : ℕ → ℝ} (hx : ∀ l < s, x l ≤ 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (x l)) μ ≠ ⊤ ∧
      IsGreatest
        ((fun lam : ℝ ↦ ∏ l ∈ Finset.range s, (1 - lam * (x l - μ))) '' Set.Icc 0 (1 / (1 - μ)))
        (Real.exp (s * (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (x l))
            μ).toReal)) := by
  -- the reduction to `[0, 1]`, at the level `m = min(μ, min_l x_l)`
  have hne : (range s).Nonempty := nonempty_range_iff.2 (by omega)
  set m := min μ ((range s).inf' hne x) with hmdef
  have hmμ : m ≤ μ := min_le_left _ _
  have hxm : ∀ l < s, m ≤ x l := fun l hl ↦ (min_le_right _ _).trans (inf'_le _ (mem_range.2 hl))
  have hc : 0 < 1 - m := by linarith
  set c := 1 - m with hcdef
  have h1μ : 0 < 1 - μ := by linarith
  have hy : ∀ l < s, (x l - m) / c ∈ Set.Icc (0 : ℝ) 1 := fun l hl ↦
    ⟨div_nonneg (sub_nonneg.2 (hxm l hl)) hc.le, (div_le_one hc).2 (by linarith [hx l hl])⟩
  have hμ' : (μ - m) / c < 1 := (div_lt_one hc).2 (by linarith)
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set F : ℝ → ℝ := fun lam ↦ ∏ l ∈ range s, (1 - lam * (x l - μ)) with hF
  set g : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal ((s : ℝ)⁻¹ * Real.log (F lam)) with hg
  -- the dual function of the transformed empirical law, at `c λ`, is `s⁻¹ log F(λ)`
  have hval : ∀ lam, 0 ≤ lam → lam * (1 - μ) < 1 →
      ∫ t, Real.log (1 - c * lam * (t - (μ - m) / c))
        ∂((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac ((x l - m) / c)) =
        (s : ℝ)⁻¹ * Real.log (F lam) := by
    intro lam hl0 hl1
    rw [P000.integral_empirical, hF, Real.log_prod fun l hl ↦ ?_]
    · congr 1
      refine sum_congr rfl fun l _ ↦ congrArg _ ?_
      field_simp
      ring
    · have := hx l (mem_range.1 hl)
      nlinarith
  have hdual := dInf_unitLaws_eq_iSup_dual (P000.empirical_mem_unitLaws hs hy) hμ'
  rw [← dInf_empirical_eq_dInf_unitLaws hmμ hμ hs hxm hx] at hdual
  set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ
  -- a maximiser `λ⋆` of `F` on `[0, 1/(1-μ)]`
  have hFc : Continuous F := continuous_finsetProd _ fun l _ ↦ by fun_prop
  obtain ⟨lstar, hlstar, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 1 / (1 - μ))) hFc.continuousOn
  have hF1 : 1 ≤ F lstar := by
    have h0 := hmax (show (0 : ℝ) ∈ Set.Icc 0 (1 / (1 - μ)) from ⟨le_rfl, by positivity⟩)
    simpa [hF] using h0
  have hlog0 : 0 ≤ (s : ℝ)⁻¹ * Real.log (F lstar) :=
    mul_nonneg (by positivity) (Real.log_nonneg hF1)
  -- `D = s⁻¹ log F(λ⋆)`
  have hD : D = g lstar := by
    refine le_antisymm ?_ ?_
    · rw [hdual]
      refine iSup₂_le fun lam' hlam' ↦ ?_
      have hl0 : 0 ≤ lam' / c := div_nonneg hlam'.1 hc.le
      have hl1 : lam' / c * (1 - μ) < 1 := by
        have h := hlam'.2
        have : lam' * (1 - (μ - m) / c) = lam' / c * (1 - μ) := by field_simp; ring
        linarith
      have h := hval (lam' / c) hl0 hl1
      rw [mul_div_cancel₀ _ hc.ne'] at h
      rw [h]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine Real.log_le_log (prod_pos fun l hl ↦ ?_) (hmax ⟨hl0, ?_⟩)
      · have := hx l (mem_range.1 hl)
        nlinarith
      · rw [le_div_iff₀ h1μ]
        exact hl1.le
    · -- `g` is continuous at `λ⋆`, a limit point of `[0, 1/(1-μ))`, where `g ≤ D`
      have hcont : ContinuousAt g lstar :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hFc.continuousAt.log (by linarith)))
      have hNe : (𝓝[Set.Ico 0 (1 / (1 - μ))] lstar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by positivity)]
        exact hlstar
      refine le_of_tendsto (hcont.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ico 0 (1 / (1 - μ)))))
        (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
      have hl1 : lam * (1 - μ) < 1 := (lt_div_iff₀ h1μ).1 hlam.2
      rw [hdual]
      refine le_iSup₂_of_le (c * lam) ⟨mul_nonneg hc.le hlam.1, ?_⟩ (le_of_eq ?_)
      · have : c * lam * (1 - (μ - m) / c) = lam * (1 - μ) := by field_simp; ring
        rw [this]
        exact hl1
      · rw [hval lam hlam.1 hl1]
  refine ⟨by rw [hD]; exact ENNReal.ofReal_ne_top, ⟨lstar, hlstar, ?_⟩, ?_⟩
  · rw [hD, hg, ENNReal.toReal_ofReal hlog0, ← mul_assoc, mul_inv_cancel₀ hsR.ne', one_mul,
      Real.exp_log (by linarith)]
  · rintro _ ⟨lam, hlam, rfl⟩
    rw [hD, hg, ENNReal.toReal_ofReal hlog0, ← mul_assoc, mul_inv_cancel₀ hsR.ne', one_mul,
      Real.exp_log (by linarith)]
    exact hmax hlam

/-- [INC-P004, Lemma `lem:dualfacts`(c), measurability] Let `s ≥ 1`. For every `μ ∈ ℝ`, the map
`x_{1:s} ↦ 𝒦_inf(P̂[x_{1:s}], μ)` is Borel on `(-∞, 1]^s`. For `μ ≥ 1` it is the constant `∞`. For
`μ < 1`, by `kinf_empirical_dual` it is `s⁻¹ log` of the maximum over `[0, 1/(1-μ)]` of the
product `∏_l (1 - λ (x_l - μ))`, continuous in `λ`; this maximum is the supremum over the countably
many rational `λ` of the interval (the paper's argument), each a continuous function of `x`.

The frozen text writes `x.1 l` and this statement `x.val l`: the same term (the audit compares
the elaborated statements), but Mathlib's linter `numericProjections`, off only for the library
`Statements` (`lakefile.toml`), flags `.1` on a subtype here. -/
theorem kinf_empirical_measurable {s : ℕ} (hs : 1 ≤ s) (μ : ℝ) :
    Measurable fun x : {x : Fin s → ℝ // ∀ l, x l ≤ 1} ↦
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        ((s : ENNReal)⁻¹ • ∑ l, MeasureTheory.Measure.dirac (x.val l)) μ := by
  rcases le_or_gt 1 μ with hμ | hμ
  · -- from `1` on, no law of `𝒮` is a competitor
    have h : ∀ x : {x : Fin s → ℝ // ∀ l, x l ≤ 1}, dInf semiBoundedLaws
        ((s : ℝ≥0∞)⁻¹ • ∑ l, Measure.dirac (x.val l)) μ = ⊤ := fun _ ↦
      top_le_iff.1 <| le_dInf_iff.2 fun Q hQ hm ↦
        absurd (hμ.trans_lt hm) (not_lt.2 (integral_id_le_one hQ))
    simp_rw [h]
    exact measurable_const
  have hb0 : 0 < 1 / (1 - μ) := one_div_pos.2 (by linarith)
  set b := 1 / (1 - μ) with hb
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set F : {x : Fin s → ℝ // ∀ l, x l ≤ 1} → ℝ → ℝ := fun x lam ↦ ∏ l, (1 - lam * (x.val l - μ))
    with hF
  have key : ∀ x, dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l, Measure.dirac (x.val l)) μ =
      ENNReal.ofReal ((s : ℝ)⁻¹ * Real.log (⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc 0 b}, F x q)) := by
    intro x
    -- the points as a sequence indexed from `0`
    set x' : ℕ → ℝ := fun l ↦ if h : l < s then x.val ⟨l, h⟩ else 0 with hx'
    have hx'1 : ∀ l < s, x' l ≤ 1 := fun l hl ↦ by
      simp only [hx', hl, ↓reduceDIte]
      exact x.property _
    have hemp : ∑ l ∈ range s, Measure.dirac (x' l) = ∑ l, Measure.dirac (x.val l) := by
      rw [Finset.sum_range]
      exact sum_congr rfl fun l _ ↦ by simp [hx', l.isLt]
    have hprod : ∀ lam, ∏ l ∈ range s, (1 - lam * (x' l - μ)) = F x lam := fun lam ↦ by
      rw [Finset.prod_range]
      exact prod_congr rfl fun l _ ↦ by simp [hx', l.isLt]
    obtain ⟨hne, hgr⟩ := kinf_empirical_dual hμ hs hx'1
    rw [hemp] at hne hgr
    simp_rw [hprod] at hgr
    set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l, Measure.dirac (x.val l)) μ
    -- the maximum is the supremum over the rational points of the interval
    have hbdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Icc 0 b} ↦ F x q) :=
      ⟨_, by rintro _ ⟨q, rfl⟩; exact hgr.2 ⟨q, q.property, rfl⟩⟩
    have : Nonempty {q : ℚ // (q : ℝ) ∈ Set.Icc 0 b} := ⟨⟨0, by simpa using hb0.le⟩⟩
    have hsup : (⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc 0 b}, F x q) = Real.exp (s * D.toReal) := by
      refine le_antisymm (ciSup_le fun q ↦ hgr.2 ⟨q, q.property, rfl⟩) ?_
      obtain ⟨lstar, hlstar, hFl⟩ := hgr.1
      rw [← hFl]
      have hcl : lstar ∈ closure (Set.Ioo 0 b ∩ Set.range ((↑) : ℚ → ℝ)) := by
        have h1 := closure_minimal
          (Dense.open_subset_closure_inter Rat.denseRange_cast (isOpen_Ioo (a := 0) (b := b)))
          isClosed_closure
        rw [closure_Ioo hb0.ne] at h1
        exact h1 hlstar
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hcont : Continuous (F x) := continuous_finsetProd _ fun l _ ↦ by fun_prop
      refine le_of_tendsto (hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioo 0 b ∩ Set.range ((↑) : ℚ → ℝ))))
        (eventually_nhdsWithin_of_forall ?_)
      rintro _ ⟨hy, q, rfl⟩
      exact le_ciSup (f := fun q : {q : ℚ // (q : ℝ) ∈ Set.Icc 0 b} ↦ F x q) hbdd
        ⟨q, Set.Ioo_subset_Icc_self hy⟩
    rw [hsup, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hsR.ne', one_mul,
      ENNReal.ofReal_toReal hne]
  simp_rw [key]
  refine ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_log.comp (Measurable.iSup fun q ↦ ?_)))
  exact (show Continuous fun y : Fin s → ℝ ↦ ∏ l, (1 - (q : ℝ) * (y l - μ)) by
    fun_prop).measurable.comp measurable_subtypeVal

end Incognita.P004
