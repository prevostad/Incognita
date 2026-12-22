/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Integral.ExpTail
public import Incognita.P009.MixtureLower
public import Incognita.P009.RobbinsExcess

/-! # P009, `lem:mixture`(ii): the localized form of the mixture lemma

`mixture_lower_localized` is [INC-P009, Lemma `lem:mixture`(ii)]: the factor `1 / ϖ(n*)` of form (i)
(`mixture_lower`) is replaced by a constant. The proof is that of (i) (`mixture_pointwise`,
`mixture_transfer`) with another cost: the term `-(1/2) log 𝒢_σ(ϑ)` of the Laplace bound is kept,
and it pays for the growth of the likelihood ratio at the true law.

* `glrWindow_bracket`: Step 3b, the estimator when the ratio at the true law is small;
* `measure_exists_le_glrWindow_le`, `lintegral_ofReal_sub_le_of_tail`: the tail bound of Step 3d;
* `lintegral_stopped_localized_cost_le`: Step 3, the expected cost under one alternative;
* `mixture_localized_constant_le`: the numerical constants of Step 6'.
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (cgf integrableExpSet HasLaw iIndepFun IndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- **The estimator on the good event** (Step 3b of the proof of [INC-P009, Lemma
`lem:mixture`(ii)]): let `G > 0` be the maximum over the window `[ϑ - 2 u₁, ϑ]` of the
log-likelihood ratio at the reference `ϑ`, and `G'` a bound on the one at `ϑ - u`, `0 < u ≤ u₁`. If
`G' ≤ G / (8 r)`, `r = v₊ / v₋`, then `(2/9) v₋ u² n ≤ G ≤ 2 v₊ u² n`: the maximiser `ϑ - v` is
interior and `v ∈ [2u/3, 2u]`. -/
lemma glrWindow_bracket {ψ : ℝ → ℝ} {ϑ u u₁ vm vp n x G G' : ℝ} (hu : 0 < u) (huu : u ≤ u₁)
    (hψ : AnalyticOnNhd ℝ ψ (Icc (ϑ - 2 * u₁) ϑ)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, vm ≤ iteratedDeriv 2 ψ t)
    (hvpW : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, iteratedDeriv 2 ψ t ≤ vp) (hn : 0 ≤ n) (hG : 0 < G)
    (hle : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, n * ((t - ϑ) * x - ψ t + ψ ϑ) ≤ G)
    (hatt : ∃ t ∈ Icc (ϑ - 2 * u₁) ϑ, n * ((t - ϑ) * x - ψ t + ψ ϑ) = G)
    (hle' : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, n * ((t - (ϑ - u)) * x - ψ t + ψ (ϑ - u)) ≤ G')
    (h : G' ≤ G / (8 * (vp / vm))) :
    2 / 9 * vm * u ^ 2 * n ≤ G ∧ G ≤ 2 * vp * u ^ 2 * n := by
  obtain ⟨t, ht, htG⟩ := hatt
  obtain ⟨v, rfl⟩ : ∃ v, t = ϑ - v := ⟨ϑ - t, by ring⟩
  have hϑ : ϑ ∈ Icc (ϑ - 2 * u₁) ϑ := ⟨by linarith, le_rfl⟩
  have huW : ϑ - u ∈ Icc (ϑ - 2 * u₁) ϑ := ⟨by linarith, by linarith⟩
  have hvp : 0 < vp := hvm.trans_le ((hvmW _ hϑ).trans (hvpW _ hϑ))
  have hvmp : vm ≤ vp := (hvmW _ hϑ).trans (hvpW _ hϑ)
  have hn0 : 0 < n := hn.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at htG; linarith
  have hv0 : 0 < v := by
    have : 0 ≤ v := by linarith [ht.2]
    refine this.lt_of_ne' fun h0 ↦ ?_
    rw [h0] at htG; simp at htG; linarith
  have hvub : v ≤ 2 * u₁ := by linarith [ht.1]
  obtain ⟨he0, he1⟩ := deriv_eq_of_isMax_window hψ hvmW hvpW hn0 ⟨hv0, hvub⟩ (x := x) fun a ha ↦ by
    have := hle (ϑ - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [← htG] at this
    simpa using this
  have hT := sub_sub_deriv_mul_le hψ hvmW hvpW ht hϑ
  have hT' := (sub_sub_deriv_mul_le hψ hvmW hvpW ht huW).1
  rw [show ϑ - (ϑ - v) = v by ring] at hT
  rw [show ϑ - u - (ϑ - v) = v - u by ring] at hT'
  have h1 := hle' _ ht
  set e := deriv ψ (ϑ - v) - x with he
  have hg : -v * x - ψ (ϑ - v) + ψ ϑ = (ψ ϑ - ψ (ϑ - v) - deriv ψ (ϑ - v) * v) + v * e := by
    rw [he]; ring
  rw [show ϑ - v - ϑ = -v by ring] at htG
  -- the comparison of the two ratios
  have hkey : 8 * vp * (vm * (v - u) ^ 2 / 2 + (v - u) * e) ≤ vm * (vp * v ^ 2 / 2 + v * e) := by
    have h2 : n * (vm * (v - u) ^ 2 / 2 + (v - u) * e) ≤ G' := by
      refine (mul_le_mul_of_nonneg_left ?_ hn).trans h1
      rw [he]; linarith
    have h3 : G ≤ n * (vp * v ^ 2 / 2 + v * e) := by
      rw [← htG, hg]; exact mul_le_mul_of_nonneg_left (by linarith [hT.2]) hn
    have h4 := h2.trans h
    rw [show G / (8 * (vp / vm)) = G * vm / (8 * vp) by field_simp,
      le_div_iff₀ (by positivity)] at h4
    refine le_of_mul_le_mul_left ?_ hn0
    linarith [mul_le_mul_of_nonneg_right h3 hvm.le]
  rcases hvub.eq_or_lt with hvu | hvu
  · -- the left end of the window is excluded
    exfalso
    have h5 : v / 2 ≤ v - u := by linarith
    have he' : 0 ≤ e := sub_nonneg.2 he0
    have h6 : v ^ 2 / 4 ≤ (v - u) ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos hvp hvm).le
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 he') hvp.le
    have h9 := mul_le_mul_of_nonneg_right hvmp (mul_nonneg hv0.le he')
    have h10 : 0 < vp * vm * v ^ 2 := by positivity
    have h11 : 0 ≤ vp * (v * e) := by positivity
    linarith
  · have he2 : e = 0 := by rw [he, he1 hvu, sub_self]
    rw [he2, mul_zero, add_zero] at hg
    rw [he2, mul_zero, add_zero, mul_zero, add_zero] at hkey
    have h5 : 8 * (v - u) ^ 2 ≤ v ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (mul_pos hvp hvm)
    have h6 : v ≤ 2 * u := by by_contra h7; nlinarith [not_le.1 h7]
    have h7 : 2 / 3 * u ≤ v := by by_contra h8; nlinarith [not_le.1 h8]
    rw [← htG, hg]
    constructor
    · calc 2 / 9 * vm * u ^ 2 * n = n * (vm * (2 / 3 * u) ^ 2 / 2) := by ring
        _ ≤ n * (vm * v ^ 2 / 2) := by gcongr
        _ ≤ _ := by gcongr; exact hT.1
    · calc _ ≤ n * (vp * v ^ 2 / 2) := by gcongr; exact hT.2
        _ ≤ n * (vp * (2 * u) ^ 2 / 2) := by gcongr
        _ = _ := by ring

/-- **The tail of the maximal likelihood ratio** (Step 3d of the proof of [INC-P009, Lemma
`lem:mixture`(ii)]): `glr_window_maximal` on the `J(n̄) = ⌊log₂ n̄⌋ + 1` dyadic blocks that cover
`[1, n̄]`: `P_λ(∃ n ≤ n̄ : 𝒢_n(λ) ≥ y) ≤ 2 J(n̄) e^{-y/2}` for `y > 0`. -/
lemma measure_exists_le_glrWindow_le (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {wm wp l : ℝ}
    (hwm : wm ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hwp : wp ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (hlm : wm ≤ l) (hlp : l ≤ wp)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) P)
    (hXind : ProbabilityTheory.iIndepFun X P) {nbar : ℝ} (hnbar : 1 ≤ nbar) {y : ℝ} (hy : 0 < y) :
    P {ω | ∃ n : ℕ, (n : ℝ) ≤ nbar ∧ y ≤ ⨆ t : Icc wm wp, n * (((t : ℝ) - l) *
        ((∑ i ∈ Finset.range n, X i ω) / n) - ProbabilityTheory.cgf id 𝔪 t +
          ProbabilityTheory.cgf id 𝔪 l)} ≤
      ENNReal.ofReal (2 * (⌊logb 2 nbar⌋₊ + 1) * exp (-(y / 2))) := by
  have hsub : {ω | ∃ n : ℕ, (n : ℝ) ≤ nbar ∧ y ≤ ⨆ t : Icc wm wp, n * (((t : ℝ) - l) *
      ((∑ i ∈ Finset.range n, X i ω) / n) - ProbabilityTheory.cgf id 𝔪 t +
        ProbabilityTheory.cgf id 𝔪 l)} ⊆ ⋃ j ∈ Finset.range (⌊logb 2 nbar⌋₊ + 1),
      {ω | ∃ n : ℕ, 2 ^ j ≤ n ∧ n < 2 * 2 ^ j ∧ y ≤ ⨆ t : Icc wm wp, n * (((t : ℝ) - l) *
        ((∑ i ∈ Finset.range n, X i ω) / n) - ProbabilityTheory.cgf id 𝔪 t +
          ProbabilityTheory.cgf id 𝔪 l)} := by
    rintro ω ⟨n, hn, hyn⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      have : Nonempty (Icc wm wp) := (nonempty_Icc.2 (hlm.trans hlp)).to_subtype
      simp at hyn
      linarith
    refine mem_iUnion₂.2 ⟨Nat.log 2 n, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), n,
      Nat.pow_log_le_self 2 hn0, by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by simp) n,
      hyn⟩
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_natCast]
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hn0) hn
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
    fun j _ ↦ glr_window_maximal 𝔪 h𝔪 hwm hwp hlm hlp hX hXind Nat.one_le_two_pow hy).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))

/-- The tail formula of Step 3d of the proof of [INC-P009, Lemma `lem:mixture`(ii)]: a tail bound
`P(Y ≥ y) ≤ a e^{-y/2}`, `y > 0`, gives `E[(Y - y₀)₊] ≤ 2 a e^{-y₀/2}` for `y₀ ≥ 0`
(`MeasureTheory.lintegral_le_one_of_measure_lt_le_exp` for `(Y - y₀)₊ / 2` and a multiple of
`P`). -/
lemma lintegral_ofReal_sub_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {a y₀ : ℝ} (ha : 0 < a) (hy₀ : 0 ≤ y₀)
    (h : ∀ y, 0 < y → P {ω | y ≤ Y ω} ≤ ENNReal.ofReal (a * exp (-(y / 2)))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω - y₀) ∂P ≤ ENNReal.ofReal (2 * a * exp (-(y₀ / 2))) := by
  set c := a * exp (-(y₀ / 2)) with hc
  have hc0 : 0 < c := by positivity
  have h1 := lintegral_le_one_of_measure_lt_le_exp (μ := ENNReal.ofReal c⁻¹ • P)
    (Z := fun ω ↦ ENNReal.ofReal ((Y ω - y₀) / 2))
    (((hY.sub_const _).div_const _).ennreal_ofReal.smul_measure _) fun t ht ↦ by
      rw [smul_apply, smul_eq_mul]
      refine (mul_le_mul_right ((measure_mono fun ω hω ↦ ?_).trans
        (h (y₀ + 2 * t) (by linarith))) _).trans_eq ?_
      · have := (ENNReal.ofReal_lt_ofReal_iff'.1 hω).1
        exact (by linarith : y₀ + 2 * t ≤ Y ω)
      · rw [← ENNReal.ofReal_mul (by positivity), hc,
          show -((y₀ + 2 * t) / 2) = -(y₀ / 2) + -t by ring, exp_add]
        congr 1
        field_simp
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_inv_of_pos hc0, mul_comm,
    ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top,
    one_mul] at h1
  calc _ = ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal ((Y ω - y₀) / 2) ∂P := by
        rw [← lintegral_const_mul'' _ ((hY.sub_const _).div_const _).ennreal_ofReal]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul two_pos.le]
        congr 1; ring
    _ ≤ _ := by
        rw [mul_assoc, ← hc, ENNReal.ofReal_mul two_pos.le]
        gcongr

/-- **The expected cost under an alternative, localized form** (`eq:1a-M1`, Step 3 of the proof of
[INC-P009, Lemma `lem:mixture`(ii)]): in the setting of `lintegral_stopped_cost_le` with the window
`[ϑ - 2 u₁, ϑ]`, `u ≤ u₁`, for `L ≥ 24 r` and `2 J(n̄) ≤ e^{L/(64r)} = 1 / ε_B`, the cost
`δ |S_σ - σ ψ'(ϑ)| + 1{𝒢_σ(ϑ) ≥ L/2} (𝒢_σ(ϑ) - (1/2) log 𝒢_σ(ϑ) + (1/2) log (L / (18 r)))` has
expectation at most `L + 2 r + 2 + C_E(r) + ε_A + (1/2) log (L / (18 r)) ε_B`. When
`𝒢_σ(ϑ - u) ≤ 𝒢_σ(ϑ) / (8 r)`, `glrWindow_bracket` and `lem:robbins`(ii) bound the cost; otherwise
the maximum of `𝒢_n(ϑ - u)`, `n ≤ n̄`, is at least `L / (16 r)`, which `lem:maximal` makes rare. -/
lemma lintegral_stopped_localized_cost_le (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {ϑ u u₁ δ vm vp L : ℝ} (hu : 0 < u) (huu : u ≤ u₁)
    (hW : Icc (ϑ - 2 * u₁) ϑ ⊆ interior (integrableExpSet id 𝔪)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - 2 * u₁) ϑ, iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hL : 24 * (vp / vm) ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ ≤ u / L)
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id (ϑ - u)) P) (hXind : iIndepFun X P)
    (hU : IndepFun U (fun ω i ↦ X i ω) P) {σ : Ω → ℕ} (hσm : Measurable σ)
    (hσ : ∀ n : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance] {ω | n < σ ω}) {nbar : ℝ} (hnbar : 1 ≤ nbar) (hσn : ∀ ω, (σ ω : ℝ) ≤ nbar)
    (hcost : (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
      ∫ ω, (σ ω : ℝ) ∂P ≤ L)
    (hJ : 2 * ((⌊logb 2 nbar⌋₊ : ℝ) + 1) ≤ exp (L / (64 * (vp / vm)))) {G : Ω → ℝ}
    (hG : ∀ ω, G ω = ⨆ t : Icc (ϑ - 2 * u₁) ϑ, (σ ω : ℝ) * ((t - ϑ) *
      ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) - cgf id 𝔪 t + cgf id 𝔪 ϑ)) :
    ∫⁻ ω, ENNReal.ofReal (δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv (cgf id 𝔪) ϑ| +
        if L / 2 ≤ G ω then G ω - 1 / 2 * log (G ω) + 1 / 2 * log (L / (18 * (vp / vm)))
          else 0) ∂P ≤
      ENNReal.ofReal (L + 2 * (vp / vm) + 2 + (6.16 + log (1 + 2 * (vp / vm))) +
        8 * (vp / vm) * (L / (16 * (vp / vm)) + 2) * exp (-(L / (64 * (vp / vm)))) +
        1 / 2 * log (L / (18 * (vp / vm))) * exp (-(L / (64 * (vp / vm))))) := by
  have hu₁ : 0 < u₁ := hu.trans_le huu
  have hϑW : ϑ ∈ Icc (ϑ - 2 * u₁) ϑ := ⟨by linarith, le_rfl⟩
  have hvmp : vm ≤ vp := (hvmW ϑ hϑW).trans (hvpW ϑ hϑW)
  have hvp : 0 < vp := hvm.trans_le hvmp
  have hr1 : 1 ≤ vp / vm := (one_le_div hvm).2 hvmp
  obtain ⟨H, hHi, hHE, hHpt⟩ := exists_stopped_cost_bound 𝔪 hu (by linarith) hW hvm hvmW hvpW
    (by linarith) hδ0 hδ hXm hUm hX hXind hU hσm hσ hσn hcost
  set r := vp / vm with hr
  set ψ := cgf id 𝔪 with hψdef
  set s := ϑ - u with hs
  have hsW : s ∈ Icc (ϑ - 2 * u₁) ϑ := ⟨by linarith, by linarith⟩
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - 2 * u₁) ϑ) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  have hL0 : 0 < L := by linarith
  set l := log (L / (18 * r)) with hl
  have hl0 : 0 ≤ l := log_nonneg ((one_le_div (by positivity)).2 (by linarith))
  -- the negative part of the log-likelihood ratio
  set E : Ω → ℝ := fun ω ↦ -u * ∑ i ∈ Finset.range (σ ω), X i ω + σ ω * (ψ ϑ - ψ s) with hE
  have hSm : Measurable fun ω ↦ ∑ i ∈ Finset.range (σ ω), X i ω :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ ∑ i ∈ Finset.range p.1, X i p.2)
      fun n ↦ by dsimp only; fun_prop).comp (hσm.prodMk measurable_id)
  have hEm : Measurable fun ω ↦ ENNReal.ofReal (-E ω) := by fun_prop
  have hE1 : ∫⁻ ω, ENNReal.ofReal (-E ω) ∂P ≤ 1 := by
    refine (lintegral_mono fun ω ↦ ?_).trans (lintegral_iSup_sum_llr_le_one 𝔪
      (interior_subset (hW hϑW)) (interior_subset (hW hsW)) hXm hX hXind)
    refine le_iSup_of_le (σ ω) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hE, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  set V : Ω → ℝ := fun ω ↦ (ENNReal.ofReal (-E ω)).toReal with hV
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω ↦ ENNReal.toReal_nonneg
  have hVE : ∀ ω, -E ω ≤ V ω := fun ω ↦ by simp [hV, ENNReal.toReal_ofReal']
  have hE1' : ∫⁻ ω, ENNReal.ofReal (-E ω) ∂P ≠ ∞ := (hE1.trans_lt ENNReal.one_lt_top).ne
  have hVi : Integrable V P := integrable_toReal_of_lintegral_ne_top hEm.aemeasurable hE1'
  have hV1 : ∫ ω, V ω ∂P ≤ 1 := by
    rw [hV, integral_toReal hEm.aemeasurable (ae_lt_top hEm hE1')]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hE1)
  have hHVi : Integrable (fun ω ↦ H ω + V ω) P := hHi.add hVi
  have hHV0 : ∀ ω, 0 ≤ H ω + V ω := fun ω ↦ by
    have h1 : 0 ≤ δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv ψ ϑ| := by positivity
    linarith [hHpt ω, hVE ω]
  have hHV : ∫⁻ ω, ENNReal.ofReal (H ω + V ω) ∂P ≤ ENNReal.ofReal (L + 2 * r + 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hHVi (ae_of_all _ hHV0), integral_add hHi hVi]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the likelihood ratios at the true law: the Robbins term and the rare event
  set G' : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Icc (ϑ - 2 * u₁) ϑ,
    n * (((t : ℝ) - s) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ s) with hG'
  set n₀ := L / (4 * vp * u ^ 2) with hn₀
  have hn₀0 : 0 < n₀ := by positivity
  have hrob : ∫⁻ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G' n ω - 1 / 2 * log (n / n₀)) ∂P ≤
      ENNReal.ofReal (6.16 + log (1 + 2 * r)) := by
    refine robbins_expected_excess 𝔪 h𝔪 (by linarith) hW hvm hvmW hvpW hsW hX hXind hn₀0 ?_
    rw [show ϑ - (ϑ - 2 * u₁) = 2 * u₁ by ring, hn₀,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 24 * vp ≤ L * vm := by
      rw [hr, mul_div_assoc', div_le_iff₀ hvm] at hL; exact hL
    calc 8 * (4 * vp * u ^ 2) = 32 * vp * u ^ 2 := by ring
      _ ≤ 4 * (L * vm) * u₁ ^ 2 := by gcongr ?_ * ?_ ^ 2; linarith [mul_pos hL0 hvm]
      _ = _ := by ring
  set N := ⌊nbar⌋₊ + 1 with hN
  set M : Ω → ℝ := fun ω ↦ ⨆ n : Fin N, G' n ω with hM
  have hne : Nonempty (Fin N) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have hMm : Measurable M := .iSup fun n ↦
    (measurable_iSup_glrWindow hψa.continuousOn _ s).comp (by fun_prop)
  set J := 2 * ((⌊logb 2 nbar⌋₊ : ℝ) + 1) with hJdef
  have hJ0 : 0 < J := by positivity
  have htail : ∀ y, 0 < y → P {ω | y ≤ M ω} ≤ ENNReal.ofReal (J * exp (-(y / 2))) := by
    intro y hy
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_le_glrWindow_le 𝔪 h𝔪
      (hW ⟨le_rfl, by linarith⟩) (hW hϑW) hsW.1 hsW.2 hX hXind hnbar hy)
    obtain ⟨n, hn⟩ := exists_eq_ciSup_of_finite (f := fun n : Fin N ↦ G' n ω)
    exact ⟨n, (Nat.cast_le.2 (Nat.lt_succ_iff.1 n.isLt)).trans (Nat.floor_le (by linarith)),
      (show y ≤ M ω from hω).trans_eq hn.symm⟩
  set y₀ := L / (16 * r) with hy₀
  have hy₀0 : 0 < y₀ := by positivity
  have hJε : J * exp (-(y₀ / 2)) ≤ exp (-(L / (64 * r))) :=
    (mul_le_mul_of_nonneg_right hJ (exp_pos _).le).trans_eq (by
      rw [← exp_add, hy₀]; congr 1; field_simp; norm_num)
  set εB := exp (-(L / (64 * r))) with hεB
  set D : Set Ω := {ω | y₀ ≤ M ω} with hD
  have hDm : MeasurableSet D := measurableSet_le measurable_const hMm
  -- the pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv ψ ϑ| +
      if L / 2 ≤ G ω then G ω - 1 / 2 * log (G ω) + 1 / 2 * l else 0) ≤
      ENNReal.ofReal (H ω + V ω) + ((⨆ (n : ℕ) (_ : n₀ ≤ n),
        ENNReal.ofReal (G' n ω - 1 / 2 * log (n / n₀))) +
        (ENNReal.ofReal (8 * r) * ENNReal.ofReal (M ω - y₀) +
          D.indicator (fun _ ↦ ENNReal.ofReal (8 * r * y₀ + 1 / 2 * l)) ω)) := by
    intro ω
    have h1 := hHpt ω
    have h2 := hVE ω
    have h3 := hV0 ω
    set n := (σ ω : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    set S := ∑ i ∈ Finset.range (σ ω), X i ω with hS
    have hEω : E ω = -u * S + n * (ψ ϑ - ψ s) := rfl
    have hnS : n * (S / n) = S :=
      mul_div_cancel_of_imp' fun h ↦ by simp [hS, Nat.cast_eq_zero.1 (hn ▸ h)]
    obtain ⟨hle, hatt⟩ := glrWindow_attained hϑW.1 hψa.continuousOn n (S / n) ϑ
    rw [← hG ω] at hle hatt
    have hle' := (glrWindow_attained hϑW.1 hψa.continuousOn n (S / n) s).1
    change ∀ t ∈ _, _ ≤ G' (σ ω) ω at hle'
    -- `𝒢_σ(ϑ) = E_σ(u) + 𝒢_σ(ϑ - u)`
    have hshift : G ω ≤ E ω + G' (σ ω) ω := by
      obtain ⟨t, ht, h⟩ := hatt
      have h4 := hle' t ht
      have h5 : n * ((t - ϑ) * (S / n) - ψ t + ψ ϑ) = -u * (n * (S / n)) +
          n * (ψ ϑ - ψ s) + n * ((t - s) * (S / n) - ψ t + ψ s) := by rw [hs]; ring
      rw [h5, hnS] at h
      linarith
    by_cases hB : L / 2 ≤ G ω
    · rw [ite_eq_left hB]
      have hG0 : 0 < G ω := by linarith
      by_cases hB1 : G' (σ ω) ω ≤ G ω / (8 * r)
      · obtain ⟨b1, b2⟩ := glrWindow_bracket hu huu hψa hvm hvmW hvpW hn0 hG0 hle hatt hle' hB1
        have hnn : n₀ ≤ n := by
          rw [hn₀, div_le_iff₀ (by positivity)]; linarith
        have hnpos : 0 < n := hn₀0.trans_le hnn
        have hlog : l + log (n / n₀) ≤ log (G ω) := by
          rw [hl, ← log_mul (by positivity) (by positivity)]
          refine log_le_log (by positivity) (le_trans (le_of_eq ?_) b1)
          rw [hn₀, hr]; field_simp; norm_num
        refine (ENNReal.ofReal_le_ofReal (q := H ω + V ω + (G' (σ ω) ω - 1 / 2 * log (n / n₀)))
          (by linarith)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
        exact le_add_right (le_iSup₂_of_le (σ ω) hnn le_rfl)
      · have h4 : G ω < 8 * r * G' (σ ω) ω := by
          rw [not_le, div_lt_iff₀ (by positivity)] at hB1; linarith
        have h5 : G' (σ ω) ω ≤ M ω := le_ciSup (f := fun n : Fin N ↦ G' n ω)
          (Finite.bddAbove_range _) ⟨σ ω, Nat.lt_succ_of_le (Nat.le_floor (hσn ω))⟩
        have h6 : y₀ ≤ M ω := by
          refine le_trans ?_ h5
          rw [hy₀, div_le_iff₀ (by positivity)]; linarith
        have h7 : 0 ≤ log (G ω) := log_nonneg (by linarith)
        have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 8 * r)
        rw [indicator_of_mem (show ω ∈ D from h6), ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal (q := H ω + V ω + (8 * r * (M ω - y₀) +
          (8 * r * y₀ + 1 / 2 * l))) (by linarith)).trans
          (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
        exact le_add_left ENNReal.ofReal_add_le
    · rw [ite_eq_right hB, add_zero]
      exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  -- the expectation
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hHVi.aemeasurable.ennreal_ofReal,
    lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_indicator_const hDm]
  calc _ ≤ ENNReal.ofReal (L + 2 * r + 2) + (ENNReal.ofReal (6.16 + log (1 + 2 * r)) +
        (ENNReal.ofReal (8 * r) * ENNReal.ofReal (2 * J * exp (-(y₀ / 2))) +
          ENNReal.ofReal (8 * r * y₀ + 1 / 2 * l) * ENNReal.ofReal (J * exp (-(y₀ / 2))))) := by
        gcongr
        · exact lintegral_ofReal_sub_le_of_tail hMm.aemeasurable hJ0 hy₀0.le htail
        · exact htail y₀ hy₀0
    _ ≤ _ := by
        have hlr : 0 ≤ log (1 + 2 * r) := log_nonneg (by linarith)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hJε
          (by positivity : 0 ≤ 8 * r * (y₀ + 2) + 1 / 2 * l)
        linarith

/-- **The numerical comparisons of the localized form** (Step 6' of the proof of [INC-P009, Lemma
`lem:mixture`(ii)]): the bound of (ii) is at most `e^{-L/2 - 2 √(r L) - 2 r} / (2 L)`, the crude
bound, and at most `e^{-2 r} Λ √(L / (18 r)) / (2.4 √(π r)) · b e^{-K / b}`, `b = 1 - 1 / L`,
`K = L + 2 r + 2 + C_E(r) + ε_A + (1/2) log (L / (18 r)) ε_B`, `C_E(r) = 6.16 + log (1 + 2 r)`. -/
lemma mixture_localized_constant_le {r L Λ εA εB p : ℝ} (hr : 1 ≤ r) (hLr : 24 * r ≤ L)
    (hL : 20 ≤ L) (hΛ : 0 ≤ Λ) (hεA : 0 ≤ εA) (hεB : 0 ≤ εB) (hΛL : Λ * √L ≤ exp (L / 8))
    (hp : p = 0.0526 * exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) *
      exp (-(1.1 * εA) - εB * log L) * Λ * √L * exp (-L)) :
    p ≤ exp (-(L / 2 + 2 * √(r * L) + 2 * r)) * (1 / (2 * L)) ∧
      p ≤ exp (-(2 * r)) / (2.4 * √(π * r)) * (Λ * √(L / (18 * r))) *
        ((1 - 1 / L) * exp (-((L + 2 * r + 2 + (6.16 + log (1 + 2 * r)) + εA +
          1 / 2 * log (L / (18 * r)) * εB) / (1 - 1 / L)))) := by
  subst hp
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := by linarith
  have hlogL : 0 ≤ log L := log_nonneg (by linarith)
  have hR : 1 ≤ (1 + 2 * r) ^ (1.1 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  constructor
  · have hamgm : 2 * √(r * L) ≤ 3 * r + L / 3 := by
      linarith [sqrt_le_iff.2 (⟨by positivity, by nlinarith [sq_nonneg (3 * r - L / 3)]⟩ :
        0 ≤ (3 * r + L / 3) / 2 ∧ r * L ≤ ((3 * r + L / 3) / 2) ^ 2)]
    have hLe : L ≤ 120 * exp (L / 120) := by linarith [add_one_le_exp (L / 120)]
    have h11 : (72 : ℝ) ≤ exp 10.98 := by
      linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 10.98 by norm_num)]
    have h12 : exp (-10.98) ≤ 1 / 72 := by
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h11
    have hden : 1 ≤ r * (1 + 2 * r) ^ (1.1 : ℝ) := one_le_mul_of_one_le_of_one_le hr hR
    have he1 : exp (-(1.1 * εA) - εB * log L) ≤ 1 := exp_le_one_iff.2 (by
      nlinarith [mul_nonneg hεB hlogL])
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc _ = 0.0526 * (exp (-10.98) * exp (-(4.2 * r))) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) *
          exp (-(1.1 * εA) - εB * log L) * (Λ * √L) * exp (-L) * (2 * L) := by
          rw [← exp_add]; ring_nf
      _ ≤ 0.0526 * (1 / 72 * exp (-(4.2 * r))) / 1 * 1 * exp (L / 8) * exp (-L) *
          (2 * (120 * exp (L / 120))) := by gcongr
      _ = 0.0526 * 240 / 72 * exp (-(4.2 * r) + L / 8 + -L + L / 120) := by
          simp only [exp_add]; ring
      _ ≤ 1 * exp (-(L / 2 + 2 * √(r * L) + 2 * r)) := by
          gcongr
          · norm_num
          · linarith
      _ = _ := one_mul _
  · have hb0 : 0 < 1 - 1 / L := sub_pos.2 ((div_lt_one hL0).2 (by linarith))
    have hb : 0.95 ≤ 1 - 1 / L := by
      have : 1 / L ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hL
      linarith
    set C := log (1 + 2 * r) with hC
    have hC0 : 0 ≤ C := log_nonneg (by linarith)
    set l := log (L / (18 * r)) with hl
    have hl0 : 0 ≤ l := log_nonneg ((one_le_div (by positivity)).2 (by linarith))
    have hlL : l ≤ log L := log_le_log (by positivity) (div_le_self hL0.le (by linarith))
    have hinv : (1 - 1 / L)⁻¹ ≤ 1 + 2 / L ∧ (1 - 1 / L)⁻¹ ≤ 1.1 := by
      constructor
      · rw [inv_le_iff_one_le_mul₀ hb0]
        have : (1 + 2 / L) * (1 - 1 / L) = 1 + (1 - 2 / L) / L := by field_simp; ring
        rw [this]
        have h2 : 2 / L ≤ 1 := (div_le_one hL0).2 (by linarith)
        have : 0 ≤ (1 - 2 / L) / L := div_nonneg (by linarith) hL0.le
        linarith
      · rw [inv_le_iff_one_le_mul₀ hb0]; linarith
    have hKb : (L + 2 * r + 2 + (6.16 + C) + εA + 1 / 2 * l * εB) / (1 - 1 / L) ≤
        L + 2 + 1.1 * (2 * r + 2 + (6.16 + C) + εA) + εB * log L := by
      rw [div_eq_mul_inv]
      have h1 : L * (1 - 1 / L)⁻¹ ≤ L + 2 :=
        (mul_le_mul_of_nonneg_left hinv.1 hL0.le).trans_eq (by field_simp)
      have h2 := mul_le_mul_of_nonneg_left hinv.2
        (by positivity : 0 ≤ 2 * r + 2 + (6.16 + C) + εA)
      have h3 : 1 / 2 * l * εB * (1 - 1 / L)⁻¹ ≤ εB * log L :=
        calc _ ≤ 1 / 2 * log L * εB * 1.1 := by gcongr; exact hinv.2
          _ ≤ _ := by linarith [mul_nonneg hεB hlogL]
      linarith
    have h2 : 0.95 * exp (-(L + 2 + 1.1 * (2 * r + 2 + (6.16 + C) + εA) + εB * log L)) ≤
        (1 - 1 / L) *
          exp (-((L + 2 * r + 2 + (6.16 + C) + εA + 1 / 2 * l * εB) / (1 - 1 / L))) := by
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hrp : (1 + 2 * r) ^ (1.1 : ℝ) = exp (1.1 * C) := by
      rw [rpow_def_of_pos (by linarith), mul_comm]
    have hs : √(π * r) * √(18 * r) ≤ 7.52 * r := by
      rw [← sqrt_mul (by positivity)]
      exact sqrt_le_iff.2 ⟨by positivity, by nlinarith [pi_lt_d4, sq_nonneg r]⟩
    have hs1 : √(L / (18 * r)) = √L / √(18 * r) := sqrt_div hL0.le _
    rw [hrp, hs1]
    set E := exp (-(2 * r)) * exp (-(L + 2 + 1.1 * (2 * r + 2 + (6.16 + C) + εA) + εB * log L))
      with hE
    have he : exp (-10.98 - 4.2 * r) / exp (1.1 * C) * exp (-(1.1 * εA) - εB * log L) *
        exp (-L) ≤ E := by
      rw [hE, ← exp_sub, ← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by linarith)
    calc _ = 0.0526 / r * (Λ * √L) * (exp (-10.98 - 4.2 * r) / exp (1.1 * C) *
          exp (-(1.1 * εA) - εB * log L) * exp (-L)) := by field_simp
      _ ≤ 0.95 / (2.4 * (7.52 * r)) * (Λ * √L) * E := by
          gcongr ?_ * _ * ?_
          rw [div_le_div_iff₀ hr0 (by positivity)]; nlinarith
      _ ≤ 0.95 / (2.4 * (√(π * r) * √(18 * r))) * (Λ * √L) * E := by gcongr
      _ = _ := by rw [hE]; field_simp

/-- **The localized mixture lemma** ([INC-P009, Lemma `lem:mixture`(ii)]): `mixture_transfer` with
the cost `δ |S_n - n ψ'(ϑ)| + 1{𝒢_n ≥ L/2} (𝒢_n - (1/2) log 𝒢_n + (1/2) log (L / (18 r)))`, `𝒢_n`
the likelihood ratio at `ϑ` over the window `[ϑ - 2 u₁, ϑ]`. The hypothesis `ϑ ∈ Θ` is implied by
`W ⊆ Θ` and is not used. -/
@[nolint unusedArguments]
theorem mixture_lower_localized (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {ϑ u₀ u₁ L δ : ℝ} (_hϑ : ϑ ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hL : 0 < L)
    (hδ : δ ∈ Set.Icc 0 (u₀ / L))
    (hW : Set.Icc (ϑ - 2 * u₁) (ϑ + δ) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → MeasureTheory.Measure Ω)
    (hℙ : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), MeasureTheory.IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), ProbabilityTheory.iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ),
      ProbabilityTheory.IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Set.Icc (ϑ - 2 * u₁) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
    {τ : Ω → ℕ∞}
    (hτ : ∀ n : ℕ, @MeasurableSet Ω
      (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
      {ω | τ ω ≤ n})
    (hH : ∀ u ∈ Set.Icc u₀ u₁,
      ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u))
          (𝔪.expFamily id ϑ)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(ℙ (ϑ - u)) ≤
        ENNReal.ofReal L) :
    let r := vp / vm
    let nst := 4 * L ^ 2 / (vm * u₀ ^ 2)
    let J : ℝ := ⌊Real.logb 2 nst⌋₊ + 1
    let εB := Real.exp (-(L / (64 * r)))
    let εA := 8 * r * (L / (16 * r) + 2) * εB
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    max (24 * r) 20 ≤ L → Real.log (u₁ / u₀) * √L ≤ Real.exp (L / (8 * r)) →
      2 * J ≤ Real.exp (L / (64 * r)) →
      ENNReal.ofReal (cE' * Real.exp (-(1.1 * εA) - εB * Real.log L) * Real.log (u₁ / u₀) * √L *
          Real.exp (-L)) ≤
        ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal nst} := by
  intro r nst J εB εA cE' hLmax hΛL hJ
  set ψ := cgf id 𝔪 with hψdef
  set d := deriv ψ ϑ with hd
  have hu₁ : 0 < u₁ := hu₀.trans hu₀₁
  have e2 : (1 + 1) * u₁ = 2 * u₁ := by ring
  have hsub : Icc (ϑ - 2 * u₁) ϑ ⊆ Icc (ϑ - 2 * u₁) (ϑ + δ) :=
    Icc_subset_Icc_right (by linarith [hδ.1])
  have hϑW : ϑ ∈ Icc (ϑ - 2 * u₁) (ϑ + δ) := hsub ⟨by linarith, le_rfl⟩
  have hr1 : 1 ≤ r := (one_le_div hvm).2 ((hvmW ϑ hϑW).trans (hvpW ϑ hϑW))
  have hL24 : 24 * r ≤ L := (le_max_left _ _).trans hLmax
  have hL20 : 20 ≤ L := (le_max_right _ _).trans hLmax
  have hψm : Measurable ψ := ProbabilityTheory.measurable_cgf aemeasurable_id
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - 2 * u₁) (ϑ + δ)) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  -- the mixing law
  have hint : ∫ u in Icc u₀ u₁, u⁻¹ = log (u₁ / u₀) := by
    rw [← integral_inv_of_pos hu₀ hu₁, intervalIntegral.integral_of_le hu₀₁.le,
      integral_Icc_eq_integral_Ioc]
  have hΛ0 : 0 < log (u₁ / u₀) := log_pos ((one_lt_div hu₀).2 hu₀₁)
  obtain ⟨hρ1, hae⟩ := isProbabilityMeasure_mixingLaw measurableSet_Icc hu₀ subset_rfl (hint ▸ hΛ0)
  -- the likelihood ratio at `ϑ` and the cost
  set g : ℕ → ℝ → ℝ := fun n a ↦ ⨆ t : Icc (ϑ - 2 * u₁) ϑ,
    (n : ℝ) * ((t - ϑ) * (a / n) - ψ t + ψ ϑ) with hg
  have hgm : ∀ n, Measurable (g n) := fun n ↦
    (measurable_iSup_glrWindow (hψa.mono hsub).continuousOn n ϑ).comp (measurable_id.div_const _)
  have hgx : ∀ (n : ℕ) (x : ℝ), g n (n * x) = ⨆ t : Icc (ϑ - 2 * u₁) ϑ,
      (n : ℝ) * ((t - ϑ) * x - ψ t + ψ ϑ) := fun n x ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg]
    · simp only [hg]; rw [mul_div_cancel_left₀ x (by positivity)]
  have hlr : 0 ≤ log (1 + 2 * r) := log_nonneg (by linarith)
  have hl0 : 0 ≤ log (L / (18 * r)) := log_nonneg ((one_le_div (by positivity)).2 (by linarith))
  have hεB : 0 ≤ εB := (exp_pos _).le
  have hεA : 0 ≤ εA := by positivity
  have hqκ : 1 / (4 * r) ≤ 1 ^ 2 / (r * (1 + 2 * 1)) / (1 + 1 ^ 2 / (r * (1 + 2 * 1))) := by
    rw [show (1 : ℝ) ^ 2 / (r * (1 + 2 * 1)) / (1 + 1 ^ 2 / (r * (1 + 2 * 1))) = 1 / (3 * r + 1) by
      field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hq2 : L / (8 * r) = 1 / (4 * r) * L / 2 := by
    rw [one_div_mul_eq_div, div_div]; congr 1; ring
  have hpw := fun (n : ℕ) (x : ℝ) (hn : (n : ℝ) ≤ nst) ↦ mixture_pointwise (ε := 1) hψm hu₀ hu₀₁
    ⟨one_pos, le_rfl⟩ hδ (by rwa [e2]) hvm (by rwa [e2]) (by rwa [e2]) measurableSet_Icc subset_rfl
    (hint ▸ hΛ0) (by linarith : 4 * r ≤ L) (by positivity) le_rfl hqκ
    (by rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith)
    (by rw [hint]; exact hΛL.trans_eq (by rw [hq2])) (Nat.cast_nonneg n) hn (x := x)
    (G := g n (n * x)) (by rw [e2]; exact hgx n x)
  have hsq : ∀ z : ℝ, 0 < z → exp (1 / 2 * log z) = √z := fun z hz ↦ by
    rw [sqrt_eq_rpow, rpow_def_of_pos hz, mul_comm]
  have hT := mixture_localized_constant_le (εA := εA) (εB := εB) (p := cE' *
    exp (-(1.1 * εA) - εB * log L) * log (u₁ / u₀) * √L * exp (-L)) hr1 hL24 hL20 hΛ0.le hεA hεB
    (hΛL.trans (exp_le_exp.2 (div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith)))) rfl
  refine mixture_transfer 𝔪 hu₀ (by linarith) (by linarith) hδ.1 hW hvm hvmW hvpW hnst ℙ hℙ hXm hUm
    hX hXind hU hUlaw hτ subset_rfl hH hae (y := fun n a ↦ δ * |a - n * d| + if L / 2 ≤ g n a then
      g n a - 1 / 2 * log (g n a) + 1 / 2 * log (L / (18 * r)) else 0)
    (B := fun n ↦ {a | L / 2 ≤ g n a})
    (fun n ↦ (by fun_prop : Measurable fun a : ℝ ↦ δ * |a - n * d|).add
      (.ite (measurableSet_le measurable_const (hgm n)) (by have := hgm n; fun_prop)
        measurable_const))
    (fun n ↦ measurableSet_le measurable_const (hgm n)) (by positivity) (by positivity)
    (fun n x hn hB ↦ ?_) (fun n x hn hB ↦ (hpw n x hn).2 (not_le.1 hB).le)
    (fun u hu σ hσm hσ hσn hc ↦ ?_) hT.1 hT.2
  · have hB' : L / 2 ≤ g n (n * x) := hB
    have hg0 : 0 < g n (n * x) := by linarith
    refine le_trans (le_of_eq ?_) ((hpw n x hn).1 hB)
    rw [ite_eq_left hB', hint]
    congr 2
    change _ = exp (-(2 * r)) / (2.4 * √(π * r)) * (log (u₁ / u₀) * √(g n (n * x))) *
      exp (-(δ * |n * x - n * d| + g n (n * x)))
    rw [show -(δ * |n * x - n * d| + (g n (n * x) - 1 / 2 * log (g n (n * x)) +
        1 / 2 * log (L / (18 * r)))) = -(δ * |n * x - n * d| + g n (n * x)) +
        1 / 2 * log (g n (n * x)) - 1 / 2 * log (L / (18 * r)) by ring, exp_sub, exp_add,
      hsq _ hg0, hsq _ (by positivity)]
    have : √(L / (18 * r)) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    field_simp
  · have huW : ϑ - u ∈ Icc (ϑ - 2 * u₁) (ϑ + δ) := ⟨by linarith [hu.2], by linarith [hu.1, hδ.1]⟩
    have := hℙ _ huW
    exact lintegral_stopped_localized_cost_le 𝔪 h𝔪 (hu₀.trans_le hu.1) hu.2 (hsub.trans hW) hvm
      (fun t ht ↦ hvmW t (hsub ht)) (fun t ht ↦ hvpW t (hsub ht)) hL24 hδ.1
      (hδ.2.trans (by have := hu.1; gcongr)) hXm hUm (hX _ huW) (hXind _ huW) (hU _ huW) hσm hσ hnst
      hσn hc hJ fun ω ↦ rfl

end Incognita.P009
