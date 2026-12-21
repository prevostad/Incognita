/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.BlocksKl

/-! # P009, `lem:maximal`: the windowed maximal inequality

[INC-P009, Lemma `lem:maximal`]: for `w₋ ≤ λ ≤ w₊` in `Θ`, samples i.i.d. of law `P_λ` and the
generalized likelihood ratio `𝒢_n(λ) = max_{t ∈ [w₋, w₊]} n f_{x̄_n}(t; λ)`,
`f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)`, `P_λ(∃ n ∈ [N, 2N) : 𝒢_n(λ) ≥ y) ≤ 2 e^{-y/2}`
(`glr_window_maximal`).

* `exists_alternative_right`, `exists_alternative_left`: the paper's choice of a single
  alternative `λ₊ ∈ [λ, w₊]` (resp. `λ₋ ∈ [w₋, λ]`), depending on `c > 0` only, with
  `c ≤ f_x(λ_±; λ)` whenever `c ≤ f_x(t; λ)` for some `t` on the same side: `λ_±` solves
  `I(λ_±, λ) = c` if possible (intermediate value theorem), and is the end of the window
  otherwise. They are stated for any function with tangent lines (`ψ(s) + g(s)(t - s) ≤ ψ(t)`), so
  that the left case is the right case for `t ↦ ψ(-t)`: the paper's reflection of the family, done
  on `ψ` only.
* `glr_window_maximal`: the maximum over the compact window is attained at some `t`; on the side
  of `t`, the likelihood ratio `∏_{i < n} dP_{λ_±}/dP_λ (X_i) = e^{n f_{x̄_n}(λ_±; λ)}` exceeds
  `e^{y/2}` (`c = y/(2N)`), and Ville's inequality
  (`Incognita.measure_exists_le_prod_le_of_iIndepFun`) bounds each side by `e^{-y/2}`.
* `glr_window_expected_max`: [INC-P009, Corollary `cor:maximal`],
  `E_λ[max_{0 ≤ n ≤ n̄} 𝒢_n(λ)] ≤ 2 log (2 J(n̄)) + 2`, by the dyadic blocks, the layer cake formula
  and `glr_window_maximal`; `measurable_iSup_glrWindow` gives the measurability it needs.
-/

@[expose] public section

open MeasureTheory Set

namespace Incognita.P009

section Alternative

variable {ψ g : ℝ → ℝ} {l w : ℝ}

/-- The alternative on the right in the proof of [INC-P009, Lemma `lem:maximal`]: let `ψ` have the
tangent lines `ψ(s) + g(s) (t - s) ≤ ψ(t)` on `[λ, w]`, with
`D(s) = ψ(λ) - ψ(s) - g(s) (λ - s)` continuous there, and `c > 0`. There is `λ₊ ∈ [λ, w]` with
`c ≤ f_x(λ₊; λ)` for every `x` such that `c ≤ f_x(t; λ)` for some `t ∈ [λ, w]`, where
`f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)`. -/
lemma exists_alternative_right (hlw : l ≤ w)
    (htan : ∀ s ∈ Icc l w, ∀ t ∈ Icc l w, ψ s + g s * (t - s) ≤ ψ t)
    (hcont : ContinuousOn (fun s ↦ ψ l - ψ s - g s * (l - s)) (Icc l w)) {c : ℝ} (hc : 0 < c) :
    ∃ lp ∈ Icc l w, ∀ x : ℝ, ∀ t ∈ Icc l w, c ≤ (t - l) * x - ψ t + ψ l →
      c ≤ (lp - l) * x - ψ lp + ψ l := by
  -- `f_x(t) ≤ D(s) + (t - λ) (x - g(s))`, by the tangent line at `s`
  have key : ∀ s ∈ Icc l w, ∀ t ∈ Icc l w, ∀ x : ℝ,
      (t - l) * x - ψ t + ψ l ≤ (ψ l - ψ s - g s * (l - s)) + (t - l) * (x - g s) := by
    intro s hs t ht x
    have := htan s hs t ht
    nlinarith
  by_cases hcw : c ≤ ψ l - ψ w - g w * (l - w)
  · -- `λ₊` solves `D(λ₊) = c`
    obtain ⟨lp, hlp, hDlp⟩ := intermediate_value_Icc hlw hcont
      ⟨by simp only [sub_self, mul_zero]; exact hc.le, hcw⟩
    simp only at hDlp
    refine ⟨lp, hlp, fun x t ht hct ↦ ?_⟩
    have hx : g lp ≤ x := by
      by_contra hx
      push Not at hx
      have h1 := key lp hlp t ht x
      rcases eq_or_lt_of_le ht.1 with htl | htl
      · rw [← htl] at hct
        simp only [sub_self, zero_mul, zero_sub, neg_add_cancel] at hct
        linarith
      · have : (t - l) * (x - g lp) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        linarith
    have h2 : 0 ≤ (lp - l) * (x - g lp) := mul_nonneg (by linarith [hlp.1]) (by linarith)
    nlinarith
  · -- `λ₊ = w`
    push Not at hcw
    refine ⟨w, ⟨hlw, le_rfl⟩, fun x t ht hct ↦ ?_⟩
    have hx : g w < x := by
      by_contra hx
      push Not at hx
      have h1 := key w ⟨hlw, le_rfl⟩ t ht x
      have : (t - l) * (x - g w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith)
      linarith
    have h1 := htan w ⟨hlw, le_rfl⟩ t ht
    have h2 : 0 ≤ (w - t) * (x - g w) := mul_nonneg (by linarith [ht.2]) (by linarith)
    nlinarith

/-- The alternative on the left in the proof of [INC-P009, Lemma `lem:maximal`]:
`exists_alternative_right` for `t ↦ ψ(-t)`, of slopes `t ↦ -g(-t)`, at `-λ` and `-w` (the paper's
reflection of the family). -/
lemma exists_alternative_left (hwl : w ≤ l)
    (htan : ∀ s ∈ Icc w l, ∀ t ∈ Icc w l, ψ s + g s * (t - s) ≤ ψ t)
    (hcont : ContinuousOn (fun s ↦ ψ l - ψ s - g s * (l - s)) (Icc w l)) {c : ℝ} (hc : 0 < c) :
    ∃ lm ∈ Icc w l, ∀ x : ℝ, ∀ t ∈ Icc w l, c ≤ (t - l) * x - ψ t + ψ l →
      c ≤ (lm - l) * x - ψ lm + ψ l := by
  have hmem : ∀ s ∈ Icc (-l) (-w), -s ∈ Icc w l := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmem' : ∀ s ∈ Icc w l, -s ∈ Icc (-l) (-w) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hf : ∀ a b : ℝ, (-a - -l) * -b - ψ (- -a) + ψ (- -l) = (a - l) * b - ψ a + ψ l := by
    intro a b
    simp only [neg_neg]
    ring
  obtain ⟨lp, hlp, h⟩ := exists_alternative_right (ψ := fun s ↦ ψ (-s)) (g := fun s ↦ -g (-s))
    (l := -l) (w := -w) (by linarith) (fun s hs t ht ↦ by
      have := htan (-s) (hmem s hs) (-t) (hmem t ht)
      nlinarith) (by
      have he : (fun s ↦ ψ (-(-l)) - ψ (-s) - -g (-s) * (-l - s)) =
          (fun s ↦ ψ l - ψ s - g s * (l - s)) ∘ Neg.neg := by
        funext s
        simp only [neg_neg, Function.comp_apply]
        ring
      rw [he]
      exact hcont.comp continuousOn_neg hmem) hc
  refine ⟨-lp, hmem lp hlp, fun x t ht hct ↦ ?_⟩
  have := h (-x) (-t) (hmem' t ht) (by rw [hf]; exact hct)
  have e : (lp - -l) * -x = (-lp - l) * x := by ring
  rwa [e, neg_neg] at this

end Alternative

/-- **[INC-P009, Lemma `lem:maximal`]**: for `w₋ ≤ λ ≤ w₊` in `Θ`, `X` i.i.d. of law `P_λ`, `N ≥ 1`
and `y > 0`, `P_λ(∃ n ∈ [N, 2N) : 𝒢_n(λ) ≥ y) ≤ 2 e^{-y/2}`, where `𝒢_n(λ)` is the supremum of
`n f_{x̄_n}(t; λ)` over `t ∈ [w₋, w₊]`. The hypotheses "not supported on a single point" and
`SigmaFinite 𝔪` are not used. -/
@[nolint unusedArguments]
theorem glr_window_maximal (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp l : ℝ} (hwm : wm ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hwp : wp ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (hlm : wm ≤ l)
    (hlp : l ≤ wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    ℙ {ω | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ y ≤ G n ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(y / 2))) := by
  intro ψ G
  set Θ := ProbabilityTheory.integrableExpSet id 𝔪 with hΘ
  have hsub : Icc wm wp ⊆ interior Θ :=
    (ProbabilityTheory.convex_integrableExpSet.interior.ordConnected).out
      hwm hwp
  have hwl : wm ≤ wp := hlm.trans hlp
  have hψc : ContinuousOn ψ (Icc wm wp) :=
    ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hsub
  have hψ'c : ContinuousOn (deriv ψ) (Icc wm wp) :=
    ProbabilityTheory.analyticOnNhd_cgf.deriv.continuousOn.mono hsub
  have htan : ∀ s ∈ Icc wm wp, ∀ t ∈ Icc wm wp, ψ s + deriv ψ s * (t - s) ≤ ψ t :=
    fun s hs t ht ↦ Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hsub hs) (interior_subset (hsub ht))
  have hcont : ContinuousOn (fun s ↦ ψ l - ψ s - deriv ψ s * (l - s)) (Icc wm wp) :=
    (continuousOn_const.sub hψc).sub (hψ'c.mul (continuousOn_const.sub continuousOn_id))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set c := y / (2 * N) with hcdef
  have hc : 0 < c := by positivity
  have hleft : Icc wm l ⊆ Icc wm wp := Icc_subset_Icc le_rfl hlp
  have hright : Icc l wp ⊆ Icc wm wp := Icc_subset_Icc hlm le_rfl
  obtain ⟨lm, hlm', hlmc⟩ := exists_alternative_left hlm
    (fun s hs t ht ↦ htan s (hleft hs) t (hleft ht)) (hcont.mono hleft) hc
  obtain ⟨lp, hlp', hlpc⟩ := exists_alternative_right hlp
    (fun s hs t ht ↦ htan s (hright hs) t (hright ht)) (hcont.mono hright) hc
  -- Ville's inequality for the likelihood ratio of a fixed alternative `a ∈ [w₋, w₊]`
  have hville : ∀ a ∈ Icc wm wp, ℙ {ω | ∃ n : ℕ, ENNReal.ofReal (Real.exp (y / 2)) ≤
      ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp ((a - l) * X i ω + ψ l - ψ a))} ≤
      ENNReal.ofReal (Real.exp (-(y / 2))) := by
    intro a ha
    have ha' : a ∈ Θ := interior_subset (hsub ha)
    have hl' : l ∈ Θ := interior_subset (hsub ⟨hlm, hlp⟩)
    set e : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (Real.exp ((a - l) * x + ψ l - ψ a)) with hedef
    have he : Measurable e := by fun_prop
    have heμ : ∫⁻ x, e x ∂(𝔪.expFamily id l) ≤ 1 := by
      have h := Measure.withDensity_expFamily ha' hl'
      have := Measure.isProbabilityMeasure_expFamily ha' (ρ := 𝔪) (T := id)
      have h1 : ∫⁻ x, e x ∂(𝔪.expFamily id l) = (𝔪.expFamily id a) Set.univ := by
        rw [← h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rfl
      rw [h1, measure_univ]
    have h := Incognita.measure_exists_le_prod_le_of_iIndepFun hX hXind he heμ
      (ENNReal.ofReal (Real.exp (y / 2)))
    rwa [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] at h
  -- on the event, one of the two likelihood ratios exceeds `e^{y/2}`
  have hevent : {ω | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ y ≤ G n ω} ⊆
      {ω | ∃ n : ℕ, ENNReal.ofReal (Real.exp (y / 2)) ≤
        ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp ((lm - l) * X i ω + ψ l - ψ lm))} ∪
      {ω | ∃ n : ℕ, ENNReal.ofReal (Real.exp (y / 2)) ≤
        ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp ((lp - l) * X i ω + ψ l - ψ lp))} := by
    rintro ω ⟨n, hNn, hn2, hyG⟩
    have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have hn2' : (n : ℝ) < 2 * N := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := hN0.trans_le hNn'
    set S := ∑ i ∈ Finset.range n, X i ω with hS
    have : Nonempty (Icc wm wp) := (nonempty_Icc.2 hwl).to_subtype
    -- the supremum over the compact window is attained
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hwl)
      (f := fun t ↦ (n : ℝ) * ((t - l) * (S / n) - ψ t + ψ l)) (by fun_prop)
    have hGt : y ≤ n * ((t - l) * (S / n) - ψ t + ψ l) :=
      hyG.trans (ciSup_le fun s ↦ hmax s.property)
    have hct : c ≤ (t - l) * (S / n) - ψ t + ψ l := by
      have h1 : y / n ≤ (t - l) * (S / n) - ψ t + ψ l := (div_le_iff₀' hn0).2 hGt
      exact (div_lt_div_of_pos_left hy hn0 hn2').le.trans h1
    -- an alternative `a` with `c ≤ f_{x̄_n}(a; λ)` has a likelihood ratio at least `e^{y/2}`
    have hprod : ∀ a, c ≤ (a - l) * (S / n) - ψ a + ψ l →
        ENNReal.ofReal (Real.exp (y / 2)) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp ((a - l) * X i ω + ψ l - ψ a)) := by
      intro a ha
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hsum : ∑ i ∈ Finset.range n, ((a - l) * X i ω + ψ l - ψ a) =
          n * ((a - l) * (S / n) - ψ a + ψ l) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring
      rw [hsum]
      have hNc : y / 2 = N * c := by rw [hcdef]; field_simp
      rw [hNc]
      have : (N : ℝ) * c ≤ n * c := mul_le_mul_of_nonneg_right hNn' hc.le
      have : (n : ℝ) * c ≤ n * ((a - l) * (S / n) - ψ a + ψ l) :=
        mul_le_mul_of_nonneg_left ha hn0.le
      linarith
    rcases le_total t l with htl | htl
    · exact Or.inl ⟨n, hprod lm (hlmc (S / n) t ⟨ht.1, htl⟩ hct)⟩
    · exact Or.inr ⟨n, hprod lp (hlpc (S / n) t ⟨htl, ht.2⟩ hct)⟩
  calc ℙ {ω | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ y ≤ G n ω}
      ≤ ENNReal.ofReal (Real.exp (-(y / 2))) + ENNReal.ofReal (Real.exp (-(y / 2))) :=
        (measure_mono hevent).trans ((measure_union_le _ _).trans
          (add_le_add (hville lm (hleft hlm')) (hville lp (hright hlp'))))
    _ = ENNReal.ofReal (2 * Real.exp (-(y / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- The generalized likelihood ratio on a window,
`x ↦ ⨆_{t ∈ [w₋, w₊]} c ((t - λ) x - ψ(t) + ψ(λ))`, is measurable when `ψ` is continuous on the
window: a supremum of continuous functions, bounded above on the compact window, is lower
semicontinuous. -/
lemma measurable_iSup_glrWindow {ψ : ℝ → ℝ} {wm wp : ℝ} (hψ : ContinuousOn ψ (Icc wm wp))
    (c l : ℝ) :
    Measurable fun x : ℝ ↦ ⨆ t : Icc wm wp, c * ((t - l) * x - ψ t + ψ l) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_ciSup (fun x ↦ ?_)
    fun t ↦ (by fun_prop : Continuous _).lowerSemicontinuous)
  have hc : ContinuousOn (fun t ↦ c * ((t - l) * x - ψ t + ψ l)) (Icc wm wp) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨t, t.property, rfl⟩⟩

/-- **[INC-P009, Corollary `cor:maximal`]**: in the setting of `lem:maximal`, for every real
`n̄ ≥ 1`, `E_λ[max_{0 ≤ n ≤ n̄} 𝒢_n(λ)] ≤ 2 log (2 J(n̄)) + 2` with `J(n̄) = ⌊log₂ n̄⌋ + 1`, and
`e^{2 (2 log (2 J(n̄)) + 2)} = 16 e⁴ J(n̄)⁴`. The paper's proof: the blocks `[2^j, 2^{j+1})`,
`j < J(n̄)`, cover `[1, n̄]`; with `y₀ = 2 log (2 J(n̄))`, the maximum is at most `y₀` plus the sum
over the blocks of the positive parts `(Y_j - y₀)_+`, whose expectations are
`∫_0^∞ P(Y_j > y₀ + s) ds ≤ 4 e^{-y₀/2}` (the layer cake formula and `glr_window_maximal`). -/
theorem glr_window_expected_max (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp l : ℝ} (hwm : wm ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hwp : wp ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (hlm : wm ≤ l)
    (hlp : l ≤ wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {nbar : ℝ} (hnbar : 1 ≤ nbar) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    let J : ℝ := ⌊Real.logb 2 nbar⌋₊ + 1
    ∫⁻ ω, ⨆ (n : ℕ) (_ : (n : ℝ) ≤ nbar), ENNReal.ofReal (G n ω) ∂ℙ ≤
        ENNReal.ofReal (2 * Real.log (2 * J) + 2) ∧
      Real.exp (2 * (2 * Real.log (2 * J) + 2)) = 16 * Real.exp 4 * J ^ 4 := by
  intro ψ G J
  set K : ℕ := ⌊Real.logb 2 nbar⌋₊ + 1 with hK
  have hJK : J = K := by simp only [J, K, Nat.cast_add, Nat.cast_one]
  have hJ1 : 1 ≤ J := by
    simp only [J]
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌊Real.logb 2 nbar⌋₊)]
  refine ⟨?_, ?_⟩
  swap
  · rw [show 2 * (2 * Real.log (2 * J) + 2) = 4 * Real.log (2 * J) + 4 by ring, Real.exp_add,
      show (4 : ℝ) * Real.log (2 * J) = ((4 : ℕ) : ℝ) * Real.log (2 * J) by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]
    ring
  set y0 := 2 * Real.log (2 * J) with hy0def
  have hy0 : 0 < y0 := mul_pos two_pos (Real.log_pos (by linarith))
  have hexp_y0 : Real.exp (-(y0 / 2)) = 1 / (2 * J) := by
    rw [show -(y0 / 2) = -Real.log (2 * J) by rw [hy0def]; ring, Real.exp_neg,
      Real.exp_log (by positivity), one_div]
  -- measurability of `G n`
  have hsub : Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪) :=
    (ProbabilityTheory.convex_integrableExpSet.interior.ordConnected).out hwm hwp
  have hψc : ContinuousOn ψ (Icc wm wp) :=
    ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hsub
  have hGm : ∀ n, AEMeasurable (G n) ℙ := fun n ↦
    (measurable_iSup_glrWindow hψc n l).comp_aemeasurable
      ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ (hX i).aemeasurable).div_const _)
  -- the maxima over the blocks `[2^j, 2^{j+1})`, above `y₀`
  let Y : ℕ → Ω → ℝ := fun j ω ↦
    ⨆ n : Finset.Ico (2 ^ j) (2 ^ (j + 1)), max (G n ω - y0) 0
  have hYne : ∀ j, Nonempty (Finset.Ico (2 ^ j) (2 ^ (j + 1))) := fun j ↦
    ⟨⟨2 ^ j, Finset.mem_Ico.2 ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)⟩⟩⟩
  have hYm : ∀ j, AEMeasurable (Y j) ℙ := fun j ↦
    AEMeasurable.iSup fun n ↦ ((hGm n).sub_const _).max aemeasurable_const
  have hYnn : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦
    (le_max_right (G (hYne j).some ω - y0) 0).trans
      (le_ciSup (f := fun n : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ↦ max (G n ω - y0) 0)
        (Finite.bddAbove_range _) (hYne j).some)
  -- the integral `∫_0^∞ e^{-s/2} ds = 2`
  have hint2 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 / 2 * s)) = ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  -- each block costs at most `4 e^{-y₀/2}`
  have hblock : ∀ j, ∫⁻ ω, ENNReal.ofReal (Y j ω) ∂ℙ ≤
      ENNReal.ofReal (4 * Real.exp (-(y0 / 2))) := by
    intro j
    have := hYne j
    rw [lintegral_eq_lintegral_meas_lt ℙ (ae_of_all _ (hYnn j)) (hYm j)]
    calc ∫⁻ s in Ioi 0, ℙ {ω | s < Y j ω}
        ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 * Real.exp (-((y0 + s) / 2))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
          have hs' : 0 < s := hs
          have hmax : ℙ {ω | ∃ n : ℕ, 2 ^ j ≤ n ∧ n < 2 * 2 ^ j ∧ y0 + s ≤ G n ω} ≤
              ENNReal.ofReal (2 * Real.exp (-((y0 + s) / 2))) :=
            glr_window_maximal 𝔪 h𝔪 hwm hwp hlm hlp hX hXind Nat.one_le_two_pow
              (show 0 < y0 + s by linarith)
          refine (measure_mono fun ω hω ↦ ?_).trans hmax
          have hω' : s < Y j ω := hω
          obtain ⟨⟨n, hn⟩, hlt⟩ := exists_lt_of_lt_ciSup hω'
          have hn' := Finset.mem_Ico.1 hn
          have h1 : s < G n ω - y0 := by
            rcases lt_max_iff.1 hlt with h | h
            · exact h
            · exact absurd h (not_lt.2 hs'.le)
          have h2 : n < 2 * 2 ^ j := by rw [← pow_succ']; exact hn'.2
          exact ⟨n, hn'.1, h2, by linarith⟩
      _ = ENNReal.ofReal (2 * Real.exp (-(y0 / 2))) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 / 2 * s)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
          congr 3
          ring
      _ = ENNReal.ofReal (4 * Real.exp (-(y0 / 2))) := by
          rw [hint2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- the pointwise bound: the maximum is at most `y₀` plus the sum over the blocks
  have hpt : ∀ ω, ⨆ (n : ℕ) (_ : (n : ℝ) ≤ nbar), ENNReal.ofReal (G n ω) ≤
      ENNReal.ofReal y0 + ∑ j ∈ Finset.range K, ENNReal.ofReal (Y j ω) := by
    intro ω
    refine iSup₂_le fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have : Nonempty (Icc wm wp) := (nonempty_Icc.2 (hlm.trans hlp)).to_subtype
      have hG0 : G 0 ω = 0 := by simp [G]
      rw [hG0, ENNReal.ofReal_zero]
      exact zero_le
    · set j := Nat.log 2 n with hj
      have hj1 : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0.ne'
      have hj2 : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hjK : j < K := by
        rw [hK, Nat.lt_succ_iff]
        refine Nat.le_floor ?_
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
        calc (2 : ℝ) ^ j ≤ n := by exact_mod_cast hj1
          _ ≤ nbar := hn
      have := hYne j
      calc ENNReal.ofReal (G n ω) ≤ ENNReal.ofReal (y0 + max (G n ω - y0) 0) :=
            ENNReal.ofReal_le_ofReal (by linarith [le_max_left (G n ω - y0) 0])
        _ ≤ ENNReal.ofReal y0 + ENNReal.ofReal (max (G n ω - y0) 0) := ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal y0 + ENNReal.ofReal (Y j ω) := by
            gcongr
            exact le_ciSup (f := fun n : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ↦ max (G n ω - y0) 0)
              (Finite.bddAbove_range _) ⟨n, Finset.mem_Ico.2 ⟨hj1, hj2⟩⟩
        _ ≤ ENNReal.ofReal y0 + ∑ j ∈ Finset.range K, ENNReal.ofReal (Y j ω) := by
            gcongr
            exact Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (Y j ω))
              (fun _ _ ↦ zero_le) (Finset.mem_range.2 hjK)
  calc ∫⁻ ω, ⨆ (n : ℕ) (_ : (n : ℝ) ≤ nbar), ENNReal.ofReal (G n ω) ∂ℙ
      ≤ ∫⁻ ω, (ENNReal.ofReal y0 + ∑ j ∈ Finset.range K, ENNReal.ofReal (Y j ω)) ∂ℙ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal y0 + ∑ j ∈ Finset.range K, ∫⁻ ω, ENNReal.ofReal (Y j ω) ∂ℙ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum' _ fun j _ ↦ (hYm j).ennreal_ofReal]
    _ ≤ ENNReal.ofReal y0 + ∑ _j ∈ Finset.range K, ENNReal.ofReal (4 * Real.exp (-(y0 / 2))) := by
        gcongr with j
        exact hblock j
    _ = ENNReal.ofReal (2 * Real.log (2 * J) + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hexp_y0, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hy0.le (by positivity)]
        congr 1
        rw [← hJK, hy0def]
        field_simp
        ring

end Incognita.P009
