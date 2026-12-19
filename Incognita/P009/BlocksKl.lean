/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GlrIndex
public import Incognita.ForLML.Probability.VilleIID
public import TauCeti.Analysis.SpecialFunctions.Log.Base

/-! # P009, `lem:blocks-kl`: a maximal inequality for the restricted likelihood ratio

[INC-P009, Lemma `lem:blocks-kl`], with `𝒜 = [a₁, a₂]`, `ψ = cgf id 𝔪`, the samples `X_i` i.i.d.
of law `P_λ`, `x̄_n = S_n / n` and `R(x; λ) = sup_{t ∈ [a₁, λ]} f_x(t; λ)`,
`f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)` (`Incognita.P009.GlrIndex`):

* `exists_le_glrTerm_of_lt_glrSup`: the paper's choice of a single alternative `λ₋ ∈ [a₁, λ]`,
  depending on `(c, λ)` only, with `c ≤ f_x(λ₋; λ)` for every `x` with `c < R(x; λ)`: `λ₋` solves
  `I(λ₋, λ) = c` when `c ≤ I(a₁, λ)` (intermediate value theorem for the Bregman form
  `I(t, λ) = R(ψ'(t); λ)`), and `λ₋ = a₁` otherwise;
* `blocks_kl_window`: (i), `P_λ(∃ n ∈ [N, (1 + η) N) : n R(x̄_n; λ) > ℓ) ≤ e^{-ℓ/(1+η)}`: the
  event forces the likelihood ratio `∏_{i < n} dP_{λ₋}/dP_λ (X_i) = e^{n f_{x̄_n}(λ₋; λ)}` above
  `e^{ℓ/(1+η)}`, and Ville's inequality (`Incognita.measure_exists_le_prod_le_of_iIndepFun`)
  bounds this.
-/

@[expose] public section

open MeasureTheory Set

namespace Incognita.P009

section Alternative

open ProbabilityTheory

variable {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}

/-- The alternative of the proof of [INC-P009, Lemma `lem:blocks-kl`(i)]: for `λ ∈ [a₁, a₂]` and
`c > 0` there is `λ₋ ∈ [a₁, λ]` with `c ≤ f_x(λ₋; λ) = (λ₋ - λ) x - ψ(λ₋) + ψ(λ)` for every `x`
with `c < R(x; λ)`. -/
lemma exists_le_glrTerm_of_lt_glrSup (hA : Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {l : ℝ}
    (hl : l ∈ Icc a₁ a₂) {c : ℝ} (hc : 0 < c) :
    ∃ lm ∈ Icc a₁ l, ∀ x : ℝ, c < ⨆ t : Icc a₁ l, ((t - l) * x - cgf id 𝔪 t + cgf id 𝔪 l) →
      c ≤ (lm - l) * x - cgf id 𝔪 lm + cgf id 𝔪 l := by
  set ψ := cgf id 𝔪
  set D : ℝ → ℝ := fun t ↦ ψ l - ψ t - deriv ψ t * (l - t) with hD
  have hsub : Icc a₁ l ⊆ interior (integrableExpSet id 𝔪) :=
    fun t ht ↦ hA ⟨ht.1, ht.2.trans hl.2⟩
  -- `R(ψ'(t); λ) = D(t)` and `R(·; λ)` is antitone
  have hR : ∀ t ∈ Icc a₁ l,
      ⨆ s : Icc a₁ l, ((s - l) * deriv ψ t - ψ s + ψ l) = D t :=
    fun t ht ↦ glrSup_deriv_cgf hA hl ht
  have hanti := antitone_glrSup hA hl
  by_cases hca : c ≤ D a₁
  · -- `λ₋` solves `D(λ₋) = c`
    have hcont : ContinuousOn D (Icc a₁ l) := by
      have hψ : ContinuousOn ψ (Icc a₁ l) := analyticOnNhd_cgf.continuousOn.mono hsub
      have hψ' : ContinuousOn (deriv ψ) (Icc a₁ l) :=
        analyticOnNhd_cgf.deriv.continuousOn.mono hsub
      exact (continuousOn_const.sub hψ).sub (hψ'.mul (continuousOn_const.sub continuousOn_id))
    have hDl : D l = 0 := by simp [hD]
    obtain ⟨lm, hlm, hDlm⟩ := intermediate_value_Icc' hl.1 hcont ⟨hDl ▸ hc.le, hca⟩
    refine ⟨lm, hlm, fun x hx ↦ ?_⟩
    have hxlt : x < deriv ψ lm := by
      by_contra hle
      have := hanti (not_lt.1 hle)
      simp only at this
      rw [hR lm hlm, hDlm] at this
      linarith
    have hmul : 0 ≤ (lm - l) * (x - deriv ψ lm) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hlm.2]) (by linarith)
    have : D lm = c := hDlm
    simp only [hD] at this
    nlinarith
  · -- `λ₋ = a₁`
    refine ⟨a₁, ⟨le_rfl, hl.1⟩, fun x hx ↦ ?_⟩
    have hxlt : x ≤ deriv ψ a₁ := by
      by_contra hle
      have := hanti (not_le.1 hle).le
      simp only at this
      rw [hR a₁ ⟨le_rfl, hl.1⟩] at this
      linarith
    rw [glrSup_of_le_deriv hA hl hxlt] at hx
    exact hx.le

end Alternative

/-- **[INC-P009, Lemma `lem:blocks-kl`(i)]**: for `λ ∈ [a₁, a₂]`, `X` i.i.d. of law `P_λ`,
`ℓ > 0`, `η > 0` and real `N ≥ 1`,
`P(∃ n ∈ [N, (1 + η) N) : ℓ < n R(x̄_n; λ)) ≤ e^{-ℓ/(1+η)}`. The hypotheses `a₁ < a₂` and "not
supported on a single point" are not used, nor `SigmaFinite 𝔪` (all of the frozen type). -/
@[nolint unusedArguments]
theorem blocks_kl_window (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (_h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {η : ℝ} (hη : 0 < η) {N : ℝ} (hN : 1 ≤ N) :
    ℙ {ω | ∃ n : ℕ, N ≤ n ∧ (n : ℝ) < (1 + η) * N ∧
        ℓ < n * ⨆ t : Set.Icc a₁ l, ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) -
          ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l)} ≤
      ENNReal.ofReal (Real.exp (-(ℓ / (1 + η)))) := by
  have hηN : 0 < (1 + η) * N := by positivity
  set c := ℓ / ((1 + η) * N) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨lm, hlm, hlmc⟩ := exists_le_glrTerm_of_lt_glrSup hA hl hc
  set ψ := ProbabilityTheory.cgf id 𝔪 with hψ
  set Θ := ProbabilityTheory.integrableExpSet id 𝔪 with hΘ
  have hlm' : lm ∈ Θ := interior_subset (hA ⟨hlm.1, hlm.2.trans hl.2⟩)
  have hl' : l ∈ Θ := interior_subset (hA hl)
  -- the likelihood ratio of `P_{λ₋}` to `P_λ`, an e-variable for `P_λ`
  set e : ℝ → ENNReal := fun x ↦
    ENNReal.ofReal (Real.exp ((lm - l) * x + ψ l - ψ lm)) with hedef
  have he : Measurable e := by fun_prop
  have heμ : ∫⁻ x, e x ∂(𝔪.expFamily id l) ≤ 1 := by
    have h := Measure.withDensity_expFamily hlm' hl'
    have := Measure.isProbabilityMeasure_expFamily hlm' (ρ := 𝔪) (T := id)
    have h1 : ∫⁻ x, e x ∂(𝔪.expFamily id l) = (𝔪.expFamily id lm) Set.univ := by
      rw [← h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl
    rw [h1, measure_univ]
  have hville := Incognita.measure_exists_le_prod_le_of_iIndepFun hX hXind he heμ
    (ENNReal.ofReal (Real.exp (ℓ / (1 + η))))
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] at hville
  refine (measure_mono fun ω hω ↦ ?_).trans hville
  obtain ⟨n, hNn, hnN, hlt⟩ := hω
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨n, ?_⟩
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  set S := ∑ i ∈ Finset.range n, X i ω with hS
  -- `c < R(x̄_n; λ)`, hence `c ≤ f_{x̄_n}(λ₋; λ)`
  have hRc : c < ⨆ t : Set.Icc a₁ l, ((t - l) * (S / n) - ψ t + ψ l) := by
    have h1 : ℓ / n < ⨆ t : Set.Icc a₁ l, ((t - l) * (S / n) - ψ t + ψ l) := by
      rw [div_lt_iff₀ hn0, mul_comm]; exact hlt
    exact (div_lt_div_of_pos_left hℓ hn0 hnN).trans h1
  have hf := hlmc (S / n) hRc
  have hsum : ∑ i ∈ Finset.range n, ((lm - l) * X i ω + ψ l - ψ lm) =
      n * ((lm - l) * (S / n) - ψ lm + ψ l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hsum]
  have hNc : ℓ / (1 + η) = N * c := by rw [hcdef]; field_simp
  rw [hNc]
  have : N * c ≤ n * c := mul_le_mul_of_nonneg_right hNn hc.le
  have : n * c ≤ n * ((lm - l) * (S / n) - ψ lm + ψ l) :=
    mul_le_mul_of_nonneg_left hf hn0.le
  linarith

/-- **[INC-P009, Lemma `lem:blocks-kl`(ii)]**: for `λ ∈ [a₁, a₂]`, `X` i.i.d. of law `P_λ`,
`ℓ > 0` and `T ≥ 3`, `P(∃ n ∈ [1, T] : U^ℓ_n < λ) ≤ min {1, e ((ℓ + 1) log T + 1) e^{-ℓ}}`. The
event is empty if `λ = a₁`; otherwise it is `{ℓ < n R(x̄_n; λ)}` (`glrIndex_lt_iff`), and the
blocks `[(1 + 1/ℓ)^i, (1 + 1/ℓ)^{i+1})`, `i ≤ ⌊log T / log (1 + 1/ℓ)⌋₊`, cover `[1, T]`, each of
probability at most `e^{-ℓ²/(ℓ+1)} ≤ e e^{-ℓ}` by (i). -/
theorem blocks_kl_horizon (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {T : ℕ} (hT : 3 ≤ T) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
        Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
          ((∑ i ∈ Finset.range n, X i ω) / n) < l} ≤
      ENNReal.ofReal (min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ))) := by
  set B := Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ)
  set A := {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
    Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n ((∑ i ∈ Finset.range n, X i ω) / n) < l}
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (le_min measureReal_le_one ?_)
  -- the case `λ = a₁`: the event is empty
  rcases hl.1.eq_or_lt with hla | hla
  · subst hla
    have hA0 : A = ∅ := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      exact fun n _ _ ↦ (glrIndex_mem_Icc h₁₂.le hℓ.le n _).1
    rw [hA0, measureReal_empty]
    positivity
  -- the blocks of ratio `1 + η`, `η = 1/ℓ`
  set η := 1 / ℓ with hηdef
  have hη : 0 < η := by positivity
  have hlog : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set J := ⌊Real.log T / Real.log (1 + η)⌋₊
  set E : ℕ → Set Ω := fun j ↦ {ω | ∃ n : ℕ, (1 + η) ^ j ≤ n ∧ (n : ℝ) < (1 + η) * (1 + η) ^ j ∧
    ℓ < n * ⨆ t : Set.Icc a₁ l, ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) -
      ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l)}
  have hsub : A ⊆ ⋃ j ∈ Finset.range (J + 1), E j := by
    rintro ω ⟨n, hn1, hnT, hlt⟩
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [glrIndex_lt_iff hA hℓ.le n _ ⟨hla, hl.2⟩] at hlt
    have h1 : (1 + η) ^ ⌊Real.log n / Real.log (1 + η)⌋₊ ≤ (n : ℝ) := by
      rw [Real.log_div_log]; exact Real.pow_natFloor_logb_le_self (by linarith) hn1'
    have h2 : (n : ℝ) < (1 + η) ^ (⌊Real.log n / Real.log (1 + η)⌋₊ + 1) := by
      rw [Real.log_div_log]; exact Real.lt_pow_natFloor_logb_add_one (by linarith) (by linarith)
    have hjJ : ⌊Real.log n / Real.log (1 + η)⌋₊ ≤ J := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by exact_mod_cast hnT)) hlog.le)
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hjJ)) ⟨n, h1, ?_, hlt⟩
    rwa [← pow_succ']
  have hE : ∀ j ∈ Finset.range (J + 1), ℙ.real (E j) ≤ Real.exp (-(ℓ / (1 + η))) := fun j _ ↦
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (blocks_kl_window 𝔪 h𝔪 h₁₂ hA hl hℓ hX hXind hη (one_le_pow₀ (by linarith)))
  -- the number of blocks and the bound on each
  have hJ : (J : ℝ) + 1 ≤ (ℓ + 1) * Real.log T + 1 := by
    have hl1 : 1 / (ℓ + 1) ≤ Real.log (1 + η) := by
      have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + η)
      have : 1 - (1 + η)⁻¹ = 1 / (ℓ + 1) := by rw [hηdef]; field_simp; ring
      linarith
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have h1 := Nat.floor_le (div_nonneg hlogT hlog.le)
    have h2 : Real.log T / Real.log (1 + η) ≤ (ℓ + 1) * Real.log T := by
      rw [div_le_iff₀ hlog]
      have : 1 ≤ (ℓ + 1) * Real.log (1 + η) := by
        rw [div_le_iff₀ (by positivity)] at hl1; linarith
      nlinarith
    linarith
  have hexp : Real.exp (-(ℓ / (1 + η))) ≤ Real.exp 1 * Real.exp (-ℓ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : ℓ / (1 + η) = ℓ ^ 2 / (ℓ + 1) := by rw [hηdef]; field_simp
    rw [this, neg_le, neg_add, neg_neg, le_div_iff₀ (by positivity)]
    nlinarith
  calc ℙ.real A ≤ ℙ.real (⋃ j ∈ Finset.range (J + 1), E j) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ℙ.real (E j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (J + 1), Real.exp (-(ℓ / (1 + η))) := Finset.sum_le_sum hE
    _ = ((J : ℝ) + 1) * Real.exp (-(ℓ / (1 + η))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((ℓ + 1) * Real.log T + 1) * (Real.exp 1 * Real.exp (-ℓ)) :=
        mul_le_mul hJ hexp (Real.exp_pos _).le (by linarith)
    _ = B := by ring

end Incognita.P009
