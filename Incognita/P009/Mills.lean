/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GlrIndexProofs
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-! # P009, `lem:mills`(a): the failure probability as a change of measure

[INC-P009, Lemma `lem:mills`(a)]. For `n` i.i.d. samples of `P_θ`, the law of the sum `S_n` under
`P_θ` has the density `s ↦ e^{(θ - λ) s - n (ψ(θ) - ψ(λ))}` with respect to its law under `P_λ`
(`measureReal_sum_mem_eq_integral`: the law of the sample is the product `P_θ^{⊗n}`, each factor
has the density `x ↦ e^{(θ - λ) x - (ψ(θ) - ψ(λ))}` with respect to `P_λ`, LMLExplore's
`Measure.withDensity_expFamily`, and the product of the densities is Tau Ceti's
`TauCeti.pi_withDensity`). With `λ = λ*` and the event `{U^ℓ_n < w} = {S_n < n z}` of
[INC-P009, Lemma `lem:glr-index`(i), (iii)], this gives `mills_identity`.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.P009

section ChangeOfMeasure

open ProbabilityTheory

/-- **Change of measure for the sum of `n` samples** of an exponential family: for `θ, λ ∈ Θ`,
`X` i.i.d. of law `P_θ`, `Y` i.i.d. of law `P_λ` and a measurable `B ⊆ ℝ`,
`P(S_n ∈ B) = E[1{S'_n ∈ B} e^{(θ - λ) S'_n - n (ψ(θ) - ψ(λ))}]`, with `S_n = ∑_{i < n} X_i` and
`S'_n = ∑_{i < n} Y_i`. -/
lemma measureReal_sum_mem_eq_integral (𝔪 : Measure ℝ) [NeZero 𝔪] {θ lam : ℝ}
    (hθ : θ ∈ ProbabilityTheory.integrableExpSet id 𝔪)
    (hlam : lam ∈ ProbabilityTheory.integrableExpSet id 𝔪) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θ) P) (hXind : iIndepFun X P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, HasLaw (Y i) (𝔪.expFamily id lam) P') (hYind : iIndepFun Y P')
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ B} =
      ∫ ω', B.indicator (fun s ↦ Real.exp ((θ - lam) * s - n * (cgf id 𝔪 θ - cgf id 𝔪 lam)))
        (∑ i ∈ Finset.range n, Y i ω') ∂P' := by
  have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) hθ
  have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) hlam
  set c := cgf id 𝔪 θ - cgf id 𝔪 lam with hc
  set f : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (Real.exp ((θ - lam) * id x + cgf id 𝔪 lam -
    cgf id 𝔪 θ)) with hf
  have hfm : Measurable f := by fun_prop
  have hdens : (𝔪.expFamily id lam).withDensity f = 𝔪.expFamily id θ :=
    Measure.withDensity_expFamily hθ hlam
  set g : (Fin n → ℝ) → ℝ := fun y ↦
    B.indicator (fun s ↦ Real.exp ((θ - lam) * s - n * c)) (∑ i, y i) with hg
  have hgm : Measurable g :=
    (Measurable.indicator (by fun_prop) hB).comp (Finset.measurable_sum _ fun i _ ↦ by fun_prop)
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  set C : Set (Fin n → ℝ) := {y | ∑ i, y i ∈ B} with hC
  have hCm : MeasurableSet C := (Finset.measurable_sum _ fun i _ ↦ by fun_prop) hB
  -- the product of the densities on `C`
  have hprod : ∀ y ∈ C, ∏ i, f (y i) = ENNReal.ofReal (g y) := by
    intro y hy
    simp only [hg]
    rw [Set.indicator_of_mem (show ∑ i, y i ∈ B from hy), hf,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2
    simp only [id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    ring
  have hVlaw := (hXind.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hX i
  have hWlaw := (hYind.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hY i
  have hV := hVlaw.map_eq
  have hW := hWlaw.map_eq
  have hVm := hVlaw.aemeasurable
  have hWm := hWlaw.aemeasurable
  have hsum : ∀ (Z : ℕ → ℝ), ∑ i ∈ Finset.range n, Z i = ∑ i : Fin n, Z i := fun Z ↦
    (Fin.sum_univ_eq_sum_range Z n).symm
  have hpre : {ω | ∑ i ∈ Finset.range n, X i ω ∈ B} = (fun ω (i : Fin n) ↦ X i ω) ⁻¹' C := by
    ext ω; simp [hC, hsum]
  have hsf : ∀ _ : Fin n, SigmaFinite ((𝔪.expFamily id lam).withDensity f) := fun _ ↦ by
    rw [hdens]; infer_instance
  have hlin : P {ω | ∑ i ∈ Finset.range n, X i ω ∈ B} =
      ∫⁻ ω', ENNReal.ofReal (g fun i ↦ Y i ω') ∂P' := by
    have hind : C.indicator (fun y ↦ ENNReal.ofReal (g y)) = fun y ↦ ENNReal.ofReal (g y) := by
      funext y
      by_cases hy : y ∈ C
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp only [hg]
        rw [Set.indicator_of_notMem (show ∑ i, y i ∉ B from hy), ENNReal.ofReal_zero]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hVm hCm, hV, ← hdens,
      TauCeti.pi_withDensity _ fun _ ↦ hfm, withDensity_apply _ hCm,
      setLIntegral_congr_fun hCm hprod, ← lintegral_indicator hCm, hind, ← hW,
      lintegral_map' (f := fun y ↦ ENNReal.ofReal (g y))
        (ENNReal.measurable_ofReal.comp hgm).aemeasurable hWm]
  rw [measureReal_def, hlin, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ hg0 _) (hgm.comp_aemeasurable hWm).aestronglyMeasurable]
  congr 1
  funext ω'
  simp only [hg, hsum, hc]

end ChangeOfMeasure

/-- [INC-P009, Lemma `lem:mills`(a)] Let `𝒜 = [a₁, a₂]` be compact, `a₁ < w < θ ≤ a₂`, `ℓ > 0`,
`n ≥ 1`, `X_1, X_2, …` i.i.d. of law `P_θ`, `S_n = X_1 + ⋯ + X_n`, and `λ*`, `z` as in
`lem:glr-index`(iii) (`λ*` a maximiser of `s_n(t) = (ψ(w) - ψ(t) - ℓ/n) / (w - t)` on `[a₁, w)`,
`z = s_n(λ*)`). Let `γ = θ - λ*`, `D_n = n I(w, θ) + n (θ - w) (ψ'(w) - z) ≥ 0` and
`Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`. Then `P_θ(U^ℓ_n < w) = e^{-ℓ} e^{-D_n} Q_n`, and on
`{S_n < n z}` the log-likelihood ratio of `λ*` against `θ` on the first `n` samples exceeds
`ℓ + D_n`.

The event `{U^ℓ_n < w}` is `{S_n < n z}` (`glrIndex_lt_iff`, `lt_glrSup_iff_of_isMax`); its
probability is `E_{λ*}[1{S_n < n z} e^{(θ - λ*) S_n - n (ψ(θ) - ψ(λ*))}]`
(`measureReal_sum_mem_eq_integral`), and on `{S_n < n z}` the exponent is
`-ℓ - D_n - γ (n z - S_n)`, since `n (ψ(θ) - ψ(λ*)) - n (θ - λ*) z = ℓ + D_n` by the definition of
`z`. `z < ψ'(w)` (tangent line of `ψ` at `w`) gives `D_n ≥ 0`. The hypotheses `h𝔪` and `a₁ < a₂`
are not used. -/
@[nolint unusedArguments]
theorem mills_identity (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (_h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    {Ω' : Type*} [MeasurableSpace Ω'] {ℙ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure ℙ'] {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, ProbabilityTheory.HasLaw (Y i) (𝔪.expFamily id lam) ℙ')
    (hYind : ProbabilityTheory.iIndepFun Y ℙ') :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let γ := θ - lam
    let D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z)
    let Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * z then
      Real.exp (-(γ * (n * z - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂ℙ'
    0 ≤ D ∧
      ℙ.real {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
          ((∑ i ∈ Finset.range n, X i ω) / n) < w} = Real.exp (-ℓ) * Real.exp (-D) * Q ∧
      ∀ ω, ∑ i ∈ Finset.range n, X i ω < n * z →
        ℓ + D < (lam - θ) * ∑ i ∈ Finset.range n, X i ω - n * (ψ lam - ψ θ) := by
  intro ψ z γ D Q
  simp only [ψ, z, γ, D, Q]
  set ψ := ProbabilityTheory.cgf id 𝔪 with hψ
  set z := (ψ w - ψ lam - ℓ / n) / (w - lam) with hz_def
  set D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z) with hD_def
  have hn0 : 0 < n := hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hwmem : w ∈ Set.Ioc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hwI := hA ⟨hw.le, hwmem.2⟩
  have hθI := hA ⟨(hw.trans hwθ).le, hθ⟩
  have hlamI := hA ⟨hlam.1, hlam.2.le.trans hwmem.2⟩
  have hpos : 0 < w - lam := sub_pos.mpr hlam.2
  have hz : z * (w - lam) = ψ w - ψ lam - ℓ / n := by
    rw [hz_def, div_mul_cancel₀ _ hpos.ne']
  have hzn : n * z * (w - lam) = n * ψ w - n * ψ lam - ℓ := by
    rw [mul_assoc, hz, mul_sub, mul_sub, mul_div_cancel₀ _ hn'.ne']
  -- `z < ψ'(w)`, by the tangent line of `ψ` at `w`
  have htan := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf hwI (interior_subset hlamI)
  have hℓn : 0 < ℓ / n := div_pos hℓ hn'
  have hzlt : z < deriv ψ w := by
    have : z * (w - lam) < deriv ψ w * (w - lam) := by rw [hz]; linarith
    exact lt_of_mul_lt_mul_right this hpos.le
  have hkl : (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal =
      ψ θ - ψ w - deriv ψ w * (θ - w) :=
    Measure.toReal_klDiv_expFamily hwI (interior_subset hθI)
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal :=
      ENNReal.toReal_nonneg
    have h2 : 0 ≤ (θ - w) * (deriv ψ w - z) :=
      mul_nonneg (sub_nonneg.mpr hwθ.le) (sub_nonneg.mpr hzlt.le)
    rw [hD_def]
    nlinarith
  -- `n (ψ(θ) - ψ(λ*)) - n (θ - λ*) z = ℓ + D`
  have hkey : n * (ψ θ - ψ lam) - (θ - lam) * (n * z) = ℓ + D := by
    rw [hD_def, hkl]
    linear_combination (-1 : ℝ) * hzn
  refine ⟨hD0, ?_, fun ω hω ↦ ?_⟩
  · -- the event `{U < w} = {S_n < n z}`
    have hev : {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n) < w} =
        {ω | ∑ i ∈ Finset.range n, X i ω ∈ Set.Iio (n * z)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Iio]
      rw [glrIndex_lt_iff hA hℓ.le n _ hwmem,
        lt_glrSup_iff_of_isMax hA hℓ hn0 hwmem hlam hmax rfl, div_lt_iff₀' hn']
    rw [hev, measureReal_sum_mem_eq_integral 𝔪 (interior_subset hθI) (interior_subset hlamI) n
      hX hXind hY hYind measurableSet_Iio, ← integral_const_mul]
    congr 1
    funext ω'
    by_cases hs : ∑ i ∈ Finset.range n, Y i ω' < n * z
    · rw [Set.indicator_of_mem (show _ ∈ Set.Iio (n * z) from hs), ite_eq_left hs, ← Real.exp_add,
        ← Real.exp_add]
      congr 1
      linear_combination (-1 : ℝ) * hkey
    · rw [Set.indicator_of_notMem (show _ ∉ Set.Iio (n * z) from hs), ite_eq_right hs, mul_zero]
  · have hγ : 0 < θ - lam := by linarith [hlam.2]
    have := mul_pos hγ (sub_pos.mpr hω)
    nlinarith

/-- [INC-P009, Lemma `lem:mills`(d)] In the setting of `lem:mills`, in the restricted zone
(`I(a₁, w) ≤ ℓ/n`), with `d = w - a₁`: `D_n ≥ (θ - w) ℓ / d` and `γ = (θ - w) + d`.

In the restricted zone the maximiser `λ*` is `a₁` (`glr_index_halfLine`: the maximiser is unique,
`𝔪` not being supported on a single point), so `γ = θ - a₁`; and
`(ψ'(w) - z) d = I(w, a₁) + ℓ/n ≥ ℓ/n` (tangent line of `ψ` at `w`), while `I(w, θ) ≥ 0`. The
hypothesis `a₁ < a₂` is not used. -/
@[nolint unusedArguments]
theorem mills_restricted_zone (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (_h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    (hzone : (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ≤ ℓ / n) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z)
    (θ - w) * ℓ / (w - a₁) ≤ D ∧ θ - lam = (θ - w) + (w - a₁) := by
  intro ψ z D
  have hwmem : w ∈ Set.Ioc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hl : lam = a₁ :=
    ((glr_index_halfLine 𝔪 h𝔪 (hw.trans_le hwmem.2) hA hℓ hn hwmem).2 lam hlam hmax).2.2.2.1
      hzone
  subst hl
  refine ⟨?_, by ring⟩
  simp only [D, z, ψ]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : 0 < w - lam := sub_pos.mpr hw
  have hwI := hA ⟨hw.le, hwmem.2⟩
  have htan := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf hwI
    (interior_subset (hA ⟨le_rfl, hw.le.trans hwmem.2⟩))
  have hkl : 0 ≤ (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal :=
    ENNReal.toReal_nonneg
  -- `(ψ'(w) - z) d ≥ ℓ / n`
  have hgap : ℓ / n / (w - lam) ≤ deriv (ProbabilityTheory.cgf id 𝔪) w -
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hd]
    linarith
  have hθw : 0 ≤ θ - w := sub_nonneg.mpr hwθ.le
  calc (θ - w) * ℓ / (w - lam) = n * (θ - w) * (ℓ / n / (w - lam)) := by
        field_simp
    _ ≤ n * (θ - w) * (deriv (ProbabilityTheory.cgf id 𝔪) w -
          (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam)) :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg hn'.le hθw)
    _ ≤ _ := by nlinarith

end Incognita.P009
