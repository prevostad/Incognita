/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.MixtureLaplace
public import Incognita.P009.MixtureStopping

/-! # P009, `lem:mixture`(i) and `lem:mixture-set`: the mixture lemma

[INC-P009, Lemma `lem:mixture-set`] (`mixture_lower_set`) and its case `S = [u₀, u₁]`,
[INC-P009, Lemma `lem:mixture`(i)] (`mixture_lower`): the proof is written once, for a Borel set
`S`. The stopping time is replaced by `σ = τ ∧ ⌊n*⌋` (`exists_truncation`), and the mixture of the
laws `P_{ϑ - u}`, `u ∈ S`, by the measure `𝕄 = m_σ P_ϑ`, `m_σ = ∫ e^{E_σ(u)} Π_S(du)`
(`mixture_skeleton`): on the functions of `𝓕_σ` it is the mixture, and no measurability of
`t ↦ ℙ t` is needed. `mixture_pointwise` (the likelihood ratio at `ϑ + δ` against the mixture) and
`mixture_transfer` (the change of measure at `σ`) also serve `lem:mixture`(ii)
(`Incognita/P009/MixtureLocalized.lean`).
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (cgf integrableExpSet HasLaw iIndepFun IndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- The truncation `s = e ∧ ⌊x⌋` of `e ∈ ℕ ∪ {∞}`, as a natural number. -/
lemma exists_truncation (e : ℕ∞) {x : ℝ} (hx : 0 ≤ x) : ∃ s : ℕ, (s : ℝ) ≤ x ∧ (s : ℕ∞) ≤ e ∧
    (∀ n : ℕ, n < s ↔ n < ⌊x⌋₊ ∧ ¬ e ≤ n) ∧ ((e : ℝ≥0∞) ≤ ENNReal.ofReal x ↔ e ≤ s) := by
  induction e using ENat.recTopCoe with
  | top => exact ⟨⌊x⌋₊, Nat.floor_le hx, le_top, by simp, by simp⟩
  | coe a =>
    refine ⟨min a ⌊x⌋₊, (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le hx),
      by exact_mod_cast min_le_left _ _, fun n ↦ ?_, ?_⟩
    · rw [Nat.cast_le]; omega
    · rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx,
        ← Nat.le_floor_iff hx, Nat.cast_le]
      omega

/-- **The probabilistic skeleton of the mixture lemma** (Steps 1, 5 and 6 of the proof of
[INC-P009, Lemma `lem:mixture`(i)]). Let `D_u` be the density of `R_u` with respect to `P`, on the
functions used, `m = ∫ D_u ρ(du)` and `𝕄 = m P`. If `R_u(Aᶜ) ≤ 1 / (2 L)` and `E_{R_u}[Y₊] ≤ K`
for `ρ`-almost every `u`, and the density `D` of `Q` satisfies `c₂ e^{-Y} m ≤ D` on `B ⊆ A` and
`c₁ m ≤ D` on `A \ B`, then `Q(A)` is at least the smaller of `c₁ / (2 L)` and
`c₂ b e^{-K / b}`, `b = 1 - 1 / L`: either `𝕄(A \ B) ≥ 1 / (2 L)` or `𝕄(B) ≥ b`. -/
lemma mixture_skeleton {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {Du : ℝ → Ω → ℝ≥0∞}
    (hDu : Measurable (Function.uncurry Du)) {D : Ω → ℝ≥0∞} {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) {Y : Ω → ℝ} (hY : Measurable Y)
    {K L T c₁ c₂ : ℝ} (hK : 0 ≤ K) (hL : 1 < L) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ᵐ u ∂ρ, ∫⁻ ω, Du u ω ∂P = 1)
    (hRA : ∀ᵐ u ∂ρ, ∫⁻ ω, Aᶜ.indicator 1 ω * Du u ω ∂P ≤ ENNReal.ofReal (1 / (2 * L)))
    (hRY : ∀ᵐ u ∂ρ, ∫⁻ ω, ENNReal.ofReal (Y ω) * Du u ω ∂P ≤ ENNReal.ofReal K)
    (hQ : ∫⁻ ω in A, D ω ∂P ≤ Q A)
    (hDB : ∀ ω ∈ B, ENNReal.ofReal (c₂ * exp (-Y ω)) * ∫⁻ u, Du u ω ∂ρ ≤ D ω)
    (hDB' : ∀ ω ∈ A \ B, ENNReal.ofReal c₁ * ∫⁻ u, Du u ω ∂ρ ≤ D ω)
    (hT₁ : T ≤ c₁ * (1 / (2 * L)))
    (hT₂ : T ≤ c₂ * ((1 - 1 / L) * exp (-(K / (1 - 1 / L))))) :
    ENNReal.ofReal T ≤ Q A := by
  set m : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ u, Du u ω ∂ρ with hm
  have hmm : Measurable m := hDu.lintegral_prod_left'
  set 𝕄 := P.withDensity m with h𝕄
  -- the integral against `𝕄` is the mixture of the integrals
  have hmix : ∀ F : Ω → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F ω ∂𝕄 = ∫⁻ u, ∫⁻ ω, F ω * Du u ω ∂P ∂ρ := by
    intro F hF
    rw [h𝕄, lintegral_withDensity_eq_lintegral_mul _ hmm hF, lintegral_lintegral_swap
      ((hF.comp measurable_snd).mul hDu).aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.mul_apply, mul_comm, lintegral_const_mul _ (hDu.of_uncurry_right)]
  have hle : ∀ (F : Ω → ℝ≥0∞) (c : ℝ≥0∞), Measurable F →
      (∀ᵐ u ∂ρ, ∫⁻ ω, F ω * Du u ω ∂P ≤ c) → ∫⁻ ω, F ω ∂𝕄 ≤ c := fun F c hF h ↦
    (hmix F hF).trans_le ((lintegral_mono_ae h).trans (by simp))
  have hprob : IsProbabilityMeasure 𝕄 :=
    ⟨by simpa [lintegral_congr_ae h1] using hmix 1 measurable_one⟩
  have hMA : 𝕄 Aᶜ ≤ ENNReal.ofReal (1 / (2 * L)) := by
    rw [← lintegral_indicator_one hA.compl]
    exact hle _ _ (measurable_one.indicator hA.compl) hRA
  -- the change of measure from `𝕄` to `Q`
  have hcom : ∀ (C : Set Ω) (w : Ω → ℝ≥0∞), MeasurableSet C → C ⊆ A → Measurable w →
      (∀ ω ∈ C, w ω * m ω ≤ D ω) → ∫⁻ ω in C, w ω ∂𝕄 ≤ Q A := by
    intro C w hC hCA hw h
    rw [h𝕄, setLIntegral_withDensity_eq_setLIntegral_mul _ hmm hw hC]
    exact (setLIntegral_mono' hC fun ω hω ↦ (mul_comm _ _).trans_le (h ω hω)).trans
      ((lintegral_mono_set hCA).trans hQ)
  have hL0 : 0 < L := by linarith
  have hb : 0 < 1 - 1 / L := sub_pos.2 ((div_lt_one hL0).2 hL)
  by_cases hcase : ENNReal.ofReal (1 / (2 * L)) ≤ 𝕄 (A \ B)
  · have h := hcom (A \ B) (fun _ ↦ ENNReal.ofReal c₁) (hA.diff hB) sdiff_subset measurable_const
      hDB'
    rw [setLIntegral_const] at h
    refine le_trans ((ENNReal.ofReal_le_ofReal hT₁).trans ?_) h
    rw [ENNReal.ofReal_mul' (by positivity)]
    gcongr
  · have hMB : ENNReal.ofReal (1 - 1 / L) ≤ 𝕄 B := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right,
        show 1 / L = 1 / (2 * L) + 1 / (2 * L) by field_simp; norm_num,
        ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc,
        ← measure_univ (μ := 𝕄), ← union_compl_self A]
      refine (measure_union_le _ _).trans (add_le_add ?_ hMA)
      rw [← measure_inter_add_sdiff A hB, inter_eq_self_of_subset_right hBA]
      exact add_le_add le_rfl (not_le.1 hcase).le
    -- Jensen's inequality, by the tangent line of `exp` at `-c`
    refine (ENNReal.ofReal_le_ofReal hT₂).trans ?_
    set c := K / (1 - 1 / L) with hc
    have hcK : K = c * (1 - 1 / L) := (div_mul_cancel₀ _ hb.ne').symm
    have hc0 : 0 ≤ c := by positivity
    have hpt : ∀ ω, ENNReal.ofReal (c₂ * (exp (-c) * (1 + c))) ≤
        ENNReal.ofReal (c₂ * exp (-Y ω)) + ENNReal.ofReal (c₂ * exp (-c)) * ENNReal.ofReal (Y ω) :=
      fun ω ↦ by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have h := mul_le_mul_of_nonneg_left (add_one_le_exp (c - Y ω)) (exp_pos (-c)).le
        rw [← exp_add, show -c + (c - Y ω) = -Y ω by ring] at h
        linarith [mul_le_mul_of_nonneg_left h hc₂]
    have h := lintegral_mono (μ := 𝕄.restrict B) hpt
    rw [lintegral_const, Measure.restrict_apply_univ, lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop)] at h
    refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (c₂ * exp (-c) * K))
      ENNReal.ofReal_ne_top (le_trans ?_ (h.trans (add_le_add
        (hcom B _ hB hBA (by fun_prop) hDB) ?_)))
    · refine le_trans (le_of_eq ?_) (mul_le_mul_right hMB _)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hcK]; ring
    · rw [ENNReal.ofReal_mul (p := c₂ * exp (-c)) (by positivity)]
      gcongr
      exact (setLIntegral_le_lintegral _ _).trans (hle _ _ hY.ennreal_ofReal hRY)

/-- The mixing law `1_S du / (u Λ_S)`, `Λ_S = ∫_S du / u`, of [INC-P009, Lemma `lem:mixture-set`] is
a probability measure carried by `S`. -/
lemma isProbabilityMeasure_mixingLaw {S : Set ℝ} (hSm : MeasurableSet S) {u₀ u₁ : ℝ} (hu₀ : 0 < u₀)
    (hS : S ⊆ Icc u₀ u₁) (hΛS : 0 < ∫ u in S, u⁻¹) :
    IsProbabilityMeasure ((volume.restrict S).withDensity fun u ↦
      ENNReal.ofReal (u⁻¹ / ∫ u in S, u⁻¹)) ∧
    ∀ᵐ u ∂(volume.restrict S).withDensity fun u ↦ ENNReal.ofReal (u⁻¹ / ∫ u in S, u⁻¹), u ∈ S := by
  have hint : Integrable (fun u : ℝ ↦ u⁻¹) (volume.restrict S) := .of_integral_ne_zero hΛS.ne'
  refine ⟨⟨?_⟩, (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hSm)⟩
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    (hint.div_const _) ((ae_restrict_iff' hSm).2 (ae_of_all _ fun u hu ↦
      div_nonneg (inv_nonneg.2 (hu₀.le.trans (hS hu).1)) hΛS.le)), integral_div,
    div_self hΛS.ne', ENNReal.ofReal_one]

/-- **The likelihood ratio at the target against the mixture** (Steps 2 and 5 of the proof of
[INC-P009, Lemma `lem:mixture`(i)]): after `n ≤ n*` samples of mean `x`, with `G` the maximum of the
log-likelihood ratio over the window `[ϑ - (1 + ε) u₁, ϑ]` and `m` the density of the mixture of the
`P_{ϑ - u}`, `u ∈ S`, the likelihood ratio of `P_{ϑ + δ}` is at least
`e^{-2r} Λ_S √G / (2.4 √(π r)) e^{-δ |n x - n ψ'(ϑ)| - G} m` when `G ≥ L / 2` (`eq:mix-laplace`),
and at least `e^{-L/2 - 2 √(r L) - 2r} m` when `G ≤ L / 2`. -/
lemma mixture_pointwise {ψ : ℝ → ℝ} (hψm : Measurable ψ) {ϑ u₀ u₁ ε L δ vm vp q : ℝ}
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hε : ε ∈ Ioc 0 1) (hδ : δ ∈ Icc 0 (u₀ / L))
    (hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - (1 + ε) * u₁) (ϑ + δ))) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), vm ≤ iteratedDeriv 2 ψ t)
    (hvpW : ∀ t ∈ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), iteratedDeriv 2 ψ t ≤ vp)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc u₀ u₁) (hΛS : 0 < ∫ u in S, u⁻¹)
    (hL4 : 4 * (vp / vm) ≤ L) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (4 * (vp / vm)))
    (hqκ : q ≤ ε ^ 2 / (vp / vm * (1 + 2 * ε)) / (1 + ε ^ 2 / (vp / vm * (1 + 2 * ε))))
    (hqL : 1 ≤ q * L) (hΛL : (∫ u in S, u⁻¹) * √L ≤ exp (q * L / 2)) {n x G : ℝ} (hn0 : 0 ≤ n)
    (hn : n ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    (hG : G = ⨆ t : Icc (ϑ - (1 + ε) * u₁) ϑ, n * ((t - ϑ) * x - ψ t + ψ ϑ)) :
    (L / 2 ≤ G → ENNReal.ofReal (exp (-(2 * (vp / vm))) / (2.4 * √(π * (vp / vm))) *
        ((∫ u in S, u⁻¹) * √G) * exp (-(δ * |n * x - n * deriv ψ ϑ| + G))) *
        ∫⁻ u, ENNReal.ofReal (exp (n * ((ϑ - u - ϑ) * x - ψ (ϑ - u) + ψ ϑ)))
          ∂(volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (u⁻¹ / ∫ u in S, u⁻¹)) ≤
      ENNReal.ofReal (exp (n * ((ϑ + δ - ϑ) * x - ψ (ϑ + δ) + ψ ϑ)))) ∧
    (G ≤ L / 2 → ENNReal.ofReal (exp (-(L / 2 + 2 * √(vp / vm * L) + 2 * (vp / vm)))) *
        ∫⁻ u, ENNReal.ofReal (exp (n * ((ϑ - u - ϑ) * x - ψ (ϑ - u) + ψ ϑ)))
          ∂(volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (u⁻¹ / ∫ u in S, u⁻¹)) ≤
      ENNReal.ofReal (exp (n * ((ϑ + δ - ϑ) * x - ψ (ϑ + δ) + ψ ϑ)))) := by
  obtain ⟨hρ1, hae⟩ := isProbabilityMeasure_mixingLaw hSm hu₀ hS hΛS
  set Λ := ∫ u in S, u⁻¹ with hΛ
  set ρ := (volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (u⁻¹ / Λ)) with hρ
  set r := vp / vm with hr
  set d := deriv ψ ϑ with hd
  set nst := 4 * L ^ 2 / (vm * u₀ ^ 2) with hnst
  have hu₁ : 0 < u₁ := hu₀.trans hu₀₁
  have hub : u₁ ≤ (1 + ε) * u₁ := by nlinarith [hε.1]
  have hsub : Icc (ϑ - (1 + ε) * u₁) ϑ ⊆ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) :=
    Icc_subset_Icc_right (by linarith [hδ.1])
  have hϑW : ϑ ∈ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) := hsub ⟨by linarith, le_rfl⟩
  have hvmp : vm ≤ vp := (hvmW ϑ hϑW).trans (hvpW ϑ hϑW)
  have hvp : 0 < vp := hvm.trans_le hvmp
  have hr1 : 1 ≤ r := (one_le_div hvm).2 hvmp
  have hL : 0 < L := by linarith
  have hκ : 0 < ε ^ 2 / (r * (1 + 2 * ε)) := by have := hε.1; positivity
  simp only [sub_sub_cancel_left, add_sub_cancel_left]
  obtain ⟨hle', t, ht, htG⟩ := glrWindow_attained (by linarith) (hψa.mono hsub).continuousOn n x ϑ
  rw [← hG] at hle' htG
  have hle : ∀ u ∈ Icc 0 ((1 + ε) * u₁), n * (-u * x - ψ (ϑ - u) + ψ ϑ) ≤ G := fun u hu ↦ by
    simpa using hle' (ϑ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  -- the likelihood ratio at `ϑ + δ`
  have hD : n * x * δ - n * d * δ - 2 * r ≤ n * (δ * x - ψ (ϑ + δ) + ψ ϑ) := by
    have h := (sub_sub_deriv_mul_le hψa hvmW hvpW hϑW ⟨by linarith [hδ.1], le_rfl⟩).2
    rw [add_sub_cancel_left] at h
    have h2 : n * (vp * δ ^ 2 / 2) ≤ 2 * r :=
      calc _ ≤ nst * (vp * (u₀ / L) ^ 2 / 2) := by
            have := hδ.1; have := hδ.2; gcongr
        _ = _ := by simp only [nst, r]; field_simp; norm_num
    linarith [mul_le_mul_of_nonneg_left h hn0]
  refine ⟨fun hLG ↦ ?_, fun hGL ↦ ?_⟩
  · have hG0 : 0 < G := by linarith
    have hnpos : (0 : ℝ) < n := hn0.lt_of_ne' fun h ↦ by
      rw [h, zero_mul] at htG
      linarith
    -- `Λ √(2 G) ≤ e^{q G}`, since `y ↦ e^{q y / 2} / √y` increases on `[1 / q, ∞)`
    have hGq : Λ * √(2 * G) ≤ exp (q * (2 * G) / 2) := by
      have h1 : √(2 * G) ≤ √L * exp (q * (2 * G - L) / 2) := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, sq_sqrt hL.le, ← exp_natCast_mul]
        have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (q * (2 * G - L))) hL.le
        rw [show ((2 : ℕ) : ℝ) * (q * (2 * G - L) / 2) = q * (2 * G - L) by push_cast; ring]
        nlinarith [mul_nonneg (sub_nonneg.2 hqL) (by linarith : 0 ≤ 2 * G - L)]
      calc _ ≤ Λ * (√L * exp (q * (2 * G - L) / 2)) := by gcongr
        _ = Λ * √L * exp (q * (2 * G - L) / 2) := by ring
        _ ≤ exp (q * L / 2) * exp (q * (2 * G - L) / 2) := by gcongr
        _ = _ := by rw [← exp_add]; ring_nf
    have hm := lintegral_mixture_le (E := fun u ↦ n * (-u * x - ψ (ϑ - u) + ψ ϑ)) (by fun_prop)
      hSm hu₀ hS rfl hΛS hvm hvmp hnpos (by positivity : 0 < 2 * G) (by linarith) hκ hq0 hq hqκ
      hGq (laplace_dichotomy hu₁ hε (hψa.mono hsub) hvm (fun t ht ↦ hvmW t (hsub ht))
        (fun t ht ↦ hvpW t (hsub ht)) hnpos hG0 hle
        ⟨ϑ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using htG⟩)
    change _ ≤ ENNReal.ofReal (2.4 * √(2 * π * r) / (Λ * √(2 * G)) * exp G) at hm
    rw [mul_assoc 2 π r, sqrt_mul two_pos.le, sqrt_mul two_pos.le] at hm
    refine (mul_le_mul_right hm _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsG : √G ≠ 0 := (sqrt_pos.2 hG0).ne'
    calc _ = exp (-(2 * r)) * (exp (-(δ * |n * x - n * d| + G)) * exp G) := by
          field_simp
      _ = exp (-(2 * r) - δ * |n * x - n * d|) := by
          rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by
          linarith [mul_le_mul_of_nonneg_left (neg_abs_le (n * x - n * d)) hδ.1])
  · have hm : ∫⁻ u, ENNReal.ofReal (exp (n * (-u * x - ψ (ϑ - u) + ψ ϑ))) ∂ρ ≤
        ENNReal.ofReal (exp (L / 2)) := by
      refine (lintegral_mono_ae (hae.mono fun u hu ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2
        ((hle u ⟨hu₀.le.trans (hS hu).1, (hS hu).2.trans hub⟩).trans hGL)))).trans (by simp)
    -- `- δ s̃ ≤ 2 √(r L)`, from the likelihood ratio at `u = u₀ / (2 √(r L))`
    have hs : -(n * x * δ - n * d * δ) ≤ 2 * √(r * L) := by
      rcases le_or_gt d x with hx | hx
      · linarith [mul_nonneg (mul_nonneg hn0 (sub_nonneg.2 hx)) hδ.1, sqrt_nonneg (r * L)]
      set w := √(r * L) with hw
      have hw1 : 1 ≤ w := one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le hr1 (by linarith))
      have hw2 : w ^ 2 = r * L := sq_sqrt (by positivity)
      have hh : u₀ / (2 * w) ≤ u₁ := (div_le_self hu₀.le (by linarith)).trans hu₀₁.le
      have h := (sub_sub_deriv_mul_le hψa hvmW hvpW hϑW (x := ϑ - u₀ / (2 * w))
        ⟨by linarith, by linarith [hδ.1, (by positivity : 0 ≤ u₀ / (2 * w))]⟩).2
      rw [sub_sub_cancel_left] at h
      have h1 := (hle (u₀ / (2 * w)) ⟨by positivity, hh.trans hub⟩).trans hGL
      have h2 : n * (vp * (u₀ / (2 * w)) ^ 2 / 2) ≤ L / 2 :=
        calc _ ≤ nst * (vp * (u₀ / (2 * w)) ^ 2 / 2) := by gcongr
          _ = L ^ 2 * r / (2 * w ^ 2) := by simp only [nst, r]; field_simp; norm_num
          _ = L / 2 := by rw [hw2]; field_simp
      have ha : 0 < d - x := sub_pos.2 hx
      calc _ = δ * (n * (d - x)) := by ring
        _ ≤ u₀ / L * (n * (d - x)) := by gcongr; exact hδ.2
        _ = n * (d - x) * (u₀ / (2 * w)) * (2 * w / L) := by field_simp
        _ ≤ L * (2 * w / L) := by gcongr; linarith [mul_le_mul_of_nonneg_left h hn0]
        _ = 2 * w := by field_simp
    refine (mul_le_mul_right hm _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))

/-- **The transfer from the bad alternatives to the target** (Steps 1, 5 and 6 of the proof of
[INC-P009, Lemma `lem:mixture`]), common to its two forms and to
[INC-P009, Lemma `lem:mixture-set`]: `mixture_skeleton` at the truncated time
`σ = τ ∧ ⌊n*⌋`. Let `ρ` be a law on `S ⊆ [u₀, u₁]` and `y_n`, `B_n` a cost and a set of values of
the sum `S_n`. If the likelihood ratio at `ϑ + δ` is at least `c₂ e^{-y_n(S_n)}` times the density
of the mixture for `S_n ∈ B_n` and at least `c₁` times it otherwise (`n ≤ n*`), and
`E_{ϑ - u}[y_σ(S_σ)₊] ≤ K` for every `u ∈ S`, then `τ ≤ n*` has probability at least
`min {c₁ / (2 L), c₂ b e^{-K / b}}`, `b = 1 - 1 / L`, under `P_{ϑ + δ}`. -/
lemma mixture_transfer (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪] {ϑ u₀ u₁ ub L δ vm vp : ℝ}
    (hu₀ : 0 < u₀) (hub : u₁ ≤ ub) (hL : 1 < L) (hδ : 0 ≤ δ)
    (hW : Icc (ϑ - ub) (ϑ + δ) ⊆ interior (integrableExpSet id 𝔪)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → Measure Ω)
    (hℙ : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ),
      ∀ i, HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ),
      IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
    {τ : Ω → ℕ∞}
    (hτ : ∀ n : ℕ, @MeasurableSet Ω
      (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
      {ω | τ ω ≤ n})
    {S : Set ℝ} (hS : S ⊆ Icc u₀ u₁)
    (hH : ∀ u ∈ S, ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u))
      (𝔪.expFamily id ϑ)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(ℙ (ϑ - u)) ≤ ENNReal.ofReal L)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hae : ∀ᵐ u ∂ρ, u ∈ S) {y : ℕ → ℝ → ℝ}
    (hym : ∀ n, Measurable (y n)) {B : ℕ → Set ℝ} (hBm : ∀ n, MeasurableSet (B n))
    {c₁ c₂ K T : ℝ} (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K)
    (hpw₂ : ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ 4 * L ^ 2 / (vm * u₀ ^ 2) → n * x ∈ B n →
      ENNReal.ofReal (c₂ * exp (-y n (n * x))) * ∫⁻ u, ENNReal.ofReal
        (exp (n * ((ϑ - u - ϑ) * x - cgf id 𝔪 (ϑ - u) + cgf id 𝔪 ϑ))) ∂ρ ≤
      ENNReal.ofReal (exp (n * ((ϑ + δ - ϑ) * x - cgf id 𝔪 (ϑ + δ) + cgf id 𝔪 ϑ))))
    (hpw₁ : ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ 4 * L ^ 2 / (vm * u₀ ^ 2) → n * x ∉ B n →
      ENNReal.ofReal c₁ * ∫⁻ u, ENNReal.ofReal
        (exp (n * ((ϑ - u - ϑ) * x - cgf id 𝔪 (ϑ - u) + cgf id 𝔪 ϑ))) ∂ρ ≤
      ENNReal.ofReal (exp (n * ((ϑ + δ - ϑ) * x - cgf id 𝔪 (ϑ + δ) + cgf id 𝔪 ϑ))))
    (hcost : ∀ u ∈ S, ∀ σ : Ω → ℕ, Measurable σ →
      (∀ n : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
        inferInstance] {ω | n < σ ω}) → (∀ ω, (σ ω : ℝ) ≤ 4 * L ^ 2 / (vm * u₀ ^ 2)) →
      (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
        ∫ ω, (σ ω : ℝ) ∂ℙ (ϑ - u) ≤ L →
      ∫⁻ ω, ENNReal.ofReal (y (σ ω) (∑ i ∈ Finset.range (σ ω), X i ω)) ∂ℙ (ϑ - u) ≤
        ENNReal.ofReal K)
    (hT₁ : T ≤ c₁ * (1 / (2 * L))) (hT₂ : T ≤ c₂ * ((1 - 1 / L) * exp (-(K / (1 - 1 / L))))) :
    ENNReal.ofReal T ≤
      ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal (4 * L ^ 2 / (vm * u₀ ^ 2))} := by
  set ψ := cgf id 𝔪 with hψdef
  set nst := 4 * L ^ 2 / (vm * u₀ ^ 2) with hnstdef
  have hL0 : 0 < L := by linarith
  have huW : ∀ u ∈ S, ϑ - u ∈ Icc (ϑ - ub) (ϑ + δ) := fun u hu ↦
    ⟨by linarith [(hS hu).2], by linarith [(hS hu).1]⟩
  obtain ⟨u', hu'⟩ : S.Nonempty := nonempty_of_mem hae.exists.choose_spec
  have hϑW : ϑ ∈ Icc (ϑ - ub) (ϑ + δ) := ⟨by linarith [(hS hu').1, (hS hu').2], by linarith⟩
  have hϑ := hW hϑW
  have hδW : ϑ + δ ∈ Icc (ϑ - ub) (ϑ + δ) := ⟨by linarith [hϑW.1], le_rfl⟩
  have hψm : Measurable ψ := ProbabilityTheory.measurable_cgf aemeasurable_id
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - ub) (ϑ + δ)) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  have hP := hℙ ϑ hϑW
  have hPδ := hℙ _ hδW
  -- the truncated stopping time
  choose σ hσn hστ hσlt hσA using fun ω ↦ exists_truncation (τ ω) (zero_le_one.trans hnst)
  set 𝓕 : ℕ → MeasurableSpace Ω := fun n ↦
    .comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance with h𝓕
  have hle : ∀ n, 𝓕 n ≤ ‹MeasurableSpace Ω› := fun n ↦ Measurable.comap_le (by fun_prop)
  have hσ : ∀ n : ℕ, MeasurableSet[𝓕 n] {ω | n < σ ω} := fun n ↦ by
    simp_rw [hσlt]
    exact (MeasurableSet.const _).inter (hτ n).compl
  have hσm : Measurable σ := measurable_of_Ioi fun n ↦ hle n _ (hσ n)
  -- the change of measure for functions of `(σ, S_σ)`
  set s : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, X i ω with hs
  have hsm : ∀ n, Measurable[𝓕 n] (s n) := fun n ↦
    Finset.measurable_sum (m := 𝓕 n) _ fun i hi ↦ measurable_past (Finset.mem_range.1 hi)
  have hsm' : ∀ n, Measurable (s n) := fun n ↦ by fun_prop
  have hσf : ∀ {β : Type} [MeasurableSpace β] (f : ℕ → Ω → β), (∀ n, Measurable (f n)) →
      Measurable fun ω ↦ f (σ ω) ω := fun f hf ↦
    (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ f p.1 p.2) hf).comp
      (hσm.prodMk measurable_id)
  have hcom : ∀ t ∈ Icc (ϑ - ub) (ϑ + δ), ∀ Φ : ℕ → Ω → ℝ≥0∞,
      (∀ n, Measurable[𝓕 n] (Φ n)) → ∫⁻ ω, Φ (σ ω) ω *
        ENNReal.ofReal (exp (σ ω * ((t - ϑ) * (s (σ ω) ω / σ ω) - ψ t + ψ ϑ))) ∂ℙ ϑ =
          ∫⁻ ω, Φ (σ ω) ω ∂ℙ t := fun t ht Φ hΦ ↦ by
    have := hℙ t ht
    exact (lintegral_stopped_eq 𝔪 (interior_subset (hW ht)) (interior_subset hϑ) hXm hUm
      (hX t ht) (hX ϑ hϑW) (hXind t ht) (hXind ϑ hϑW) (hU t ht) (hU ϑ hϑW) (hUlaw t ht) hσ hΦ).symm
  -- the event and the likelihood ratios
  rw [show {ω | (τ ω : ℝ≥0∞) ≤ ENNReal.ofReal nst} = {ω | τ ω ≤ σ ω} from Set.ext hσA]
  set A : Set Ω := {ω | τ ω ≤ σ ω} with hA
  have hAm : MeasurableSet A := (measurable_indicator_const_iff (1 : ℝ≥0∞)).1
    (hσf (fun n ↦ {ω | τ ω ≤ n}.indicator 1) fun n ↦
      measurable_one.indicator (hle n _ (hτ n)))
  have hsσ : Measurable fun ω ↦ s (σ ω) ω := hσf s hsm'
  have hnx : ∀ ω, (σ ω : ℝ) * (s (σ ω) ω / σ ω) = s (σ ω) ω := fun ω ↦
    mul_div_cancel_of_imp' fun h ↦ by simp [hs, Nat.cast_eq_zero.1 h]
  have hDu : ∀ w : Ω → ℝ, Measurable w → ∀ φ : ℝ → ℝ, Measurable φ → Measurable fun p : ℝ × Ω ↦
      ENNReal.ofReal (exp (σ p.2 * ((ϑ - p.1 - ϑ) * (w p.2 / σ p.2) - φ (ϑ - p.1) + φ ϑ))) :=
    fun w hw φ hφ ↦ by fun_prop
  refine mixture_skeleton (P := ℙ ϑ) (ρ := ρ) (Y := fun ω ↦ y (σ ω) (s (σ ω) ω))
    (B := A ∩ {ω | s (σ ω) ω ∈ B (σ ω)}) (K := K) (L := L)
    (Du := fun u ω ↦ ENNReal.ofReal
      (exp (σ ω * ((ϑ - u - ϑ) * (s (σ ω) ω / σ ω) - ψ (ϑ - u) + ψ ϑ)))) (hDu _ hsσ ψ hψm) hAm
    (hAm.inter ((measurable_indicator_const_iff (1 : ℝ≥0∞)).1
      (hσf (fun n ω ↦ (B n).indicator 1 (s n ω)) fun n ↦
        (measurable_one.indicator (hBm n)).comp (hsm' n))))
    inter_subset_left (hσf (fun n ω ↦ y n (s n ω)) fun n ↦ (hym n).comp (hsm' n))
    hK hL hc₂ (hae.mono fun u hu ↦ ?_) (hae.mono fun u hu ↦ ?_)
    (hae.mono fun u hu ↦ ?_) (le_of_eq ?_)
    (fun ω hω ↦ by
      have h := hpw₂ (σ ω) (s (σ ω) ω / σ ω) (hσn ω)
      rw [hnx] at h
      exact h hω.2)
    (fun ω hω ↦ hpw₁ (σ ω) (s (σ ω) ω / σ ω) (hσn ω) fun h ↦ hω.2 ⟨hω.1, by rwa [hnx] at h⟩)
    hT₁ hT₂
  · have := hℙ _ (huW u hu)
    simpa using hcom _ (huW u hu) (fun _ ↦ 1) fun n ↦ measurable_const
  · refine (hcom _ (huW u hu) (fun n ↦ {ω | τ ω ≤ n}ᶜ.indicator 1) fun n ↦
      measurable_const.indicator (hτ n).compl).trans_le ?_
    change ∫⁻ ω, Aᶜ.indicator 1 ω ∂_ ≤ _
    rw [lintegral_indicator_one hAm.compl]
    have hI := (sub_sub_deriv_mul_le hψa hvmW hvpW (huW u hu) hϑW).1
    rw [← Measure.toReal_klDiv_expFamily (hW (huW u hu)) (interior_subset hϑ),
      sub_sub_cancel] at hI
    have hI0 : vm * u₀ ^ 2 / 2 ≤ vm * u ^ 2 / 2 := by have := (hS hu).1; gcongr
    have h1 : ENNReal.ofReal nst * ℙ (ϑ - u) Aᶜ ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂ℙ (ϑ - u) := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' hAm.compl fun ω hω ↦ (not_le.1 fun h ↦ hω ((hσA ω).1 h)).le).trans
        (setLIntegral_le_lintegral _ _)
    rw [show 1 / (2 * L) = L / (vm * u₀ ^ 2 / 2 * nst) by simp only [nst]; field_simp; norm_num,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
        (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (.inl ENNReal.ofReal_ne_top), mul_comm,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine le_trans ?_ (hH u hu)
    gcongr
    exact hI0.trans hI
  · rw [hcom _ (huW u hu) (fun n ω ↦ ENNReal.ofReal (y n (s n ω))) fun n ↦
      ((hym n).comp (hsm n)).ennreal_ofReal]
    have := hℙ _ (huW u hu)
    refine hcost u hu σ hσm hσ hσn ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hL0.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) nst
        (ae_of_all _ fun ω ↦ by simpa using hσn ω)) (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)]
    refine le_trans ?_ (hH u hu)
    gcongr with ω
    rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
    exact ENat.toENNReal_mono (hστ ω)
  · rw [← lintegral_indicator_one hAm, ← lintegral_indicator hAm]
    refine (lintegral_congr fun ω ↦ ?_).trans (hcom _ hδW (fun n ↦ {ω | τ ω ≤ n}.indicator 1)
      fun n ↦ measurable_const.indicator (hτ n))
    by_cases hω : τ ω ≤ σ ω <;> simp [hA, hω]

/-- **The mixture lemma for a set of alternatives** ([INC-P009, Lemma `lem:mixture-set`]): if `τ`
costs at most `L` under every `P_{ϑ - u}`, `u ∈ S`, then `τ ≤ n*` has probability at least
`c_E(r) / ϖ Λ_S √L e^{-L}` under `P_{ϑ + δ}`. -/
theorem mixture_lower_set (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {ϑ u₀ u₁ ε L δ : ℝ} (hϑ : ϑ ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hε : ε ∈ Set.Ioc 0 1) (hL : 0 < L)
    (hδ : δ ∈ Set.Icc 0 (u₀ / L))
    (hW : Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → MeasureTheory.Measure Ω)
    (hℙ : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), MeasureTheory.IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), ProbabilityTheory.iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ProbabilityTheory.IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
    {τ : Ω → ℕ∞}
    (hτ : ∀ n : ℕ, @MeasurableSet Ω
      (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
      {ω | τ ω ≤ n})
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Set.Icc u₀ u₁)
    (hΛS : 0 < ∫ u in S, u⁻¹)
    (hH : ∀ u ∈ S,
      ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u))
          (𝔪.expFamily id ϑ)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(ℙ (ϑ - u)) ≤
        ENNReal.ofReal L) :
    let r := vp / vm
    let nst := 4 * L ^ 2 / (vm * u₀ ^ 2)
    let J : ℝ := ⌊Real.logb 2 nst⌋₊ + 1
    let ϖ := 16 * Real.exp 4 * J ^ 4
    let κε := ε ^ 2 / (r * (1 + 2 * ε))
    let qε := min (1 / (4 * r)) (κε / (1 + κε))
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    let ΛS := ∫ u in S, u⁻¹
    1 / qε ≤ L → Real.log (u₁ / u₀) * √L ≤ Real.exp (qε * L / 2) →
      ENNReal.ofReal (cE / ϖ * ΛS * √L * Real.exp (-L)) ≤
        ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal nst} := by
  intro r nst J ϖ κε qε κ₀ cE ΛS hqL hΛL
  set ψ := cgf id 𝔪 with hψdef
  set d := deriv ψ ϑ with hd
  have hu₁ : 0 < u₁ := hu₀.trans hu₀₁
  have hub : u₁ ≤ (1 + ε) * u₁ := by nlinarith [hε.1]
  have hsub : Icc (ϑ - (1 + ε) * u₁) ϑ ⊆ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) :=
    Icc_subset_Icc_right (by linarith [hδ.1])
  have hϑW : ϑ ∈ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) := hsub ⟨by linarith, le_rfl⟩
  have hvmp : vm ≤ vp := (hvmW ϑ hϑW).trans (hvpW ϑ hϑW)
  have hr1 : 1 ≤ r := (one_le_div hvm).2 hvmp
  have hvp : 0 < vp := hvm.trans_le hvmp
  have hψm : Measurable ψ := ProbabilityTheory.measurable_cgf aemeasurable_id
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - (1 + ε) * u₁) (ϑ + δ)) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  have hΛ0 : 0 < ΛS := hΛS
  have hP := hℙ ϑ hϑW
  -- the constants
  have hκ : 0 < κε := by have := hε.1; positivity
  have hq0 : 0 < qε := lt_min (by positivity) (by positivity)
  have hq1 : qε ≤ 1 / (4 * r) := min_le_left _ _
  have hL4 : 4 * r ≤ L := by
    refine le_trans ?_ hqL
    rw [show 4 * r = 1 / (1 / (4 * r)) by field_simp]
    exact one_div_le_one_div_of_le hq0 hq1
  have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Icc u₀ u₁) :=
    (continuousOn_inv₀.mono fun u (hu : u ∈ Icc u₀ u₁) ↦ (hu₀.trans_le hu.1).ne').integrableOn_Icc
  have hΛL' : ΛS * √L ≤ exp (qε * L / 2) := by
    refine (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)).trans hΛL
    rw [← integral_inv_of_pos hu₀ hu₁, intervalIntegral.integral_of_le hu₀₁.le,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _
      fun u (hu : u ∈ Icc u₀ u₁) ↦ inv_nonneg.2 (hu₀.le.trans hu.1))) (ae_of_all _ hS)
  have hΛL8 : ΛS * √L ≤ exp (L / 8) := hΛL'.trans (exp_le_exp.2 (by
    have : qε ≤ 1 / 4 := hq1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    nlinarith))
  obtain ⟨hρ1, hae⟩ := isProbabilityMeasure_mixingLaw hSm hu₀ hS hΛS
  -- the cost and the constants
  set g : ℕ → ℝ → ℝ := fun n a ↦ ⨆ t : Icc (ϑ - (1 + ε) * u₁) ϑ,
    (n : ℝ) * ((t - ϑ) * (a / n) - ψ t + ψ ϑ) with hg
  have hgm : ∀ n, Measurable (g n) := fun n ↦
    (measurable_iSup_glrWindow (hψa.mono hsub).continuousOn n ϑ).comp (measurable_id.div_const _)
  have hgx : ∀ (n : ℕ) (x : ℝ), g n (n * x) = ⨆ t : Icc (ϑ - (1 + ε) * u₁) ϑ,
      (n : ℝ) * ((t - ϑ) * x - ψ t + ψ ϑ) := fun n x ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg]
    · simp only [hg]; rw [mul_div_cancel_left₀ x (by positivity)]
  set k := 2 * log (2 * (⌊logb 2 nst⌋₊ + 1)) + 2 with hk
  have hϖ : exp (2 * k) = ϖ := (glr_window_expected_max 𝔪 h𝔪 hϑ hϑ le_rfl le_rfl
    (hX ϑ hϑW) (hXind ϑ hϑW) hnst).2
  have hk0 : 0 ≤ k := by
    have : 0 ≤ log (2 * ((⌊logb 2 nst⌋₊ : ℝ) + 1)) :=
      log_nonneg (by linarith [(Nat.cast_nonneg ⌊logb 2 nst⌋₊ : (0 : ℝ) ≤ _)])
    linarith
  have hT := mixture_constant_le (p := cE / ϖ * ΛS * √L * exp (-L)) hr1 (by linarith) hΛS.le hk0
    hΛL8 (hϖ ▸ rfl)
  have hpw := fun (n : ℕ) (x : ℝ) (hn : (n : ℝ) ≤ nst) ↦ mixture_pointwise hψm hu₀ hu₀₁ hε hδ hψa
    hvm hvmW hvpW hSm hS hΛS hL4 hq0.le hq1 (min_le_right _ _)
    ((div_le_iff₀' hq0).1 hqL) hΛL' (Nat.cast_nonneg n) hn (hgx n x)
  refine mixture_transfer 𝔪 hu₀ hub (by linarith) hδ.1 hW hvm hvmW hvpW hnst ℙ hℙ hXm hUm hX hXind
    hU hUlaw hτ hS hH hae (y := fun n a ↦ δ * |a - n * d| + g n a)
    (B := fun n ↦ {a | L / 2 ≤ g n a}) (fun n ↦ by have := hgm n; fun_prop)
    (fun n ↦ measurableSet_le measurable_const (hgm n))
    (K := L + k + 2 * r + 1) (by positivity) (by positivity) (fun n x hn hB ↦ ?_)
    (fun n x hn hB ↦ (hpw n x hn).2 (not_le.1 hB).le) (fun u hu σ hσm hσ hσn hc ↦ ?_) hT.1 hT.2
  · refine le_trans ?_ ((hpw n x hn).1 hB)
    gcongr ENNReal.ofReal (?_ * _) * _
    have h1 : √L ≤ √2 * √(g n (n * x)) := by
      rw [← sqrt_mul two_pos.le]
      exact sqrt_le_sqrt (by linarith [show L / 2 ≤ g n (n * x) from hB])
    rw [mul_assoc 2 π r, sqrt_mul two_pos.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = exp (-(2 * r)) * ΛS * (2.4 * √(π * r)) * √L := by ring
      _ ≤ exp (-(2 * r)) * ΛS * (2.4 * √(π * r)) * (√2 * √(g n (n * x))) := by gcongr
      _ = _ := by ring
  · have huW : ϑ - u ∈ Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) :=
      ⟨by linarith [(hS hu).2], by linarith [(hS hu).1, hδ.1]⟩
    have := hℙ _ huW
    exact lintegral_stopped_cost_le 𝔪 h𝔪 (hu₀.trans_le (hS hu).1) ((hS hu).2.trans hub)
      (hsub.trans hW) hvm (fun t ht ↦ hvmW t (hsub ht)) (fun t ht ↦ hvpW t (hsub ht)) hL4 hδ.1
      (hδ.2.trans (by have := (hS hu).1; gcongr)) hXm hUm (hX _ huW) (hXind _ huW)
      (hU _ huW) hσm hσ hnst hσn hc

/-- **The mixture lemma** ([INC-P009, Lemma `lem:mixture`(i)]): `mixture_lower_set` for
`S = [u₀, u₁]`, where `Λ_S = log (u₁ / u₀)`. -/
theorem mixture_lower (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {ϑ u₀ u₁ ε L δ : ℝ} (hϑ : ϑ ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hε : ε ∈ Set.Ioc 0 1) (hL : 0 < L)
    (hδ : δ ∈ Set.Icc 0 (u₀ / L))
    (hW : Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2))
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] (ℙ : ℝ → MeasureTheory.Measure Ω)
    (hℙ : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), MeasureTheory.IsProbabilityMeasure (ℙ t))
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id t) (ℙ t))
    (hXind : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), ProbabilityTheory.iIndepFun X (ℙ t))
    (hU : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ),
      ProbabilityTheory.IndepFun U (fun ω i ↦ X i ω) (ℙ t))
    (hUlaw : ∀ t ∈ Set.Icc (ϑ - (1 + ε) * u₁) (ϑ + δ), (ℙ t).map U = (ℙ ϑ).map U)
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
    let ϖ := 16 * Real.exp 4 * J ^ 4
    let κε := ε ^ 2 / (r * (1 + 2 * ε))
    let qε := min (1 / (4 * r)) (κε / (1 + κε))
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    1 / qε ≤ L → Real.log (u₁ / u₀) * √L ≤ Real.exp (qε * L / 2) →
      ENNReal.ofReal (cE / ϖ * Real.log (u₁ / u₀) * √L * Real.exp (-L)) ≤
        ℙ (ϑ + δ) {ω | (τ ω : ENNReal) ≤ ENNReal.ofReal nst} := by
  have h : ∫ u in Icc u₀ u₁, u⁻¹ = log (u₁ / u₀) := by
    rw [← integral_inv_of_pos hu₀ (hu₀.trans hu₀₁), intervalIntegral.integral_of_le hu₀₁.le,
      integral_Icc_eq_integral_Ioc]
  have H := mixture_lower_set 𝔪 h𝔪 hϑ hu₀ hu₀₁ hε hL hδ hW hvm hvmW hvpW hnst ℙ hℙ hXm hUm hX hXind
    hU hUlaw hτ measurableSet_Icc subset_rfl (h ▸ log_pos ((one_lt_div hu₀).2 hu₀₁)) hH
  rw [h] at H
  exact H

end Incognita.P009
