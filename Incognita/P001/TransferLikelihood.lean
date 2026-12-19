/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferExpFamily
public import Incognita.P001.TransferRegret
public import Incognita.P001.TransferPerturbation

/-! # P001, `thm:lowEF`: the likelihood ratio `L_h` of the first `T` rows

The likelihood ratio `L_h = ∏_k ∏_{j < T} (dν_{θ_k}/dν_{θ₀})(Z_{k,j})` of Step 3 of the proof of
the frozen statement `Incognita.Statements.P001.transfer_expFamily` [INC-P001, Theorem
`thm:lowEF`], in LML's array model of the reference instance `(ν_{θ₀}, …, ν_{θ₀})`.

* `integral_prod_rows_arrayMeasure`: the mean of a product `∏_k ∏_{j < T} g_k(Z_{j,k})` over the
  first `T` rows of the array is `∏_k (∫ g_k dν_k)^T` (the rows are independent).
* `ae_rnDeriv_expFamily_eq`: `dν_θ/dν_{θ₀}(x) = exp((θ - θ₀) x - (ψ(θ) - ψ(θ₀)))`,
  `ν_{θ₀}`-almost everywhere (the explicit form of `L_h` in Step 3).
* `integral_sq_likelihood_arrayMeasure_le`: Step 6, `E_0[L_h²] ≤ e^{2 K H²}`.
* `lintegral_sq_sum_mul_sub_le`: Step 6, `‖log L_h - log M_h‖_{L²} ≤ λ_T` from the bounds on its
  `K` terms (Minkowski's inequality).
* `abs_toReal_lintegral_sub_le`: Step 7, the bound on
  `𝓔_h = E_0[L_h φ_h(N(T)/T)] - E_0[M_h φ_h(τ(1))]` from the bounds of Steps 5 and 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits.ArrayModel Set

open scoped ENNReal

namespace Incognita.P001

variable {α : Type*} [MeasurableSpace α] [Fintype α]

/-- The first `T` rows of the array, arm by arm, have law `⊗_k ν_k^{⊗T}` under the array model of
`ν`. -/
lemma map_rows_snd_arrayMeasure (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    (arrayMeasure ν).map (fun ω : ProbSpace α ℝ ↦ fun a (j : Fin T) ↦ ω.2 j a) =
      Measure.pi fun a ↦ Measure.pi fun _ : Fin T ↦ ν a := by
  have hR : Measurable (fun ω : ProbSpace α ℝ ↦ (ω.1, fun a (j : Fin T) ↦ ω.2 j a)) := by
    fun_prop
  have h := congrArg (Measure.map Prod.snd) (map_rows_arrayMeasure ν T)
  rw [Measure.map_map measurable_snd hR, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- **The rows are independent**: under the array model of `ν`, the mean of
`∏_k ∏_{j < T} g_k(Z_{j,k})` is `∏_k (∫ g_k dν_k)^T`, for measurable `g_k`. -/
lemma integral_prod_rows_arrayMeasure (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ)
    {g : α → ℝ → ℝ} (hg : ∀ a, Measurable (g a)) :
    ∫ ω, ∏ a, ∏ j : Fin T, g a (ω.2 j a) ∂(arrayMeasure ν) = ∏ a, (∫ x, g a x ∂(ν a)) ^ T := by
  have hR : Measurable (fun ω : ProbSpace α ℝ ↦ fun a (j : Fin T) ↦ ω.2 j a) := by fun_prop
  have hF : Measurable fun y : α → Fin T → ℝ ↦ ∏ a, ∏ j, g a (y a j) :=
    Finset.measurable_prod _ fun a _ ↦ Finset.measurable_prod _ fun j _ ↦
      (hg a).comp ((measurable_pi_apply j).comp (measurable_pi_apply a))
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable, map_rows_snd_arrayMeasure,
    integral_fintype_prod_eq_prod (f := fun a (z : Fin T → ℝ) ↦ ∏ j, g a (z j))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]

variable {ρ : Measure ℝ} {θ₀ θ : ℝ}

/-- The likelihood ratio of `ν_θ = ρ.expFamily id θ` with respect to `ν_{θ₀}` is
`x ↦ exp((θ - θ₀) x - (ψ(θ) - ψ(θ₀)))`, `ν_{θ₀}`-almost everywhere (LMLExplore's
`Measure.rnDeriv_expFamily` gives it `ν_θ`-almost everywhere; the two measures are
equivalent). -/
lemma ae_rnDeriv_expFamily_eq (h0 : θ₀ ∈ integrableExpSet id ρ)
    (hθ : θ ∈ integrableExpSet id ρ) :
    (ρ.expFamily id θ).rnDeriv (ρ.expFamily id θ₀) =ᵐ[ρ.expFamily id θ₀]
      fun x ↦ ENNReal.ofReal (Real.exp ((θ - θ₀) * x - (cgf id ρ θ - cgf id ρ θ₀))) := by
  filter_upwards [(Measure.expFamily_absolutelyContinuous_expFamily θ₀ hθ).ae_le
    (Measure.rnDeriv_expFamily (η := θ) h0)] with x hx
  rw [hx]
  congr 2
  simp only [id]
  ring

/-- **Step 6** of the proof of [INC-P001, Theorem `thm:lowEF`], the second moment of the likelihood
ratio: with `δ_k = h_k/(σ √T)`, `|h_k| ≤ H`, `|δ_k| ≤ β/2`, `σ² = ψ''(θ₀)`, `|ψ'''| ≤ C₃` on `J`
and `η_T = C₃ H/(σ³ √T) ≤ 1/2`, the likelihood ratio
`L_h = ∏_k ∏_{j < T} exp(δ_k Z_{j,k} - (ψ(θ₀ + δ_k) - ψ(θ₀)))` of the first `T` rows has
`E_0[L_h²] ≤ e^{2 K H²}` under the array model of `(ν_{θ₀}, …, ν_{θ₀})`: the rows are independent
(`integral_prod_rows_arrayMeasure`), each factor is a Laplace transform
(`integral_exp_sq_expFamily`) and `T` times the second difference of `ψ` is at most
`h_k² (1 + 2 η_T) ≤ 2 H²` (`mul_cgf_second_diff_le`). -/
lemma integral_sq_likelihood_arrayMeasure_le [NeZero ρ] {β C₃ σ H : ℝ}
    (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) (hβ : 0 < β) {T : ℕ}
    (hT : 0 < (T : ℝ)) (hη : C₃ * H / (σ ^ 3 * Real.sqrt T) ≤ 1 / 2) {h : α → ℝ}
    (hh : ∀ a, |h a| ≤ H) (hwin : ∀ a, |h a / (σ * Real.sqrt T)| ≤ β / 2) :
    ∫ ω, (∏ a, ∏ j : Fin T, Real.exp (h a / (σ * Real.sqrt T) * ω.2 j a -
        (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀))) ^ 2
        ∂(arrayMeasure (Kernel.const α (ρ.expFamily id θ₀))) ≤
      Real.exp (2 * Fintype.card α * H ^ 2) := by
  have h0 : θ₀ ∈ integrableExpSet id ρ :=
    interior_subset (hJ ⟨by linarith, by linarith⟩)
  have h2 : ∀ a, θ₀ + 2 * (h a / (σ * Real.sqrt T)) ∈ integrableExpSet id ρ := fun a ↦
    interior_subset (hJ (add_mem_Icc_of_abs_le_half (hwin a)).2)
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) := Measure.isProbabilityMeasure_expFamily h0
  have hsq : ∀ ω : ProbSpace α ℝ, (∏ a, ∏ j : Fin T, Real.exp (h a / (σ * Real.sqrt T) * ω.2 j a -
      (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀))) ^ 2 =
      ∏ a, ∏ j : Fin T, Real.exp (h a / (σ * Real.sqrt T) * ω.2 j a -
        (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀)) ^ 2 := fun ω ↦ by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ ↦ (Finset.prod_pow _ _ _).symm
  simp_rw [hsq]
  rw [integral_prod_rows_arrayMeasure _ T (g := fun a x ↦ Real.exp (h a / (σ * Real.sqrt T) * x -
    (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀)) ^ 2) fun a ↦ by fun_prop]
  simp only [Kernel.const_apply]
  simp_rw [integral_exp_sq_expFamily h0 (h2 _), ← Real.exp_natCast_mul, ← Real.exp_sum]
  gcongr
  calc ∑ a, (T : ℝ) * (cgf id ρ (θ₀ + 2 * (h a / (σ * Real.sqrt T))) -
        2 * cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) + cgf id ρ θ₀)
      ≤ ∑ _a : α, 2 * H ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine (mul_cgf_second_diff_le hJ hC hσ hσ2 hβ hT (hh a) (hwin a)).trans ?_
        have hH : h a ^ 2 ≤ H ^ 2 := sq_le_sq' (abs_le.1 (hh a)).1 (abs_le.1 (hh a)).2
        have hη0 : 0 ≤ 1 + 2 * (C₃ * H / (σ ^ 3 * Real.sqrt T)) := by
          have h0C : 0 ≤ C₃ := (abs_nonneg _).trans (hC θ₀ ⟨by linarith, by linarith⟩)
          have h0H : 0 ≤ H := (abs_nonneg _).trans (hh a)
          positivity
        nlinarith [sq_nonneg (h a)]
    _ = 2 * Fintype.card α * H ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ### Step 7 -/

section Conclusion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Cauchy–Schwarz** in `[0, ∞]`: if `E[f²] ≤ A` and `E[g²] ≤ B`, then
`E[|f| |g|] ≤ √A √B`. -/
lemma lintegral_ofReal_abs_mul_le {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    {A B : ℝ} (hA : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal A)
    (hB : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal |f ω| * ENNReal.ofReal |g ω| ∂P ≤
      ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) := by
  have hsq : ∀ y : ℝ, ENNReal.ofReal |y| ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have hroot : ∀ c : Ω → ℝ, ∀ C : ℝ, ∫⁻ ω, ENNReal.ofReal (c ω ^ 2) ∂P ≤ ENNReal.ofReal C →
      (∫⁻ ω, ENNReal.ofReal (c ω ^ 2) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt C) :=
    fun c C hC ↦ by
      refine (ENNReal.rpow_le_rpow hC (by norm_num)).trans_eq ?_
      rcases le_or_gt 0 C with hC0 | hC0
      · rw [ENNReal.ofReal_rpow_of_nonneg hC0 (by norm_num), ← Real.sqrt_eq_rpow]
      · rw [ENNReal.ofReal_of_nonpos hC0.le, Real.sqrt_eq_zero'.2 hC0.le,
          ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.ofReal_zero]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (by fun_prop)
    (by fun_prop)).trans ?_
  simp_rw [hsq]
  exact mul_le_mul' (hroot f A hA) (hroot g B hB)

/-- `E[g²]` is the square of the `L²` seminorm of `g`. -/
lemma lintegral_ofReal_sq_eq {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P = eLpNorm g 2 P ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero hg
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [ENNReal.coe_ofNat] at h
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **Step 6** of the proof of [INC-P001, Theorem `thm:lowEF`], Minkowski's inequality: if
`‖X_k‖_{L²} ≤ r`, `|h_k| ≤ H` and `|c_k| ≤ c₀` for the `K` terms, then
`‖∑_k (h_k X_k - c_k)‖_{L²} ≤ K (H r + c₀)`, on a probability space. With
`X_k = Y_k(ϱ^k_T) - Y_k(1)`, `r = (v̄/T)^{1/4}` and `c_k = T q(δ_k)`, `c₀ = C₃ H³/(6 σ³ √T)`, it is
the paper's `‖log L_h - log M_h‖_{L²} ≤ λ_T`. -/
lemma lintegral_sq_sum_mul_sub_le [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) {h c : ι → ℝ} {H r c₀ : ℝ} (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hh : ∀ k, |h k| ≤ H) (hc : ∀ k, |c k| ≤ c₀)
    (hXr : ∀ k, ∫⁻ ω, ENNReal.ofReal (X k ω ^ 2) ∂P ≤ ENNReal.ofReal (r ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal ((∑ k, (h k * X k ω - c k)) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι * (H * r + c₀)) ^ 2) := by
  have hc₀ : ∀ k, 0 ≤ c₀ := fun k ↦ (abs_nonneg _).trans (hc k)
  have hc₀' : 0 ≤ (Fintype.card ι : ℝ) * (H * r + c₀) := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
    · simp
    · have := hc₀ k
      positivity
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ k, (h k * X k ω - c k)) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ ((hX k).const_mul _).sub_const _).aestronglyMeasurable
  have hXk : ∀ k, eLpNorm (X k) 2 P ≤ ENNReal.ofReal r := fun k ↦ by
    have h2 := hXr k
    rw [lintegral_ofReal_sq_eq (hX k).aestronglyMeasurable, ENNReal.ofReal_pow hr] at h2
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2
  have hterm : ∀ k, eLpNorm (fun ω ↦ h k * X k ω - c k) 2 P ≤ ENNReal.ofReal (H * r + c₀) := by
    intro k
    have e : (fun ω ↦ h k * X k ω - c k) = h k • X k - fun _ ↦ c k := rfl
    rw [e]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_add (by positivity) (hc₀ k), ENNReal.ofReal_mul hH]
    gcongr
    · exact hh k
    · exact hXk k
    · exact hc k
  have hsum : eLpNorm (fun ω ↦ ∑ k, (h k * X k ω - c k)) 2 P ≤
      ENNReal.ofReal (Fintype.card ι * (H * r + c₀)) := by
    have e : (fun ω ↦ ∑ k, (h k * X k ω - c k)) = ∑ k, fun ω ↦ h k * X k ω - c k := by
      funext ω
      simp
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [lintegral_ofReal_sq_eq hmeas, ENNReal.ofReal_pow hc₀']
  gcongr

/-- A nonnegative `e^a` with `E[e^{2a}] ≤ C` has a finite mean, on a finite measure:
`e^a ≤ (1 + e^{2a})/2`. -/
lemma lintegral_ofReal_exp_ne_top [IsFiniteMeasure P] {a : Ω → ℝ} {C : ℝ}
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) ∂P ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + ENNReal.ofReal (Real.exp (a ω) ^ 2)) ∂P) ?_
    (lintegral_mono fun ω ↦ ?_)
  · rw [lintegral_add_left measurable_const, lintegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top (measure_ne_top P _),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA⟩
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (Real.exp (a ω) - 1)]

/-- **Step 7** of the proof of [INC-P001, Theorem `thm:lowEF`], the conclusion: with `L = e^a`,
`M = e^b`, `0 ≤ φ ≤ 2H`, `0 ≤ ψ`, `|φ - ψ| ≤ 2 H D` almost surely (Step 5: `φ = φ_h(N(T)/T)`,
`ψ = φ_h(τ(1))`, `D = D_T`), `‖a - b‖_{L²} ≤ λ`, `E[L²], E[M²] ≤ C`, `E[M²] ≤ C'` and
`‖D‖_{L²} ≤ d` (Steps 5 and 6),
`|E[L φ] - E[M ψ]| ≤ 2H (2 √C λ) + 2H √C' d`. The paper takes `C = e^{2 K H²}`, `C' = e^{K H²}` and
`d = 2K (v̄/T)^{1/2}`, which gives `ε_T`. -/
lemma abs_toReal_lintegral_sub_le [IsFiniteMeasure P] {a b φ ψ D : Ω → ℝ}
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) (hφm : AEMeasurable φ P)
    (hψm : AEMeasurable ψ P) (hDm : AEMeasurable D P) {H lam C C' d : ℝ} (hH : 0 ≤ H)
    (hlam : 0 ≤ lam) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφH : ∀ ω, φ ω ≤ 2 * H) (hψ0 : ∀ ω, 0 ≤ ψ ω)
    (hD0 : ∀ ω, 0 ≤ D ω) (hφψ : ∀ᵐ ω ∂P, |φ ω - ψ ω| ≤ 2 * H * D ω)
    (hab : ∫⁻ ω, ENNReal.ofReal ((a ω - b ω) ^ 2) ∂P ≤ ENNReal.ofReal (lam ^ 2))
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (b ω) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hB' : ∫⁻ ω, ENNReal.ofReal (Real.exp (b ω) ^ 2) ∂P ≤ ENNReal.ofReal C')
    (hDd : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P ≤ ENNReal.ofReal (d ^ 2)) :
    |(∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * φ ω) ∂P).toReal -
        (∫⁻ ω, ENNReal.ofReal (Real.exp (b ω) * ψ ω) ∂P).toReal| ≤
      2 * H * (2 * Real.sqrt C * lam) + 2 * H * (Real.sqrt C' * |d|) := by
  set E₁ := ∫⁻ ω, ENNReal.ofReal |Real.exp (a ω) - Real.exp (b ω)| ∂P
  set E₂ := ∫⁻ ω, ENNReal.ofReal |Real.exp (b ω)| * ENNReal.ofReal |D ω| ∂P
  have hE₁ : E₁ ≤ ENNReal.ofReal (2 * Real.sqrt C * lam) :=
    lintegral_abs_exp_sub_exp_le ha hb hlam hab hA hB
  have hE₂ : E₂ ≤ ENNReal.ofReal (Real.sqrt C' * |d|) := by
    refine (lintegral_ofReal_abs_mul_le (by fun_prop) hDm hB' (B := |d| ^ 2)
      (by rwa [sq_abs])).trans_eq ?_
    rw [Real.sqrt_sq (abs_nonneg d), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  set E := ENNReal.ofReal (2 * H) * E₁ + ENNReal.ofReal (2 * H) * E₂
  have hE : E ≤
      ENNReal.ofReal (2 * H * (2 * Real.sqrt C * lam) + 2 * H * (Real.sqrt C' * |d|)) := by
    calc E ≤ ENNReal.ofReal (2 * H) * ENNReal.ofReal (2 * Real.sqrt C * lam) +
          ENNReal.ofReal (2 * H) * ENNReal.ofReal (Real.sqrt C' * |d|) :=
          add_le_add (mul_le_mul' le_rfl hE₁) (mul_le_mul' le_rfl hE₂)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- the pointwise bound, both ways
  have hpt : ∀ᵐ ω ∂P, ∀ x y : ℝ, 0 ≤ y → |x - y| ≤
      2 * H * |Real.exp (a ω) - Real.exp (b ω)| + 2 * H * (|Real.exp (b ω)| * |D ω|) →
      ENNReal.ofReal x ≤ ENNReal.ofReal y +
        (ENNReal.ofReal (2 * H) * ENNReal.ofReal |Real.exp (a ω) - Real.exp (b ω)| +
          ENNReal.ofReal (2 * H) * (ENNReal.ofReal |Real.exp (b ω)| * ENNReal.ofReal |D ω|)) :=
    .of_forall fun ω x y hy hxy ↦ by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add hy (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (x - y)])
  have hdiff : ∀ᵐ ω ∂P, |Real.exp (a ω) * φ ω - Real.exp (b ω) * ψ ω| ≤
      2 * H * |Real.exp (a ω) - Real.exp (b ω)| + 2 * H * (|Real.exp (b ω)| * |D ω|) := by
    filter_upwards [hφψ] with ω hω
    have e : Real.exp (a ω) * φ ω - Real.exp (b ω) * ψ ω =
        (Real.exp (a ω) - Real.exp (b ω)) * φ ω + Real.exp (b ω) * (φ ω - ψ ω) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hφ0 ω), mul_comm]
      exact mul_le_mul_of_nonneg_right (hφH ω) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (hD0 ω), abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (b ω)]
  have hint : ∀ {x y : Ω → ℝ}, (∀ ω, 0 ≤ y ω) → AEMeasurable y P →
      (∀ᵐ ω ∂P, |x ω - y ω| ≤
        2 * H * |Real.exp (a ω) - Real.exp (b ω)| + 2 * H * (|Real.exp (b ω)| * |D ω|)) →
      ∫⁻ ω, ENNReal.ofReal (x ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (y ω) ∂P + E := by
    intro x y hy hym hxy
    calc ∫⁻ ω, ENNReal.ofReal (x ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (y ω) +
            (ENNReal.ofReal (2 * H) * ENNReal.ofReal |Real.exp (a ω) - Real.exp (b ω)| +
              ENNReal.ofReal (2 * H) * (ENNReal.ofReal |Real.exp (b ω)| *
                ENNReal.ofReal |D ω|))) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt, hxy] with ω h1 h2
          exact h1 _ _ (hy ω) h2
      _ = ∫⁻ ω, ENNReal.ofReal (y ω) ∂P + E := by
          rw [lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := hint (fun ω ↦ mul_nonneg (Real.exp_pos (b ω)).le (hψ0 ω)) (by fun_prop) hdiff
  have h2 := hint (fun ω ↦ mul_nonneg (Real.exp_pos (a ω)).le (hφ0 ω)) (by fun_prop)
    (hdiff.mono fun ω h ↦ by rwa [abs_sub_comm])
  -- finiteness
  have hX : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * φ ω) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * H) *
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) ∂P)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ofReal_exp_ne_top hA)) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [Real.exp_pos (a ω), hφH ω]
  have hEt : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hY : ∫⁻ ω, ENNReal.ofReal (Real.exp (b ω) * ψ ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, hEt⟩) h2
  have hEr : E.toReal ≤ 2 * H * (2 * Real.sqrt C * lam) + 2 * H * (Real.sqrt C' * |d|) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  rw [abs_sub_le_iff]
  constructor
  · have := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hY, hEt⟩) h1)
    rw [ENNReal.toReal_add hY hEt] at this
    linarith
  · have := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hEt⟩) h2)
    rw [ENNReal.toReal_add hX hEt] at this
    linarith

end Conclusion

end Incognita.P001
