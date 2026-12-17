/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.DualSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # P005, `lem:mixbound`: mixture over the dual set

Proof of the frozen statement `Incognita.Statements.P005.mixture_dual_set` ([INC-P005, Lemma
`lem:mixbound`]), as in the paper. `M` is continuous on the compact `Λ` (`dual_set`), so it has a
maximiser `λ⋆`. With `θ = 1/(n + 1)`, the homothetic copy `S = λ⋆ + θ (Λ - λ⋆)` lies in `Λ` by
convexity and has Lebesgue measure `θ² |Λ|` (`Measure.addHaar_image_homothety`). On `S`,
`h_λ = (1 - θ) h_{λ⋆} + θ h_{λ'} ≥ (1 - θ) h_{λ⋆}` since `h` is affine in `λ`
(`kurtDualIntegrand_homothety`), so `M ≥ (1 - θ)ⁿ M(λ⋆)` there; and `(1 - θ)ⁿ = (1 + 1/n)⁻ⁿ ≥ e⁻¹`
(`exp_neg_one_le_pow`).
-/

@[expose] public section

open Set MeasureTheory

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `h` is affine in `λ`: `h_{λ⋆ + θ (λ' - λ⋆)} = (1 - θ) h_{λ⋆} + θ h_{λ'}`. -/
lemma kurtDualIntegrand_homothety (κ θ : ℝ) (lamStar lam' : ℝ × ℝ) (y : ℝ) :
    kurtDualIntegrand κ (AffineMap.homothety lamStar θ lam') y =
      (1 - θ) * kurtDualIntegrand κ lamStar y + θ * kurtDualIntegrand κ lam' y := by
  simp only [kurtDualIntegrand, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  ring

/-- `e⁻¹ ≤ (n/(n + 1))ⁿ`: the inverse of Mathlib's `(1 + 1/n)ⁿ ≤ e`
(`Real.one_add_inv_pow_le_exp`). -/
lemma exp_neg_one_le_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / ((n : ℝ) + 1)) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 - 1 / ((n : ℝ) + 1) = (1 + (n : ℝ)⁻¹)⁻¹ := by
    field_simp
    ring
  rw [h1, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) Real.one_add_inv_pow_le_exp

/-- [INC-P005, Lemma `lem:mixbound`] Let `κ > 1`, `π` the uniform law on `Λ` (Lebesgue measure
restricted to `Λ`, normalised), `n ≥ 1`, `y_1, …, y_n ∈ ℝ` and `M(λ) := ∏_{i ≤ n} h_λ(y_i)`. Then
`∫_Λ M dπ ≥ max_{λ ∈ Λ} M(λ) / (e (n + 1)²)`. -/
theorem mixture_dual_set {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ℝ) (M : ℝ × ℝ → ℝ)
    (hM : ∀ lam, M lam = ∏ i, Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) :
    ∃ lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ,
      IsMaxOn M (Incognita.StochasticBandits.kurtDualSet κ) lamStar ∧
        M lamStar / (Real.exp 1 * ((n : ℝ) + 1) ^ 2) ≤
          ∫ lam, M lam ∂((MeasureTheory.volume (Incognita.StochasticBandits.kurtDualSet κ))⁻¹ •
            MeasureTheory.volume.restrict (Incognita.StochasticBandits.kurtDualSet κ)) := by
  obtain ⟨hcpt, hconv, -, hint, -⟩ := dual_set hκ
  set Λ := kurtDualSet κ with hΛ
  have hMfun : M = fun lam ↦ ∏ i, kurtDualIntegrand κ lam (y i) := funext hM
  have hMcont : Continuous M := by
    rw [hMfun]
    unfold kurtDualIntegrand
    fun_prop
  have hMnn : ∀ lam ∈ Λ, 0 ≤ M lam := fun lam hlam ↦ by
    rw [hM]
    exact Finset.prod_nonneg fun i _ ↦ hlam.2 (y i)
  obtain ⟨lamStar, hstar, hmax⟩ :=
    hcpt.exists_isMaxOn ⟨0, zero_mem_kurtDualSet κ⟩ hMcont.continuousOn
  refine ⟨lamStar, hstar, hmax, ?_⟩
  set θ : ℝ := 1 / ((n : ℝ) + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set S := AffineMap.homothety lamStar θ '' Λ with hS
  -- `S ⊆ Λ` by convexity
  have hSsub : S ⊆ Λ := by
    rintro _ ⟨lam', hlam', rfl⟩
    have : AffineMap.homothety lamStar θ lam' = (1 - θ) • lamStar + θ • lam' := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
      abel
    rw [this]
    exact hconv hstar hlam' (by linarith) hθ0 (by ring)
  -- the lower bound of `M` on `S`
  set c : ℝ := (1 - θ) ^ n * M lamStar with hc
  have hMS : ∀ lam ∈ S, c ≤ M lam := by
    rintro _ ⟨lam', hlam', rfl⟩
    rw [hc, hM, hM, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by linarith) (hstar.2 (y i)))
      fun i _ ↦ ?_
    rw [kurtDualIntegrand_homothety]
    nlinarith [hlam'.2 (y i)]
  -- the measures
  have hSc : IsCompact S := hcpt.image (AffineMap.homothety_continuous lamStar θ)
  have hΛfin : volume Λ ≠ ⊤ := hcpt.measure_lt_top.ne
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hΛmeas : MeasurableSet Λ := hcpt.isClosed.measurableSet
  have hΛpos : volume Λ ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior volume hint).ne'
  have hSvol : volume S = ENNReal.ofReal (θ ^ 2) * volume Λ := by
    rw [hS, Measure.addHaar_image_homothety]
    simp [abs_of_nonneg hθ0]
  have hintΛ : IntegrableOn M Λ volume := hMcont.continuousOn.integrableOn_compact hcpt
  have hS_le : c * volume.real S ≤ ∫ lam in Λ, M lam := by
    calc c * volume.real S ≤ ∫ lam in S, M lam := by
          rw [mul_comm, ← smul_eq_mul]
          exact setIntegral_ge_of_const_le hSc.isClosed.measurableSet
            (hSc.measure_lt_top.ne) hMS (hintΛ.mono_set hSsub)
      _ ≤ ∫ lam in Λ, M lam :=
          setIntegral_mono_set hintΛ ((ae_restrict_iff' hΛmeas).2 (ae_of_all _ hMnn))
            (ae_of_all _ hSsub)
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  have hΛr : 0 < volume.real Λ := ENNReal.toReal_pos hΛpos hΛfin
  have hSr : volume.real S = θ ^ 2 * volume.real Λ := by
    rw [measureReal_def, hSvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hSr] at hS_le
  have hkey : c * θ ^ 2 ≤ (volume.real Λ)⁻¹ * ∫ lam in Λ, M lam := by
    rw [inv_mul_eq_div, le_div_iff₀ hΛr]
    linarith
  refine le_trans ?_ hkey
  have hM0 : 0 ≤ M lamStar := hMnn _ hstar
  have he := exp_neg_one_le_pow hn
  rw [hc, hθ, div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hn1 : (1 / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) ^ 2 = 1 := by
    field_simp
  calc M lamStar = M lamStar * (Real.exp (-1) * Real.exp 1) *
        ((1 / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [hexp, hn1]; ring
    _ ≤ M lamStar * ((1 - 1 / ((n : ℝ) + 1)) ^ n * Real.exp 1) *
        ((1 / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) ^ 2) := by gcongr
    _ = _ := by ring

end Incognita.P005
