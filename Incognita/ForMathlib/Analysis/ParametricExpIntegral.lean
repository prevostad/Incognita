/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-! # Smoothness of the integrals of an exponential family

Let `q : Ω → V` be a statistic with values in a normed space, and let `W x` and `P x` be continuous
linear forms on `V` that depend smoothly on a parameter `x`. If near `x₀` all the functions
`(1 + ‖q‖) ^ n * exp (P x q)` are dominated by an integrable function, then
`x ↦ ∫ W x (q a) * exp (P x (q a)) ∂μ` is smooth at `x₀`, and its derivatives of all orders are the
integrals of the derivatives.

## Main statements

* `norm_iteratedFDeriv_clm_mul_exp_le`: the `n`-th derivative of `x ↦ W x v * exp (P x v)` is at
  most a constant times `(1 + ‖v‖) ^ (n + 1) * exp (P x v)`.
* `contDiffAt_integral_clm_mul_exp`: differentiation under the integral, at all orders.
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped Topology Nat ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The `n`-th derivative of `x ↦ W x v * exp (P x v)`, for linear forms `W x` and `P x` whose
derivatives up to the order `n` are at most `M`, is at most a constant times
`(1 + ‖v‖) ^ (n + 1) * exp (P x v)`. -/
lemma norm_iteratedFDeriv_clm_mul_exp_le {n : ℕ} {W P : E → V →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) (hW : ContDiffOn ℝ n W U) (hP : ContDiffOn ℝ n P U) {x : E} (hx : x ∈ U)
    {M : ℝ} (hM : 1 ≤ M) (hWM : ∀ i ≤ n, ‖iteratedFDeriv ℝ i W x‖ ≤ M)
    (hPM : ∀ i ≤ n, ‖iteratedFDeriv ℝ i P x‖ ≤ M) (v : V) :
    ‖iteratedFDeriv ℝ n (fun x ↦ W x v * Real.exp (P x v)) x‖ ≤
      2 ^ n * n ! * M ^ (n + 1) * ((1 + ‖v‖) ^ (n + 1) * Real.exp (P x v)) := by
  have hv := norm_nonneg v
  set R := (1 + ‖v‖) * M with hR
  have hR1 : 1 ≤ R := by nlinarith
  have hWv : ContDiffOn ℝ n (fun x ↦ W x v) U := hW.clm_apply contDiffOn_const
  have hPv : ContDiffOn ℝ n (fun x ↦ P x v) U := hP.clm_apply contDiffOn_const
  -- a linear form applied to `v`
  have happ : ∀ L : E → V →L[ℝ] ℝ, ContDiffOn ℝ n L U →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i L x‖ ≤ M) → ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (fun x ↦ L x v) U x‖ ≤ R := fun L hL hLM i hi ↦ by
    refine (norm_iteratedFDerivWithin_clm_apply_const (hL x hx) hU.uniqueDiffOn hx
      (by exact_mod_cast hi)).trans ?_
    rw [iteratedFDerivWithin_of_isOpen i hU hx]
    exact mul_le_mul (by linarith) (hLM i hi) (norm_nonneg _) (by positivity)
  -- the exponential factor
  have hexp : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun x ↦ Real.exp (P x v)) U x‖ ≤
      n ! * Real.exp (P x v) * R ^ n := fun i hi ↦ by
    have h := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (n := i) (N := n)
      Real.contDiff_exp.contDiffOn hPv (by exact_mod_cast hi) uniqueDiffOn_univ hU.uniqueDiffOn
      (mapsTo_univ _ _) hx (C := Real.exp (P x v)) (D := R)
      (fun j _ ↦ by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs, Real.abs_exp])
      (fun j hj hji ↦ (happ P hP hPM j (hji.trans hi)).trans (le_self_pow₀ hR1 (by omega)))
    refine h.trans ?_
    gcongr
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  refine (norm_iteratedFDerivWithin_mul_le hWv hPv.exp hU.uniqueDiffOn hx le_rfl).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * R * (n ! * Real.exp (P x v) * R ^ n) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := happ W hW hWM i hi'
        have h2 := hexp (n - i) (Nat.sub_le n i)
        gcongr
    _ = 2 ^ n * n ! * M ^ (n + 1) * ((1 + ‖v‖) ^ (n + 1) * Real.exp (P x v)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, hR, mul_pow]
        push_cast
        ring

/-- **Differentiation under the integral of an exponential family, at all orders.** Let `W x` and
`P x` be continuous linear forms on `V`, smooth in `x` at `x₀`, and let `q : Ω → V` be a statistic
such that, for each `n`, the functions `(1 + ‖q‖) ^ n * exp (P x q)` with `x` near `x₀` are
dominated by an integrable function. Then `x ↦ ∫ W x (q a) * exp (P x (q a)) ∂μ` is smooth at `x₀`,
and its `n`-th derivative is the integral of the `n`-th derivative of the integrand. -/
lemma contDiffAt_integral_clm_mul_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : Ω → V} (hq : AEStronglyMeasurable q μ) {W P : E → V →L[ℝ] ℝ} {x₀ : E}
    (hW : ContDiffAt ℝ ∞ W x₀) (hP : ContDiffAt ℝ ∞ P x₀)
    (hb : ∀ n : ℕ, ∃ b : Ω → ℝ, Integrable b μ ∧ ∃ U ∈ 𝓝 x₀, ∀ᵐ a ∂μ, ∀ x ∈ U,
      (1 + ‖q a‖) ^ n * Real.exp (P x (q a)) ≤ b a) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ a, W x (q a) * Real.exp (P x (q a)) ∂μ) x₀ ∧
    ∀ n : ℕ, Integrable (fun a ↦
        iteratedFDeriv ℝ n (fun x ↦ W x (q a) * Real.exp (P x (q a))) x₀) μ ∧
      iteratedFDeriv ℝ n (fun x ↦ ∫ a, W x (q a) * Real.exp (P x (q a)) ∂μ) x₀ =
        ∫ a, iteratedFDeriv ℝ n (fun x ↦ W x (q a) * Real.exp (P x (q a))) x₀ ∂μ := by
  suffices H : ∀ n : ℕ, ContDiffAt ℝ n (fun x ↦ ∫ a, W x (q a) * Real.exp (P x (q a)) ∂μ) x₀ ∧
      Integrable (fun a ↦
        iteratedFDeriv ℝ n (fun x ↦ W x (q a) * Real.exp (P x (q a))) x₀) μ ∧
      iteratedFDeriv ℝ n (fun x ↦ ∫ a, W x (q a) * Real.exp (P x (q a)) ∂μ) x₀ =
        ∫ a, iteratedFDeriv ℝ n (fun x ↦ W x (q a) * Real.exp (P x (q a))) x₀ ∂μ from
    ⟨contDiffAt_infty.2 fun n ↦ (H n).1, fun n ↦ (H n).2⟩
  intro n
  obtain ⟨b, hbi, U₁, hU₁, hbU⟩ := hb (n + 1)
  have hWn : ContDiffAt ℝ n W x₀ := hW.of_le (by exact_mod_cast le_top)
  have hPn : ContDiffAt ℝ n P x₀ := hP.of_le (by exact_mod_cast le_top)
  -- the derivatives of `W` and `P` are bounded near `x₀`
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ x in 𝓝 x₀, ∀ i ∈ Finset.range (n + 1),
      ‖iteratedFDeriv ℝ i W x‖ ≤ M ∧ ‖iteratedFDeriv ℝ i P x‖ ≤ M := by
    set M : ℝ := 1 + ∑ i ∈ Finset.range (n + 1),
      (‖iteratedFDeriv ℝ i W x₀‖ + ‖iteratedFDeriv ℝ i P x₀‖ + 1)
    have hMi : ∀ i ∈ Finset.range (n + 1),
        ‖iteratedFDeriv ℝ i W x₀‖ + ‖iteratedFDeriv ℝ i P x₀‖ + 1 ≤ M := fun i hi ↦
      (Finset.single_le_sum (f := fun i ↦
        ‖iteratedFDeriv ℝ i W x₀‖ + ‖iteratedFDeriv ℝ i P x₀‖ + 1)
        (fun _ _ ↦ by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨M, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity),
      (Finset.eventually_all _).2 fun i hi ↦ ?_⟩
    have hin : (i : ℕ∞ω) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hMi i hi
    have h2 := norm_nonneg (iteratedFDeriv ℝ i W x₀)
    have h3 := norm_nonneg (iteratedFDeriv ℝ i P x₀)
    filter_upwards [(hWn.continuousAt_iteratedFDeriv hin).norm.eventually_lt_const
      (show _ < M by linarith), (hPn.continuousAt_iteratedFDeriv hin).norm.eventually_lt_const
      (show _ < M by linarith)] with x hx hx' using ⟨hx.le, hx'.le⟩
  obtain ⟨U, hUsub, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (inter_mem hU₁ (inter_mem hM
    (inter_mem (hWn.eventually (by simp)) (hPn.eventually (by simp)))))
  have hWU : ContDiffOn ℝ n W U := fun x hx ↦ (hUsub hx).2.2.1.contDiffWithinAt
  have hPU : ContDiffOn ℝ n P U := fun x hx ↦ (hUsub hx).2.2.2.contDiffWithinAt
  have hF : ∀ v, ContDiffOn ℝ n (fun x ↦ W x v * Real.exp (P x v)) U := fun v ↦
    (hWU.clm_apply contDiffOn_const).mul (hPU.clm_apply contDiffOn_const).exp
  have hjoint : ContDiffOn ℝ n (fun p : E × V ↦ W p.1 p.2 * Real.exp (P p.1 p.2))
      (U ×ˢ univ) :=
    have hfst : MapsTo Prod.fst (U ×ˢ (univ : Set V)) U := fun p hp ↦ hp.1
    ((hWU.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).mul
      ((hPU.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).exp
  -- the measurability of the derivatives in `a`
  have hmeas : ∀ x ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ n → AEStronglyMeasurable (fun a ↦
      iteratedFDeriv ℝ i (fun x ↦ W x (q a) * Real.exp (P x (q a))) x) μ := fun x hx i hi ↦ by
    have h := hjoint.continuousOn_iteratedFDeriv_partial (hUo.prod isOpen_univ) hi
    exact (h.comp_continuous (f := fun v : V ↦ (x, v)) (by fun_prop)
      fun v ↦ ⟨hx, mem_univ _⟩).comp_aestronglyMeasurable hq
  have hbound : ∀ᵐ a ∂μ, ∀ x ∈ U, ∀ i : ℕ, (i : ℕ∞ω) ≤ n →
      ‖iteratedFDeriv ℝ i (fun x ↦ W x (q a) * Real.exp (P x (q a))) x‖ ≤
        2 ^ i * i ! * M ^ (i + 1) * b a := by
    filter_upwards [hbU] with a ha x hx i hi
    have hi' : i ≤ n := by exact_mod_cast hi
    have hMx : ∀ j ≤ i, ‖iteratedFDeriv ℝ j W x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j P x‖ ≤ M := fun j hj ↦
      (hUsub hx).2.1 j (Finset.mem_range.2 (by omega))
    refine (norm_iteratedFDeriv_clm_mul_exp_le hUo (hWU.of_le hi) (hPU.of_le hi) hx hM1
      (fun j hj ↦ (hMx j hj).1) (fun j hj ↦ (hMx j hj).2) (q a)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (ha x (hUsub hx).1)) (by positivity)
    gcongr
    linarith [norm_nonneg (q a)]
  have hT := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (μ := μ) (n := (n : ℕ∞ω)) hUo
    (F := fun x a ↦ W x (q a) * Real.exp (P x (q a)))
    (p := fun x a i ↦ iteratedFDeriv ℝ i (fun x ↦ W x (q a) * Real.exp (P x (q a))) x)
    hmeas hbound (fun i _ ↦ hbi.const_mul _) (.of_forall fun a ↦
      ((hF (q a)).ftaylorSeriesWithin hUo.uniqueDiffOn).congr_series fun i _ x hx ↦
        iteratedFDerivWithin_of_isOpen i hUo hx)
  refine ⟨(hT.contDiffOn (n := (n : ℕ∞))).contDiffAt (hUo.mem_nhds hxU),
    (hbi.const_mul _).mono' (hmeas x₀ hxU n le_rfl)
      (hbound.mono fun a ha ↦ ha x₀ hxU n le_rfl), ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n hUo hxU]
  exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hUo.uniqueDiffOn hxU).symm
