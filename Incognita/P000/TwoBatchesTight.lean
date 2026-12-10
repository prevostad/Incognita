/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoBatchesAhead
public import Incognita.P000.BoundaryTilts
public import Mathlib.Probability.Moments.SubGaussian

/-! # P000, `lem:twobatches`(i): two batches ahead, in probability

Proof of the frozen statement `Incognita.Statements.P000.two_batches_ahead_tight`
[INC-P000, Lemma `lem:twobatches`(i)]: for every grid, every batched learner consistent at its
batch ends on `𝒫`, every `ν ∈ 𝒫` and every sub-optimal arm `a`, if the number of pulls of `a` in
batch `ℓ` is tight at the scale `log t_(ℓ+1)`, then for every `ε ∈ (0, 1)`,
`P_ν(N_a(t_(ℓ-1)) ≤ (1 - ε) log t_(ℓ+1) / 𝒦_inf(ν_a, m⋆)) → 0` as `ℓ → ∞`.

The proof follows [INC-P000, Subsection `sec:pf-lem:twobatches`] using boundary tilts
(`Incognita.P000.boundary_tilts_kl`, `Incognita.P000.boundary_tilts_mix`) and switched
environments (`Learning.Environment`) in place of reward stacks:

* Reward-dependent change of measure along histories (`withDensity_map_hist_le_of_withDensity`)
  with `exp (-llr μ ρ)` compares the tilted environment `eQ` with `κ⁻` and `κ⁺` (`lem:com`).
* An exponential supermartingale bound along histories (`lintegral_prod_map_hist_le_one`) with
  Mathlib's Hoeffding lemma (`hasSubgaussianMGF_of_mem_Icc`) gives the concentration of the two
  log-likelihood ratio sums under `eQ` (`lem:typ`) without union bounds over counts.
* Comparing on `E = {t_(ℓ+1) ≤ 2 N_a(t_(ℓ+1))}` and its complement drops the unused hypotheses
  `K ≥ 2` (`_hK`) and `liminf B_ℓ / t_ℓ > 0` (`_hB`), as in `Incognita.P000.two_batches_ahead`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter Real Finset
open Incognita.BatchedBandits LMLExplore.Bandits

open scoped ENNReal NNReal Topology

namespace Incognita.P000

section ChangeOfMeasure

variable {𝓐 𝓨 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨]

private lemma map_history_succ_eq (alg : Algorithm Unit 𝓐 𝓨) (e : Environment Unit 𝓐 𝓨) (n : ℕ) :
    (trajMeasure alg e).map (history IT.obs IT.action IT.feedback (n + 1)) =
      ((trajMeasure alg e).map (history IT.obs IT.action IT.feedback n) ⊗ₘ
        stepKernel alg e n).map (MeasurableEquiv.finSuccProd (Round Unit 𝓐 𝓨) n).symm := by
  have he := IT.isAlgEnvSeq_trajMeasure alg e
  rw [history_succ, ← Measure.map_map (MeasurableEquiv.finSuccProd _ n).symm.measurable
    ((he.measurable_history n).prodMk (he.measurable_step n)), (he.hasCondDistrib_step n).map_eq]

/-- **One round, reward-dependent weight.** -/
private lemma setLIntegral_stepKernel_le_of_withDensity (alg : Algorithm Unit 𝓐 𝓨)
    {e₁ e₂ : Environment Unit 𝓐 𝓨} (n : ℕ) {w : 𝓐 → 𝓨 → ℝ≥0∞}
    (hw : Measurable fun p : 𝓐 × 𝓨 ↦ w p.1 p.2)
    (hfb : ∀ z, (e₂.feedback n z).withDensity (w z.2) ≤ e₁.feedback n z)
    (h : Hist Unit 𝓐 𝓨 n) {S : Set (Round Unit 𝓐 𝓨)} (hS : MeasurableSet S) :
    ∫⁻ x in S, w x.action x.feedback ∂(stepKernel alg e₂ n h) ≤ stepKernel alg e₁ n h S := by
  have hobs : e₁.obs n = e₂.obs n :=
    (Kernel.eq_const_dirac_of_subsingleton _ ()).trans
      (Kernel.eq_const_dirac_of_subsingleton _ ()).symm
  have hwm : Measurable fun x : Round Unit 𝓐 𝓨 ↦ w x.action x.feedback :=
    hw.comp (Round.measurable_action.prodMk Round.measurable_feedback)
  rw [stepKernel_def, stepKernel_def, hobs, ← lintegral_indicator hS,
    Kernel.lintegral_compProd _ _ _ (hwm.indicator hS), Kernel.compProd_apply hS]
  refine lintegral_mono fun o ↦ ?_
  rw [Kernel.lintegral_compProd _ _ _
      (f := fun c ↦ S.indicator (fun x : Round Unit 𝓐 𝓨 ↦ w x.action x.feedback) (o, c))
      ((hwm.indicator hS).comp measurable_prodMk_left),
    Kernel.compProd_apply (measurable_prodMk_left hS)]
  refine lintegral_mono fun b ↦ ?_
  have hslice : MeasurableSet (Prod.mk b ⁻¹' (Prod.mk o ⁻¹' S)) :=
    measurable_prodMk_left (measurable_prodMk_left hS)
  calc ∫⁻ y, S.indicator (fun x : Round Unit 𝓐 𝓨 ↦ w x.action x.feedback) (o, b, y)
        ∂(e₂.feedback n ((h, o), b))
      = ∫⁻ y in Prod.mk b ⁻¹' (Prod.mk o ⁻¹' S), w b y ∂(e₂.feedback n ((h, o), b)) := by
        rw [← lintegral_indicator hslice]
        exact lintegral_congr fun y ↦ by
          by_cases hy : (o, b, y) ∈ S <;> simp [Set.indicator, hy, Round.action, Round.feedback]
    _ = (e₂.feedback n ((h, o), b)).withDensity (w b) (Prod.mk b ⁻¹' (Prod.mk o ⁻¹' S)) :=
        (withDensity_apply _ hslice).symm
    _ ≤ e₁.feedback n ((h, o), b) (Prod.mk b ⁻¹' (Prod.mk o ⁻¹' S)) :=
        Measure.le_iff'.mp (hfb ((h, o), b)) _

/-- **Reward-dependent change of measure along histories.** -/
private lemma withDensity_map_hist_le_of_withDensity (alg : Algorithm Unit 𝓐 𝓨)
    {e₁ e₂ : Environment Unit 𝓐 𝓨} {w : ℕ → 𝓐 → 𝓨 → ℝ≥0∞}
    (hw : ∀ n, Measurable fun p : 𝓐 × 𝓨 ↦ w n p.1 p.2)
    (hfb : ∀ n z, (e₂.feedback n z).withDensity (w n z.2) ≤ e₁.feedback n z) (n : ℕ) :
    ((trajMeasure alg e₂).map (IT.hist n)).withDensity
        (fun h ↦ ∏ i : Fin n, w i (h i).action (h i).feedback) ≤
      (trajMeasure alg e₁).map (IT.hist n) := by
  have hD : ∀ m, Measurable fun h : Hist Unit 𝓐 𝓨 m ↦
      ∏ i : Fin m, w i (h i).action (h i).feedback := fun m ↦
    Finset.measurable_prod _ fun i _ ↦ (hw i).comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))
  rw [← IT.history_obs_action_feedback]
  induction n with
  | zero => simp [history_zero]
  | succ n ih =>
    set φ := (MeasurableEquiv.finSuccProd (Round Unit 𝓐 𝓨) n).symm
    have hprod : ∀ (h : Hist Unit 𝓐 𝓨 n) (x : Round Unit 𝓐 𝓨),
        ∏ i : Fin (n + 1), w i (φ (h, x) i).action (φ (h, x) i).feedback =
          (∏ i : Fin n, w i (h i).action (h i).feedback) * w n x.action x.feedback := fun h x ↦ by
      rw [Fin.prod_univ_castSucc]; simp [φ, MeasurableEquiv.finSuccProd_symm_apply]
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [withDensity_apply _ hA, map_history_succ_eq, map_history_succ_eq,
      Measure.map_apply φ.measurable hA, setLIntegral_map hA (hD _) φ.measurable,
      Measure.compProd_apply (φ.measurable hA)]
    set μ₂ := (trajMeasure alg e₂).map (history IT.obs IT.action IT.feedback n)
    set μ₁ := (trajMeasure alg e₁).map (history IT.obs IT.action IT.feedback n)
    have hslice : ∀ h, MeasurableSet (Prod.mk h ⁻¹' (φ ⁻¹' A)) := fun h ↦
      measurable_prodMk_left (φ.measurable hA)
    have hwn : Measurable fun x : Round Unit 𝓐 𝓨 ↦ w n x.action x.feedback :=
      (hw n).comp (Round.measurable_action.prodMk Round.measurable_feedback)
    have hmeas : Measurable fun z : Hist Unit 𝓐 𝓨 n × Round Unit 𝓐 𝓨 ↦
        (∏ i : Fin n, w i (z.1 i).action (z.1 i).feedback) * w n z.2.action z.2.feedback :=
      ((hD n).comp measurable_fst).mul (hwn.comp measurable_snd)
    calc ∫⁻ z in φ ⁻¹' A, ∏ i : Fin (n + 1), w i (φ z i).action (φ z i).feedback
          ∂(μ₂ ⊗ₘ stepKernel alg e₂ n)
        = ∫⁻ z, (φ ⁻¹' A).indicator (fun z ↦ (∏ i : Fin n, w i (z.1 i).action (z.1 i).feedback) *
            w n z.2.action z.2.feedback) z ∂(μ₂ ⊗ₘ stepKernel alg e₂ n) := by
          rw [← lintegral_indicator (φ.measurable hA)]
          congr 1; funext ⟨h, x⟩; simp only [Set.indicator, hprod]
      _ = ∫⁻ h, (∏ i : Fin n, w i (h i).action (h i).feedback) *
            ∫⁻ x in Prod.mk h ⁻¹' (φ ⁻¹' A), w n x.action x.feedback
              ∂(stepKernel alg e₂ n h) ∂μ₂ := by
          rw [Measure.lintegral_compProd (hmeas.indicator (φ.measurable hA))]
          refine lintegral_congr fun h ↦ ?_
          rw [← lintegral_indicator (hslice h), ← lintegral_const_mul
            (f := (Prod.mk h ⁻¹' (φ ⁻¹' A)).indicator fun x : Round Unit 𝓐 𝓨 ↦
              w n x.action x.feedback) _ (hwn.indicator (hslice h))]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : (h, x) ∈ φ ⁻¹' A <;> simp [Set.indicator, hx]
      _ ≤ ∫⁻ h, (∏ i : Fin n, w i (h i).action (h i).feedback) *
            stepKernel alg e₁ n h (Prod.mk h ⁻¹' (φ ⁻¹' A)) ∂μ₂ :=
          lintegral_mono fun h ↦ by
            gcongr
            exact setLIntegral_stepKernel_le_of_withDensity alg n (hw n) (hfb n) h (hslice h)
      _ = ∫⁻ h, stepKernel alg e₁ n h (Prod.mk h ⁻¹' (φ ⁻¹' A))
            ∂(μ₂.withDensity fun h ↦ ∏ i : Fin n, w i (h i).action (h i).feedback) :=
          (lintegral_withDensity_eq_lintegral_mul _ (hD n)
            (Kernel.measurable_kernel_prodMk_left (φ.measurable hA))).symm
      _ ≤ ∫⁻ h, stepKernel alg e₁ n h (Prod.mk h ⁻¹' (φ ⁻¹' A)) ∂μ₁ :=
          lintegral_mono' ih le_rfl

/-- **Inverse likelihood ratio domination.** For `μ ≪ ρ`, weighting `μ` by `exp (-llr μ ρ)`
gives a measure dominated by `ρ`. -/
private lemma withDensity_exp_neg_llr_le {μ ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (hμρ : μ ≪ ρ) :
    μ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-llr μ ρ y))) ≤ ρ := by
  have hf : Measurable fun y ↦ ENNReal.ofReal (Real.exp (-llr μ ρ y)) :=
    ((Measure.measurable_rnDeriv μ ρ).ennreal_toReal.log.neg.exp).ennreal_ofReal
  have hd : Measurable (μ.rnDeriv ρ) := Measure.measurable_rnDeriv μ ρ
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  calc μ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-llr μ ρ y))) A
      = (ρ.withDensity (μ.rnDeriv ρ)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (-llr μ ρ y))) A := by
        rw [Measure.withDensity_rnDeriv_eq μ ρ hμρ]
    _ = ∫⁻ y in A, μ.rnDeriv ρ y * ENNReal.ofReal (Real.exp (-llr μ ρ y)) ∂ρ := by
        rw [← withDensity_mul ρ hd hf, withDensity_apply _ hA]; rfl
    _ ≤ ∫⁻ _ in A, 1 ∂ρ := by
        refine setLIntegral_mono_ae' hA ?_
        filter_upwards [Measure.rnDeriv_lt_top μ ρ] with y hy _
        by_cases h0 : μ.rnDeriv ρ y = 0
        · simp [h0]
        · have ht : 0 < (μ.rnDeriv ρ y).toReal := ENNReal.toReal_pos h0 hy.ne
          set d := (μ.rnDeriv ρ y).toReal
          rw [llr_def, Real.exp_neg, Real.exp_log ht, ← ENNReal.ofReal_toReal hy.ne,
            ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]
    _ = ρ A := setLIntegral_one A

/-- **Exponential supermartingale bound along histories.** -/
private lemma lintegral_prod_map_hist_le_one (alg : Algorithm Unit 𝓐 𝓨)
    (e : Environment Unit 𝓐 𝓨) {w : ℕ → 𝓐 → 𝓨 → ℝ≥0∞}
    (hw : ∀ n, Measurable fun p : 𝓐 × 𝓨 ↦ w n p.1 p.2)
    (hint : ∀ n z, ∫⁻ y, w n z.2 y ∂(e.feedback n z) ≤ 1) (n : ℕ) :
    ∫⁻ h, (∏ i : Fin n, w i (h i).action (h i).feedback) ∂((trajMeasure alg e).map (IT.hist n)) ≤
      1 := by
  have hD : ∀ m, Measurable fun h : Hist Unit 𝓐 𝓨 m ↦
      ∏ i : Fin m, w i (h i).action (h i).feedback := fun m ↦
    Finset.measurable_prod _ fun i _ ↦ (hw i).comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))
  rw [← IT.history_obs_action_feedback]
  induction n with
  | zero => simp
  | succ n ih =>
    set φ := (MeasurableEquiv.finSuccProd (Round Unit 𝓐 𝓨) n).symm
    have hwn : Measurable fun x : Round Unit 𝓐 𝓨 ↦ w n x.action x.feedback :=
      (hw n).comp (Round.measurable_action.prodMk Round.measurable_feedback)
    have hstep : ∀ h : Hist Unit 𝓐 𝓨 n,
        ∫⁻ x, w n x.action x.feedback ∂(stepKernel alg e n h) ≤ 1 := fun h ↦ by
      rw [stepKernel_def, Kernel.lintegral_compProd _ _ _ hwn]
      calc ∫⁻ o, ∫⁻ c, w n c.1 c.2 ∂((alg.policy n ⊗ₖ e.feedback n) (h, o)) ∂(e.obs n h)
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(e.obs n h) := lintegral_mono fun o ↦ by
            rw [Kernel.lintegral_compProd _ _ _ (hw n)]
            exact (lintegral_mono fun b ↦ hint n ((h, o), b)).trans (by simp)
        _ = 1 := by simp
    have hprod : (fun z : Hist Unit 𝓐 𝓨 n × Round Unit 𝓐 𝓨 ↦
        ∏ i : Fin (n + 1), w i (φ z i).action (φ z i).feedback) =
        fun z ↦ (∏ i : Fin n, w i (z.1 i).action (z.1 i).feedback) *
          w n z.2.action z.2.feedback := by
      funext ⟨h, x⟩; rw [Fin.prod_univ_castSucc]; simp [φ, MeasurableEquiv.finSuccProd_symm_apply]
    have hmeas : Measurable fun z : Hist Unit 𝓐 𝓨 n × Round Unit 𝓐 𝓨 ↦
        (∏ i : Fin n, w i (z.1 i).action (z.1 i).feedback) * w n z.2.action z.2.feedback :=
      ((hD n).comp measurable_fst).mul (hwn.comp measurable_snd)
    rw [map_history_succ_eq, lintegral_map (hD (n + 1)) φ.measurable, hprod,
      Measure.lintegral_compProd hmeas]
    calc ∫⁻ h, ∫⁻ x, (∏ i : Fin n, w i (h i).action (h i).feedback) * w n x.action x.feedback
          ∂(stepKernel alg e n h)
          ∂((trajMeasure alg e).map (history IT.obs IT.action IT.feedback n))
        = ∫⁻ h, (∏ i : Fin n, w i (h i).action (h i).feedback) *
            ∫⁻ x, w n x.action x.feedback ∂(stepKernel alg e n h)
          ∂((trajMeasure alg e).map (history IT.obs IT.action IT.feedback n)) :=
          lintegral_congr fun h ↦ lintegral_const_mul _ hwn
      _ ≤ ∫⁻ h, (∏ i : Fin n, w i (h i).action (h i).feedback) * 1
          ∂((trajMeasure alg e).map (history IT.obs IT.action IT.feedback n)) :=
          lintegral_mono fun h ↦ by gcongr; exact hstep h
      _ ≤ 1 := by simpa only [mul_one] using ih

/-- **One-step Hoeffding MGF bound.** -/
private lemma lintegral_exp_sub_le_one_of_ae_mem_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (hf : Measurable f) {l D ε : ℝ} (hD : 0 < D)
    (hmem : ∀ᵐ y ∂P, f y ∈ Set.Icc l (l + D)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ((8 * ε / D ^ 2) * (f y - (∫ x, f x ∂P) - ε))) ∂P ≤ 1 := by
  set μ := ∫ x, f x ∂P
  set θ := 8 * ε / D ^ 2 with hθ_def
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := l) (b := l + D) hf.aemeasurable hmem
  have hmgf := hsub.mgf_le θ
  have hvar : (((‖(l + D) - l‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = D ^ 2 / 4 := by
    simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnNorm, Real.norm_eq_abs, abs_of_pos hD]; ring
  rw [mgf, hvar] at hmgf
  have hexp_eq : ∀ y, Real.exp (θ * (f y - μ - ε)) =
      Real.exp (-(θ * ε)) * Real.exp (θ * (f y - μ)) := fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hint' : Integrable (fun y ↦ Real.exp (θ * (f y - μ - ε))) P := by
    simp_rw [hexp_eq]; exact (hsub.integrable_exp_mul θ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [hexp_eq]; rw [integral_const_mul]
  calc Real.exp (-(θ * ε)) * ∫ y, Real.exp (θ * (f y - μ)) ∂P
      ≤ Real.exp (-(θ * ε)) * Real.exp (D ^ 2 / 4 * θ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (D ^ 2 / 4 * θ ^ 2 / 2 - θ * ε) := by rw [← Real.exp_add]; congr 1; ring
    _ = 1 := by
        have hzero : D ^ 2 / 4 * θ ^ 2 / 2 - θ * ε = 0 := by rw [hθ_def]; field_simp; ring
        rw [hzero, Real.exp_zero]

/-- **Adapted Hoeffding concentration along a run.** -/
private lemma measureReal_sum_gt_le_exp {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ) (e : Environment Unit α ℝ) (a : α)
    {s₀ s₁ : ℕ} (hs : s₀ ≤ s₁) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hfb : ∀ n, s₀ ≤ n → n < s₁ → ∀ z, z.2 = a → e.feedback n z = P)
    {f : ℝ → ℝ} (hf : Measurable f) {l D ε b : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hmem : ∀ᵐ y ∂P, f y ∈ Set.Icc l (l + D)) :
    (trajMeasure alg e).real
      {ω | ((pullCount IT.action a s₁ ω : ℝ) - pullCount IT.action a s₀ ω) *
            ((∫ x, f x ∂P) + ε) + b <
          ∑ i ∈ Finset.Ico s₀ s₁, if IT.action i ω = a then f (IT.feedback i ω) else 0} ≤
      Real.exp (-(8 * ε * b / D ^ 2)) := by
  set μ := ∫ x, f x ∂P
  set θ := 8 * ε / D ^ 2 with hθ_def
  have hθ0 : 0 < θ := by positivity
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun i c y ↦
    if s₀ ≤ i ∧ i < s₁ ∧ c = a then ENNReal.ofReal (Real.exp (θ * (f y - μ - ε))) else 1
  have hw : ∀ i, Measurable fun p : α × ℝ ↦ w i p.1 p.2 := fun i ↦ by
    by_cases hi : s₀ ≤ i ∧ i < s₁
    · have heq : (fun p : α × ℝ ↦ w i p.1 p.2) =
          Set.piecewise {p : α × ℝ | p.1 = a}
            (fun p ↦ ENNReal.ofReal (Real.exp (θ * (f p.2 - μ - ε)))) (fun _ ↦ 1) := by
        funext ⟨c, y⟩; by_cases hc : c = a <;> simp [w, hi, hc, Set.piecewise]
      rw [heq]
      exact Measurable.piecewise (measurable_fst (measurableSet_singleton a))
        ((((((hf.comp measurable_snd).sub measurable_const).sub
          measurable_const).const_mul θ).exp).ennreal_ofReal) measurable_const
    · have heq : (fun p : α × ℝ ↦ w i p.1 p.2) = fun _ ↦ 1 := by
        funext ⟨c, y⟩; simp only [w]; exact ite_eq_right fun h ↦ absurd ⟨h.1, h.2.1⟩ hi
      rw [heq]; exact measurable_const
  have hint : ∀ n z, ∫⁻ y, w n z.2 y ∂(e.feedback n z) ≤ 1 := fun n z ↦ by
    by_cases hcond : s₀ ≤ n ∧ n < s₁ ∧ z.2 = a
    · simp only [w, hcond, and_self, ↓reduceIte, hfb n hcond.1 hcond.2.1 z hcond.2.2]
      exact lintegral_exp_sub_le_one_of_ae_mem_Icc hf hD hmem
    · simp only [w, hcond, ↓reduceIte, lintegral_const, measure_univ, mul_one, le_refl]
  have hD_meas : Measurable fun h : Hist Unit α ℝ s₁ ↦
      ∏ i : Fin s₁, w i (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦ (hw i).comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))
  have h1 := lintegral_prod_map_hist_le_one alg e hw hint s₁
  rw [lintegral_map hD_meas (IT.measurable_hist s₁)] at h1
  have hprod_eq : ∀ ω : ℕ → Round Unit α ℝ,
      ∏ i : Fin s₁, w i (IT.hist s₁ ω i).action (IT.hist s₁ ω i).feedback =
        ENNReal.ofReal (Real.exp (θ * ((∑ i ∈ Finset.Ico s₀ s₁,
          if IT.action i ω = a then f (IT.feedback i ω) else 0) -
          ((pullCount IT.action a s₁ ω : ℝ) - pullCount IT.action a s₀ ω) * (μ + ε)))) := by
    intro ω
    have hpull : (pullCount IT.action a s₁ ω : ℝ) - pullCount IT.action a s₀ ω =
        ∑ i ∈ Finset.Ico s₀ s₁, if IT.action i ω = a then (1 : ℝ) else 0 := by
      simp only [pullCount, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (Finset.range s₁).filter (fun i ↦ IT.action i ω = a) =
          (Finset.range s₀).filter (fun i ↦ IT.action i ω = a) ∪
            (Finset.Ico s₀ s₁).filter (fun i ↦ IT.action i ω = a) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        by_cases h : IT.action i ω = a
        · simp [h]; omega
        · simp [h]
      have hdisj : Disjoint ((Finset.range s₀).filter (fun i ↦ IT.action i ω = a))
          ((Finset.Ico s₀ s₁).filter (fun i ↦ IT.action i ω = a)) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
      rw [hsub, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_sub_cancel_left, mul_zero,
        add_zero]
    have hfac : ∀ i : Fin s₁, w i (IT.hist s₁ ω i).action (IT.hist s₁ ω i).feedback =
        ENNReal.ofReal (Real.exp (if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ IT.action i ω = a
          then θ * (f (IT.feedback i ω) - μ - ε) else 0)) := fun i ↦ by
      simp only [w, IT.hist, Round.action, Round.feedback, IT.action, IT.feedback, i.isLt, true_and]
      split_ifs <;> simp
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦ if s₀ ≤ i ∧ i < s₁ ∧ IT.action i ω = a
      then θ * (f (IT.feedback i ω) - μ - ε) else 0) s₁, ← Finset.sum_range_add_sum_Ico _ hs]
    have hzero : ∑ i ∈ Finset.range s₀, (if s₀ ≤ i ∧ i < s₁ ∧ IT.action i ω = a
        then θ * (f (IT.feedback i ω) - μ - ε) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
    rw [hzero, zero_add, hpull, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi; simp only [h1, h2, true_and]; split_ifs <;> ring
  set E := {ω : ℕ → Round Unit α ℝ |
      ((pullCount IT.action a s₁ ω : ℝ) - pullCount IT.action a s₀ ω) * (μ + ε) + b <
        ∑ i ∈ Finset.Ico s₀ s₁, if IT.action i ω = a then f (IT.feedback i ω) else 0}
  have hmk : ENNReal.ofReal (Real.exp (θ * b)) * (trajMeasure alg e) E ≤ 1 :=
    calc ENNReal.ofReal (Real.exp (θ * b)) * (trajMeasure alg e) E
        = ∫⁻ _ in E, ENNReal.ofReal (Real.exp (θ * b)) ∂(trajMeasure alg e) :=
          (setLIntegral_const E _).symm
      _ ≤ ∫⁻ ω in E, (∏ i : Fin s₁, w i (IT.hist s₁ ω i).action (IT.hist s₁ ω i).feedback)
            ∂(trajMeasure alg e) :=
          setLIntegral_mono (hD_meas.comp (IT.measurable_hist s₁)) fun ω hω ↦ by
            rw [hprod_eq ω]; refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            simp only [E, Set.mem_ofPred_eq] at hω; nlinarith
      _ ≤ 1 := (setLIntegral_le_lintegral _ _).trans h1
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at hreal
  rw [Measure.real]
  calc ((trajMeasure alg e) E).toReal ≤ 1 / Real.exp (θ * b) := by
        rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hreal
    _ = Real.exp (-(8 * ε * b / D ^ 2)) := by
        rw [one_div, ← Real.exp_neg, hθ_def]; congr 1; ring

end ChangeOfMeasure

section FiniteHorizon

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma measurable_hist_sum_ite (n s₀ s₁ : ℕ) (a : α) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun h : Hist Unit α ℝ n ↦
      ∑ i : Fin n, if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ (h i).action = a
        then f (h i).feedback else 0 :=
  Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (by by_cases hi : s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁
        · have hpi : Measurable fun h : Hist Unit α ℝ n ↦ (h i).action :=
            Round.measurable_action.comp (measurable_pi_apply i)
          have hset : {h : Hist Unit α ℝ n | s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ (h i).action = a} =
              (fun h : Hist Unit α ℝ n ↦ (h i).action) ⁻¹' {a} := by
            ext h; simp [hi.1, hi.2]
          rw [hset]; exact hpi (measurableSet_singleton a)
        · have hset : {h : Hist Unit α ℝ n | s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ (h i).action = a} =
              ∅ := by
            ext h; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; tauto
          rw [hset]; exact MeasurableSet.empty)
    (hf.comp (Round.measurable_feedback.comp (measurable_pi_apply i))) measurable_const

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma hist_sum_ite_eq {n s₀ s₁ r : ℕ} (hs : s₀ ≤ s₁) (hsr : s₁ ≤ r) (hrn : r ≤ n)
    (a : α) (f : ℝ → ℝ) (ω : ℕ → Round Unit α ℝ) :
    (∑ i : Fin n, if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧
        (history IT.obs IT.action
          (fun m ↦ if m < r then IT.feedback m else fun _ ↦ 0) n ω i).action = a
      then f (history IT.obs IT.action
        (fun m ↦ if m < r then IT.feedback m else fun _ ↦ 0) n ω i).feedback else 0) =
    ∑ i ∈ Finset.Ico s₀ s₁, if IT.action i ω = a then f (IT.feedback i ω) else 0 := by
  have hterm : ∀ i : Fin n,
      (if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧
          (history IT.obs IT.action
            (fun m ↦ if m < r then IT.feedback m else fun _ ↦ 0) n ω i).action = a
        then f (history IT.obs IT.action
          (fun m ↦ if m < r then IT.feedback m else fun _ ↦ 0) n ω i).feedback else 0) =
      if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ IT.action i ω = a
        then f (IT.feedback i ω) else 0 := fun i ↦ by
    by_cases h : s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ IT.action i ω = a
    · have hir : (i : ℕ) < r := h.2.1.trans_le hsr
      simp [history, Round.action, Round.feedback, h.1, h.2.1, h.2.2, hir]
    · simp only [history, Round.action, Round.feedback]
      exact (ite_eq_right fun h' ↦ absurd h' h).trans (ite_eq_right fun h' ↦ absurd h' h).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    Fin.sum_univ_eq_sum_range (f := fun i ↦
      if s₀ ≤ i ∧ i < s₁ ∧ IT.action i ω = a then f (IT.feedback i ω) else 0) n,
    ← Finset.sum_range_add_sum_Ico _ (hsr.trans hrn), ← Finset.sum_range_add_sum_Ico _ hs]
  have h0a : ∑ i ∈ Finset.range s₀,
      (if s₀ ≤ i ∧ i < s₁ ∧ IT.action i ω = a then f (IT.feedback i ω) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
  have h0b : ∑ i ∈ Finset.Ico s₁ n,
      (if s₀ ≤ i ∧ i < s₁ ∧ IT.action i ω = a then f (IT.feedback i ω) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hi).1]
  rw [h0a, zero_add, h0b, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi; simp [h1, h2]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma hist_sum_one_eq {n s : ℕ} (hsn : s ≤ n) (a : α)
    (Y : ℕ → (ℕ → Round Unit α ℝ) → ℝ) (ω : ℕ → Round Unit α ℝ) :
    (∑ i : Fin n, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (history IT.obs IT.action Y n ω i).action = a
      then (1 : ℝ) else 0) = (pullCount IT.action a s ω : ℝ) := by
  have hterm : ∀ i : Fin n,
      (if 0 ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (history IT.obs IT.action Y n ω i).action = a
        then (1 : ℝ) else 0) =
      if (i : ℕ) < s ∧ IT.action i ω = a then (1 : ℝ) else 0 := fun i ↦ by
    simp [history, Round.action]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    Fin.sum_univ_eq_sum_range (f := fun i ↦ if i < s ∧ IT.action i ω = a then (1 : ℝ) else 0) n,
    ← Finset.sum_range_add_sum_Ico _ hsn]
  have h0 : ∑ i ∈ Finset.Ico s n, (if i < s ∧ IT.action i ω = a then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hi).1]
  rw [h0, add_zero, pullCount, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    nsmul_eq_mul, mul_one]
  congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_range]; tauto

/-- **Change of measure on an `r`-masked event.** -/
private lemma measureReal_inter_le_exp_mul (alg : Algorithm Unit α ℝ) {r₀ r M : ℕ}
    (hr₀r : r₀ ≤ r) (hrM : r ≤ M) (halg : ∀ n < M, SeesRewardsUpTo alg n r)
    {ν κG κρ : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel κG] [IsMarkovKernel κρ]
    {a : α} (hνG : ∀ b ≠ a, ν b = κG b) (hνρ : ∀ b ≠ a, ν b = κρ b)
    (hAC1 : ν a ≪ κρ a) (hAC2 : κG a ≪ κρ a)
    {eQ : Environment Unit α ℝ}
    (heQlt : ∀ n < r₀, eQ.feedback n = ν.prodMkLeft _)
    (heQge : ∀ n, r₀ ≤ n → eQ.feedback n = κG.prodMkLeft _)
    {A' : Set (Hist Unit α ℝ M)} (hA'm : MeasurableSet A') {B : ℝ}
    {F : Set (ℕ → Round Unit α ℝ)}
    (hAF : history IT.obs IT.action (fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0) M ⁻¹' A' ⊆
      F)
    (hB : ∀ ω ∈ history IT.obs IT.action
        (fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0) M ⁻¹' A',
      (∑ i ∈ Finset.Ico 0 r₀, if IT.action i ω = a then llr (ν a) (κρ a) (IT.feedback i ω) else 0) +
        (∑ i ∈ Finset.Ico r₀ r,
          if IT.action i ω = a then llr (κG a) (κρ a) (IT.feedback i ω) else 0) ≤ B) :
    (trajMeasure alg eQ).real
        (history IT.obs IT.action (fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0) M ⁻¹' A') ≤
      Real.exp B * (trajMeasure alg (Environment.bandit κρ)).real F := by
  set Ym : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0
  set A := history IT.obs IT.action Ym M ⁻¹' A'
  have hmh : Measurable (history IT.obs IT.action Ym M) :=
    measurable_history IT.measurable_obs IT.measurable_action (fun n ↦ by
      by_cases hn : n < r
      · simp only [Ym, hn, ↓reduceIte]; exact IT.measurable_feedback n
      · simp only [Ym, hn, ↓reduceIte]; exact measurable_const) M
  let eQρ : Environment Unit α ℝ :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r₀ then ν.prodMkLeft _
        else if n < r then κG.prodMkLeft _ else κρ.prodMkLeft _
      isMarkovKernel_feedback := fun n ↦ by
        by_cases h1 : n < r₀
        · simp only [h1, ↓reduceIte]; infer_instance
        · by_cases h2 : n < r <;> (simp only [h1, h2, ↓reduceIte]; infer_instance) }
  have hAeq : (trajMeasure alg eQ) A = (trajMeasure alg eQρ) A := by
    have hlaw := map_history_ite_lt_eq alg (env := eQ) (env' := eQρ) (fun n hn ↦ by
      by_cases h1 : n < r₀
      · simp [eQρ, h1, heQlt n h1]
      · simp [eQρ, h1, hn, heQge n (not_lt.mp h1)]) halg 0
    rw [← Measure.map_apply hmh hA'm, hlaw, Measure.map_apply hmh hA'm]
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun i c y ↦
    if i < r₀ ∧ c = a then ENNReal.ofReal (Real.exp (-llr (ν a) (κρ a) y))
    else if r₀ ≤ i ∧ i < r ∧ c = a then ENNReal.ofReal (Real.exp (-llr (κG a) (κρ a) y))
    else 1
  have hmeas_llr : ∀ (P : Measure ℝ),
      Measurable fun p : α × ℝ ↦ ENNReal.ofReal (Real.exp (-llr P (κρ a) p.2)) := fun P ↦
    (((Measure.measurable_rnDeriv P (κρ a)).comp
      measurable_snd).ennreal_toReal.log.neg.exp).ennreal_ofReal
  have hw : ∀ i, Measurable fun p : α × ℝ ↦ w i p.1 p.2 := fun i ↦ by
    have hset : MeasurableSet {p : α × ℝ | p.1 = a} := measurable_fst (measurableSet_singleton a)
    by_cases h1 : i < r₀
    · have : (fun p : α × ℝ ↦ w i p.1 p.2) = Set.piecewise {p : α × ℝ | p.1 = a}
          (fun p ↦ ENNReal.ofReal (Real.exp (-llr (ν a) (κρ a) p.2))) (fun _ ↦ 1) := by
        funext ⟨c, y⟩; by_cases hc : c = a <;> simp [w, h1, hc, Set.piecewise]
      rw [this]; exact Measurable.piecewise hset (hmeas_llr (ν a)) measurable_const
    · by_cases h2 : i < r
      · have h1' : r₀ ≤ i := not_lt.mp h1
        have : (fun p : α × ℝ ↦ w i p.1 p.2) = Set.piecewise {p : α × ℝ | p.1 = a}
            (fun p ↦ ENNReal.ofReal (Real.exp (-llr (κG a) (κρ a) p.2))) (fun _ ↦ 1) := by
          funext ⟨c, y⟩; by_cases hc : c = a <;> simp [w, h1, h1', h2, hc, Set.piecewise]
        rw [this]; exact Measurable.piecewise hset (hmeas_llr (κG a)) measurable_const
      · have : (fun p : α × ℝ ↦ w i p.1 p.2) = fun _ ↦ 1 := by funext ⟨c, y⟩; simp [w, h1, h2]
        rw [this]; exact measurable_const
  have hfb : ∀ n z, (eQρ.feedback n z).withDensity (w n z.2) ≤
      (Environment.bandit κρ).feedback n z := fun n z ↦ by
    rw [feedback_bandit, Kernel.prodMkLeft_apply]
    by_cases h1 : n < r₀
    · simp only [eQρ, h1, ↓reduceIte, Kernel.prodMkLeft_apply]
      by_cases hc : z.2 = a
      · subst hc; simp only [w, h1, and_self, ↓reduceIte]; exact withDensity_exp_neg_llr_le hAC1
      · simp only [w, hc, and_false, ↓reduceIte, hνρ _ hc]; exact (withDensity_one (μ := κρ z.2)).le
    · by_cases h2 : n < r
      · have h1' : r₀ ≤ n := not_lt.mp h1
        simp only [eQρ, h1, h2, ↓reduceIte, Kernel.prodMkLeft_apply]
        by_cases hc : z.2 = a
        · subst hc; simp only [w, h1, h1', h2, and_self, false_and, ↓reduceIte]
          exact withDensity_exp_neg_llr_le hAC2
        · simp only [w, hc, and_false, ↓reduceIte, ← hνG _ hc, hνρ _ hc]
          exact (withDensity_one (μ := κρ z.2)).le
      · simp only [eQρ, h1, h2, ↓reduceIte, Kernel.prodMkLeft_apply, w, false_and, and_false]
        exact (withDensity_one (μ := κρ z.2)).le
  have hcm := withDensity_map_hist_le_of_withDensity alg hw hfb M
  let mask : Hist Unit α ℝ M → Hist Unit α ℝ M := fun h i ↦
    if (i : ℕ) < r then h i else ((), (h i).action, 0)
  have hA_pre : IT.hist M ⁻¹' (mask ⁻¹' A') = A := by
    ext ω; simp only [Set.mem_preimage, A, Ym, mask]
    rw [← IT.history_obs_action_feedback, history_ite_lt]
  have hAm'' : MeasurableSet (mask ⁻¹' A') := (measurable_hist_ite_lt r M 0) hA'm
  have hD_meas : Measurable fun h : Hist Unit α ℝ M ↦
      ∏ i : Fin M, w i (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦ (hw i).comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))
  have hprod_ge : ∀ ω ∈ A, ENNReal.ofReal (Real.exp (-B)) ≤
      ∏ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback := fun ω hω ↦ by
    have hfac : ∀ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback =
        ENNReal.ofReal (Real.exp (
          if (i : ℕ) < r₀ ∧ IT.action i ω = a then -llr (ν a) (κρ a) (IT.feedback i ω)
          else if r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ IT.action i ω = a
            then -llr (κG a) (κρ a) (IT.feedback i ω)
          else 0)) := fun i ↦ by
      change (if (i : ℕ) < r₀ ∧ IT.action i ω = a
          then ENNReal.ofReal (Real.exp (-llr (ν a) (κρ a) (IT.feedback i ω)))
        else if r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ IT.action i ω = a
          then ENNReal.ofReal (Real.exp (-llr (κG a) (κρ a) (IT.feedback i ω))) else 1) = _
      split_ifs <;> simp
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦
      if i < r₀ ∧ IT.action i ω = a then -llr (ν a) (κρ a) (IT.feedback i ω)
      else if r₀ ≤ i ∧ i < r ∧ IT.action i ω = a then -llr (κG a) (κρ a) (IT.feedback i ω)
      else 0) M, ← Finset.sum_range_add_sum_Ico _ hrM, ← Finset.sum_range_add_sum_Ico _ hr₀r]
    have hzero : ∑ i ∈ Finset.Ico r M,
        (if i < r₀ ∧ IT.action i ω = a then -llr (ν a) (κρ a) (IT.feedback i ω)
        else if r₀ ≤ i ∧ i < r ∧ IT.action i ω = a then -llr (κG a) (κρ a) (IT.feedback i ω)
        else 0) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi' := (Finset.mem_Ico.mp hi).1
      simp [not_lt.mpr hi', not_lt.mpr (hr₀r.trans hi')]
    have hs1 : ∑ i ∈ Finset.range r₀,
        (if i < r₀ ∧ IT.action i ω = a then -llr (ν a) (κρ a) (IT.feedback i ω)
        else if r₀ ≤ i ∧ i < r ∧ IT.action i ω = a then -llr (κG a) (κρ a) (IT.feedback i ω)
        else 0) =
        -(∑ i ∈ Finset.Ico 0 r₀,
          if IT.action i ω = a then llr (ν a) (κρ a) (IT.feedback i ω) else 0) := by
      rw [Nat.Ico_zero_eq_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ by
        have hlt := Finset.mem_range.mp hi
        by_cases hc : IT.action i ω = a <;> simp [hlt, not_le.mpr hlt, hc]
    have hs2 : ∑ i ∈ Finset.Ico r₀ r,
        (if i < r₀ ∧ IT.action i ω = a then -llr (ν a) (κρ a) (IT.feedback i ω)
        else if r₀ ≤ i ∧ i < r ∧ IT.action i ω = a then -llr (κG a) (κρ a) (IT.feedback i ω)
        else 0) =
        -(∑ i ∈ Finset.Ico r₀ r,
          if IT.action i ω = a then llr (κG a) (κρ a) (IT.feedback i ω) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        by_cases hc : IT.action i ω = a <;> simp [not_lt.mpr h1, h1, h2, hc]
    rw [hzero, add_zero, hs1, hs2]; linarith [hB ω hω]
  have hineq : ENNReal.ofReal (Real.exp (-B)) * (trajMeasure alg eQ) A ≤
      (trajMeasure alg (Environment.bandit κρ)) F := by
    rw [hAeq]
    calc ENNReal.ofReal (Real.exp (-B)) * (trajMeasure alg eQρ) A
        = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-B)) ∂(trajMeasure alg eQρ) :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ω in A, ∏ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback
            ∂(trajMeasure alg eQρ) :=
          setLIntegral_mono (hD_meas.comp (IT.measurable_hist M)) hprod_ge
      _ = ((trajMeasure alg eQρ).map (IT.hist M)).withDensity
            (fun h ↦ ∏ i : Fin M, w i (h i).action (h i).feedback) (mask ⁻¹' A') := by
          rw [withDensity_apply _ hAm'', setLIntegral_map hAm'' hD_meas (IT.measurable_hist M),
            hA_pre]
      _ ≤ (trajMeasure alg (Environment.bandit κρ)).map (IT.hist M) (mask ⁻¹' A') :=
          Measure.le_iff'.mp hcm _
      _ = (trajMeasure alg (Environment.bandit κρ)) A := by
          rw [Measure.map_apply (IT.measurable_hist M) hAm'', hA_pre]
      _ ≤ (trajMeasure alg (Environment.bandit κρ)) F := measure_mono hAF
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  rw [Measure.real, Measure.real]
  calc ((trajMeasure alg eQ) A).toReal
      = Real.exp B * (Real.exp (-B) * ((trajMeasure alg eQ) A).toReal) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp B * ((trajMeasure alg (Environment.bandit κρ)) F).toReal :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le

/-- **Finite-horizon bound two batches ahead, in probability.** -/
private lemma two_batches_tight_finite (alg : Algorithm Unit α ℝ) {r₀ r M : ℕ}
    (hr₀r : r₀ ≤ r) (hrM : r ≤ M) (hM : 0 < M)
    (halg₀ : ∀ n < r, SeesRewardsUpTo alg n r₀) (halg : ∀ n < M, SeesRewardsUpTo alg n r)
    {ν κG κm κp : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel κG]
    [IsMarkovKernel κm] [IsMarkovKernel κp] {a : α}
    (hνG : ∀ b ≠ a, ν b = κG b) (hνm : ∀ b ≠ a, ν b = κm b) (hνp : ∀ b ≠ a, ν b = κp b)
    {D εH k₁ k₂ b B : ℝ} (hD : 0 < D) (hεH : 0 < εH)
    (hACm1 : ν a ≪ κm a) (hACm2 : κG a ≪ κm a) (hACp1 : ν a ≪ κp a) (hACp2 : κG a ≪ κp a)
    (hIm1 : ∃ l, ∀ᵐ y ∂(ν a), llr (ν a) (κm a) y ∈ Set.Icc l (l + D))
    (hIm2 : ∃ l, ∀ᵐ y ∂(κG a), llr (κG a) (κm a) y ∈ Set.Icc l (l + D))
    (hIp1 : ∃ l, ∀ᵐ y ∂(ν a), llr (ν a) (κp a) y ∈ Set.Icc l (l + D))
    (hIp2 : ∃ l, ∀ᵐ y ∂(κG a), llr (κG a) (κp a) y ∈ Set.Icc l (l + D))
    (hklm1 : (klDiv (ν a) (κm a)).toReal + εH ≤ k₁)
    (hklm2 : (klDiv (κG a) (κm a)).toReal + εH ≤ k₂)
    (hklp1 : (klDiv (ν a) (κp a)).toReal + εH ≤ k₁)
    (hklp2 : (klDiv (κG a) (κp a)).toReal + εH ≤ k₂) :
    (trajMeasure alg (Environment.bandit ν)).real
        {ω | (pullCount IT.action a r₀ ω : ℝ) * k₁ +
          ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) * k₂ + 2 * b ≤ B} ≤
      4 * Real.exp (-(8 * εH * b / D ^ 2)) +
        Real.exp B * (2 * (∫ ω, (pullCount IT.action a M ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit κm))) / M +
          2 * (M - ∫ ω, (pullCount IT.action a M ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit κp))) / M) := by
  let eQ : Environment Unit α ℝ :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r₀ then ν.prodMkLeft _ else κG.prodMkLeft _
      isMarkovKernel_feedback := fun n ↦ by
        by_cases hn : n < r₀ <;> (simp only [hn, ↓reduceIte]; infer_instance) }
  set Pν := trajMeasure alg (Environment.bandit ν)
  set PQ := trajMeasure alg eQ
  set Pm := trajMeasure alg (Environment.bandit κm)
  set Pp := trajMeasure alg (Environment.bandit κp)
  set Υ : Set (ℕ → Round Unit α ℝ) := {ω | (pullCount IT.action a r₀ ω : ℝ) * k₁ +
    ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) * k₂ + 2 * b ≤ B}
  set S1m := fun ω ↦ ∑ i ∈ Finset.Ico 0 r₀,
    if IT.action i ω = a then llr (ν a) (κm a) (IT.feedback i ω) else 0
  set S2m := fun ω ↦ ∑ i ∈ Finset.Ico r₀ r,
    if IT.action i ω = a then llr (κG a) (κm a) (IT.feedback i ω) else 0
  set S1p := fun ω ↦ ∑ i ∈ Finset.Ico 0 r₀,
    if IT.action i ω = a then llr (ν a) (κp a) (IT.feedback i ω) else 0
  set S2p := fun ω ↦ ∑ i ∈ Finset.Ico r₀ r,
    if IT.action i ω = a then llr (κG a) (κp a) (IT.feedback i ω) else 0
  set Bad1m := {ω |
    (pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) (κm a)).toReal + εH) + b < S1m ω}
  set Bad2m := {ω | ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
    ((klDiv (κG a) (κm a)).toReal + εH) + b < S2m ω}
  set Bad1p := {ω |
    (pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) (κp a)).toReal + εH) + b < S1p ω}
  set Bad2p := {ω | ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
    ((klDiv (κG a) (κp a)).toReal + εH) + b < S2p ω}
  set Bad := Bad1m ∪ Bad2m ∪ Bad1p ∪ Bad2p
  set T := Badᶜ
  set E := {ω : ℕ → Round Unit α ℝ | (M : ℝ) ≤ 2 * (pullCount IT.action a M ω : ℝ)}
  -- Step 1: `Pν.real Υ = PQ.real Υ`.
  have hΥ_eq : Pν.real Υ = PQ.real Υ := by
    let Ym₀ : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun n ↦ if n < r₀ then IT.feedback n else fun _ ↦ 0
    let Υ₀' : Set (Hist Unit α ℝ r) := {h |
      (∑ i : Fin r, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < r₀ ∧ (h i).action = a then (1 : ℝ) else 0) * k₁ +
      ((∑ i : Fin r, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ (h i).action = a then (1 : ℝ) else 0) -
        ∑ i : Fin r, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < r₀ ∧ (h i).action = a then (1 : ℝ) else 0) * k₂ +
      2 * b ≤ B}
    have hΥ₀'m : MeasurableSet Υ₀' := measurableSet_le
      ((((measurable_hist_sum_ite r 0 r₀ a measurable_const).mul_const k₁).add
        (((measurable_hist_sum_ite r 0 r a measurable_const).sub
          (measurable_hist_sum_ite r 0 r₀ a measurable_const)).mul_const k₂)).add measurable_const)
      measurable_const
    have hpre : history IT.obs IT.action Ym₀ r ⁻¹' Υ₀' = Υ := by
      ext ω; simp only [Set.mem_preimage, Υ₀', Υ, Set.mem_ofPred_eq,
        hist_sum_one_eq hr₀r a Ym₀ ω, hist_sum_one_eq le_rfl a Ym₀ ω]
    have hmh₀ : Measurable (history IT.obs IT.action Ym₀ r) :=
      measurable_history IT.measurable_obs IT.measurable_action (fun n ↦ by
        dsimp only [Ym₀]; split_ifs
        · exact IT.measurable_feedback n
        · exact measurable_const) r
    have hlaw := map_history_ite_lt_eq (M := r) alg (env := Environment.bandit ν) (env' := eQ)
      (fun n hn ↦ by simp [eQ, hn]) halg₀ 0
    rw [← hpre, ← map_measureReal_apply hmh₀ hΥ₀'m, hlaw, map_measureReal_apply hmh₀ hΥ₀'m]
  -- Step 2: Concentration bound `PQ.real Bad ≤ 4 * exp (-8 εH b / D²)`.
  have hllrm : ∀ (P Q : Measure ℝ), Measurable (llr P Q) := fun P Q ↦
    (Measure.measurable_rnDeriv P Q).ennreal_toReal.log
  have hBad1 : ∀ (κ : Kernel α ℝ) [IsMarkovKernel κ], ν a ≪ κ a →
      (∃ l, ∀ᵐ y ∂(ν a), llr (ν a) (κ a) y ∈ Set.Icc l (l + D)) →
      PQ.real {ω | (pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) (κ a)).toReal + εH) + b <
        ∑ i ∈ Finset.Ico 0 r₀, if IT.action i ω = a then llr (ν a) (κ a) (IT.feedback i ω) else 0} ≤
        Real.exp (-(8 * εH * b / D ^ 2)) := fun κ _ hAC ⟨l, hl⟩ ↦ by
    have h := measureReal_sum_gt_le_exp alg eQ a (Nat.zero_le r₀)
      (fun n _ hn z hza ↦ by simp [eQ, hn, hza]) (hllrm (ν a) (κ a)) hD hεH hl (b := b)
    simpa [PQ, (toReal_klDiv_of_measure_eq hAC (by simp)).symm, pullCount] using h
  have hBad2 : ∀ (κ : Kernel α ℝ) [IsMarkovKernel κ], κG a ≪ κ a →
      (∃ l, ∀ᵐ y ∂(κG a), llr (κG a) (κ a) y ∈ Set.Icc l (l + D)) →
      PQ.real {ω | ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
          ((klDiv (κG a) (κ a)).toReal + εH) + b <
        ∑ i ∈ Finset.Ico r₀ r,
          if IT.action i ω = a then llr (κG a) (κ a) (IT.feedback i ω) else 0} ≤
        Real.exp (-(8 * εH * b / D ^ 2)) := fun κ _ hAC ⟨l, hl⟩ ↦ by
    have h := measureReal_sum_gt_le_exp alg eQ a hr₀r
      (fun n hn _ z hza ↦ by simp [eQ, not_lt.mpr hn, hza]) (hllrm (κG a) (κ a)) hD hεH hl (b := b)
    simpa [PQ, (toReal_klDiv_of_measure_eq hAC (by simp)).symm] using h
  have hBad : PQ.real Bad ≤ 4 * Real.exp (-(8 * εH * b / D ^ 2)) := by
    have h1 := hBad1 κm hACm1 hIm1
    have h2 := hBad2 κm hACm2 hIm2
    have h3 := hBad1 κp hACp1 hIp1
    have h4 := hBad2 κp hACp2 hIp2
    calc PQ.real Bad ≤ PQ.real (Bad1m ∪ Bad2m ∪ Bad1p) + PQ.real Bad2p := measureReal_union_le _ _
      _ ≤ PQ.real (Bad1m ∪ Bad2m) + PQ.real Bad1p + PQ.real Bad2p := by
        linarith [measureReal_union_le (μ := PQ) (Bad1m ∪ Bad2m) Bad1p]
      _ ≤ PQ.real Bad1m + PQ.real Bad2m + PQ.real Bad1p + PQ.real Bad2p := by
        linarith [measureReal_union_le (μ := PQ) Bad1m Bad2m]
      _ ≤ 4 * Real.exp (-(8 * εH * b / D ^ 2)) := by linarith
  -- Step 3: Express `Υ`, `T`, `E` as preimages under the `r`-masked `M`-round history.
  let Ymr : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0
  let pS : ℕ → Hist Unit α ℝ M → ℝ := fun s h ↦
    ∑ i : Fin M, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (h i).action = a then 1 else 0
  let sH : ℕ → ℕ → (ℝ → ℝ) → Hist Unit α ℝ M → ℝ := fun s₀ s₁ f h ↦
    ∑ i : Fin M, if s₀ ≤ (i : ℕ) ∧ (i : ℕ) < s₁ ∧ (h i).action = a then f (h i).feedback else 0
  let Υ' : Set (Hist Unit α ℝ M) := {h | pS r₀ h * k₁ + (pS r h - pS r₀ h) * k₂ + 2 * b ≤ B}
  let T' : Set (Hist Unit α ℝ M) :=
    ({h | pS r₀ h * ((klDiv (ν a) (κm a)).toReal + εH) + b < sH 0 r₀ (llr (ν a) (κm a)) h} ∪
     {h | (pS r h - pS r₀ h) * ((klDiv (κG a) (κm a)).toReal + εH) + b <
        sH r₀ r (llr (κG a) (κm a)) h} ∪
     {h | pS r₀ h * ((klDiv (ν a) (κp a)).toReal + εH) + b < sH 0 r₀ (llr (ν a) (κp a)) h} ∪
     {h | (pS r h - pS r₀ h) * ((klDiv (κG a) (κp a)).toReal + εH) + b <
        sH r₀ r (llr (κG a) (κp a)) h})ᶜ
  let E' : Set (Hist Unit α ℝ M) := {h | (M : ℝ) ≤ 2 * pS M h}
  have hpSm : ∀ s, Measurable (pS s) := fun s ↦ measurable_hist_sum_ite M 0 s a measurable_const
  have hΥ'm : MeasurableSet Υ' := measurableSet_le
    ((((hpSm r₀).mul_const k₁).add (((hpSm r).sub (hpSm r₀)).mul_const k₂)).add measurable_const)
    measurable_const
  have hT'm : MeasurableSet T' := by
    refine (((MeasurableSet.union ?_ ?_).union ?_).union ?_).compl
    · exact measurableSet_lt (((hpSm r₀).mul_const _).add measurable_const)
        (measurable_hist_sum_ite M 0 r₀ a (hllrm _ _))
    · exact measurableSet_lt ((((hpSm r).sub (hpSm r₀)).mul_const _).add measurable_const)
        (measurable_hist_sum_ite M r₀ r a (hllrm _ _))
    · exact measurableSet_lt (((hpSm r₀).mul_const _).add measurable_const)
        (measurable_hist_sum_ite M 0 r₀ a (hllrm _ _))
    · exact measurableSet_lt ((((hpSm r).sub (hpSm r₀)).mul_const _).add measurable_const)
        (measurable_hist_sum_ite M r₀ r a (hllrm _ _))
  have hE'm : MeasurableSet E' := measurableSet_le measurable_const ((hpSm M).const_mul 2)
  have hpreΥ : history IT.obs IT.action Ymr M ⁻¹' Υ' = Υ := by
    ext ω; simp only [Set.mem_preimage, Υ', Υ, Set.mem_ofPred_eq, pS,
      hist_sum_one_eq (hr₀r.trans hrM) a Ymr ω, hist_sum_one_eq hrM a Ymr ω]
  have hpreT : history IT.obs IT.action Ymr M ⁻¹' T' = T := by
    ext ω
    simp only [Set.mem_preimage, T', T, Bad, Bad1m, Bad2m, Bad1p, Bad2p, Set.mem_compl_iff,
      Set.mem_union, Set.mem_ofPred_eq, pS, sH, S1m, S2m, S1p, S2p]
    rw [hist_sum_one_eq (hr₀r.trans hrM) a Ymr ω, hist_sum_one_eq hrM a Ymr ω,
      hist_sum_ite_eq (Nat.zero_le r₀) hr₀r hrM a (llr (ν a) (κm a)) ω,
      hist_sum_ite_eq hr₀r le_rfl hrM a (llr (κG a) (κm a)) ω,
      hist_sum_ite_eq (Nat.zero_le r₀) hr₀r hrM a (llr (ν a) (κp a)) ω,
      hist_sum_ite_eq hr₀r le_rfl hrM a (llr (κG a) (κp a)) ω]
  have hpreE : history IT.obs IT.action Ymr M ⁻¹' E' = E := by
    ext ω; simp only [Set.mem_preimage, E', E, Set.mem_ofPred_eq, pS,
      hist_sum_one_eq le_rfl a Ymr ω]
  have hMb_nonneg : ∀ ω, (0 : ℝ) ≤ (pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω :=
    fun ω ↦ sub_nonneg.mpr (by
      exact_mod_cast pullCount_mono (A := (IT.action : ℕ → (ℕ → Round Unit α ℝ) → α)) a hr₀r ω)
  -- Step 4: Change of measure on `Υ ∩ T ∩ E` (`κm`) and `Υ ∩ T ∩ Eᶜ` (`κp`).
  have hE_bound : PQ.real (Υ ∩ T ∩ E) ≤ Real.exp B * Pm.real E := by
    have hpre : history IT.obs IT.action Ymr M ⁻¹' (Υ' ∩ T' ∩ E') = Υ ∩ T ∩ E := by
      simp only [Set.preimage_inter, hpreΥ, hpreT, hpreE]
    rw [← hpre]
    refine measureReal_inter_le_exp_mul alg hr₀r hrM halg hνG hνm hACm1 hACm2
      (fun n hn ↦ by simp [eQ, hn]) (fun n hn ↦ by simp [eQ, not_lt.mpr hn])
      ((hΥ'm.inter hT'm).inter hE'm) (by rw [hpre]; exact Set.inter_subset_right) fun ω hω ↦ ?_
    rw [hpre] at hω; obtain ⟨⟨hΥω, hTω⟩, -⟩ := hω
    simp only [T, Bad, Set.mem_compl_iff, Set.mem_union, not_or, Bad1m, Bad2m, Bad1p, Bad2p,
      Set.mem_ofPred_eq, not_lt] at hTω
    simp only [Υ, Set.mem_ofPred_eq] at hΥω
    have hN0 : (0 : ℝ) ≤ pullCount IT.action a r₀ ω := Nat.cast_nonneg _
    nlinarith [hTω.1.1.1, hTω.1.1.2, hMb_nonneg ω]
  have hEc_bound : PQ.real (Υ ∩ T ∩ Eᶜ) ≤ Real.exp B * Pp.real Eᶜ := by
    have hpre : history IT.obs IT.action Ymr M ⁻¹' (Υ' ∩ T' ∩ E'ᶜ) = Υ ∩ T ∩ Eᶜ := by
      simp only [Set.preimage_inter, Set.preimage_compl, hpreΥ, hpreT, hpreE]
    rw [← hpre]
    refine measureReal_inter_le_exp_mul alg hr₀r hrM halg hνG hνp hACp1 hACp2
      (fun n hn ↦ by simp [eQ, hn]) (fun n hn ↦ by simp [eQ, not_lt.mpr hn])
      ((hΥ'm.inter hT'm).inter hE'm.compl) (by rw [hpre]; exact Set.inter_subset_right)
      fun ω hω ↦ ?_
    rw [hpre] at hω; obtain ⟨⟨hΥω, hTω⟩, -⟩ := hω
    simp only [T, Bad, Set.mem_compl_iff, Set.mem_union, not_or, Bad1m, Bad2m, Bad1p, Bad2p,
      Set.mem_ofPred_eq, not_lt] at hTω
    simp only [Υ, Set.mem_ofPred_eq] at hΥω
    have hN0 : (0 : ℝ) ≤ pullCount IT.action a r₀ ω := Nat.cast_nonneg _
    nlinarith [hTω.1.2, hTω.2, hMb_nonneg ω]
  have hsub : Υ ⊆ Bad ∪ ((Υ ∩ T ∩ E) ∪ (Υ ∩ T ∩ Eᶜ)) := fun ω hω ↦ by
    by_cases hBω : ω ∈ Bad
    · exact Or.inl hBω
    · by_cases hEω : ω ∈ E
      · exact Or.inr (Or.inl ⟨⟨hω, hBω⟩, hEω⟩)
      · exact Or.inr (Or.inr ⟨⟨hω, hBω⟩, hEω⟩)
  calc Pν.real Υ = PQ.real Υ := hΥ_eq
    _ ≤ PQ.real (Bad ∪ ((Υ ∩ T ∩ E) ∪ (Υ ∩ T ∩ Eᶜ))) := measureReal_mono hsub
    _ ≤ PQ.real Bad + (PQ.real (Υ ∩ T ∩ E) + PQ.real (Υ ∩ T ∩ Eᶜ)) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 4 * Real.exp (-(8 * εH * b / D ^ 2)) + Real.exp B * (Pm.real E + Pp.real Eᶜ) := by linarith
    _ ≤ _ := by
        gcongr
        · exact measureReal_le_two_mul_integral_pullCount_div alg _ a hM
        · exact measureReal_compl_le_two_mul_sub_integral_pullCount_div alg _ a hM

end FiniteHorizon

/-- [INC-P000, Lemma `lem:twobatches`(i)] Let the grid have `liminf_ℓ B_ℓ / t_ℓ > 0`, let the
learner be batched and consistent on `𝒫`, let `ν ∈ 𝒫` and let `a` be a sub-optimal arm. If the
number of pulls of `a` in batch `ℓ` is tight at the scale `log t_(ℓ+1)`, then for every
`ε ∈ (0, 1)`, `P_ν(N_a(t_(ℓ-1)) ≤ (1 - ε) log t_(ℓ+1) / d_a) → 0` as `ℓ → ∞`, with
`d_a = 𝒦_inf(ν_a, m⋆)`. Neither `K ≥ 2` nor `liminf_ℓ B_ℓ / t_ℓ > 0` is used. -/
theorem two_batches_ahead_tight {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (_hB : ∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop, b < ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / g.t ℓ)
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (htight : ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
      (Learning.trajMeasure alg (Learning.Environment.bandit ν)).real
        {ω | C * Real.log (g.t (ℓ + 1)) <
          (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ) -
            Learning.pullCount Learning.IT.action a (g.t (ℓ - 1)) ω} ≤ η) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun ℓ ↦ (Learning.trajMeasure alg (Learning.Environment.bandit ν)).real
        {ω | (Learning.pullCount Learning.IT.action a (g.t (ℓ - 1)) ω : ℝ) ≤
          (1 - ε) * Real.log (g.t (ℓ + 1)) /
            (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
              (⨆ b, ∫ y, id y ∂(ν b))).toReal})
      Filter.atTop (nhds 0) := by
  intro ε hε
  set m := ⨆ b, ∫ y, id y ∂(ν b)
  set d := (dInf unitLaws (ν a) m).toReal
  have hfin : dInf unitLaws (ν a) m ≠ ∞ := dInf_unitLaws_ne_top (hν.1 a) hν.2
  have hkl_all := boundary_tilts_kl _hK ν hν ha
  have hdpos : 0 < d := ENNReal.toReal_pos hkl_all.2.2.ne' hfin
  rw [Metric.tendsto_atTop]
  intro η₀ hη₀
  set η := η₀ / 2 with hη_def
  have hη : 0 < η := by positivity
  -- Step 1: Choose `C ≥ 1` from tightness and boundary tilt `G` from `boundary_tilts_kl`.
  obtain ⟨Craw, hCraw⟩ := htight (η / 3) (by positivity)
  set C := max Craw 1
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set α' := ε / 8 with hα_def
  have hα0 : 0 < α' := by rw [hα_def]; linarith [hε.1]
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have htarget_gt : d < d * (1 - 5 * α') / (1 - ε) := by
    rw [lt_div_iff₀ h1ε, hα_def]; nlinarith [hε.1, hε.2]
  have hinf_lt : dInf unitLaws (ν a) m < ENNReal.ofReal (d * (1 - 5 * α') / (1 - ε)) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr htarget_gt
  rw [← hkl_all.1] at hinf_lt
  have hexG : ∃ G ∈ {G : Measure ℝ | G ∈ unitLaws ∧ ∫ x, x ∂G = m ∧
        ∃ (h : ℝ → ℝ≥0∞) (cG : ℝ≥0∞) (C : ℝ), Measurable h ∧
          G = (ν a).withDensity h + cG • Measure.dirac 1 ∧
          ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧
            h y ≤ ENNReal.ofReal (Real.exp C)},
      klDiv (ν a) G < ENNReal.ofReal (d * (1 - 5 * α') / (1 - ε)) := by
    by_contra h
    push Not at h
    exact not_le_of_gt hinf_lt (le_iInf₂ fun G hG ↦ h G hG)
  obtain ⟨G, ⟨hGunit, hGmean, hGtilt⟩, hGkl_lt⟩ := hexG
  have hGkl_ne : klDiv (ν a) G ≠ ∞ := ne_top_of_lt hGkl_lt
  set KG := (klDiv (ν a) G).toReal
  have hKG_le : KG ≤ d * (1 - 5 * α') / (1 - ε) := (ENNReal.toReal_lt_of_lt_ofReal hGkl_lt).le
  have hKG_pos : 0 < KG := lt_of_lt_of_le hdpos (ENNReal.toReal_mono hGkl_ne
    (hkl_all.2.1 G hGunit hGmean hGtilt))
  -- Step 2: Choose `s ∈ (0, 1)` and `εH > 0`.
  set δ := min (α' * d / (1 - ε)) (α' / C)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  set εH := δ / 2
  have hεH0 : 0 < εH := by positivity
  set s := 1 - Real.exp (-εH)
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [Real.exp_lt_one_iff.mpr (show -εH < 0 by linarith)],
      by linarith [Real.exp_pos (-εH)]⟩
  have hlog1s : Real.log (1 / (1 - s)) = εH := by
    rw [show 1 - s = Real.exp (-εH) by ring, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  set k₁ := KG + Real.log (1 / (1 - s)) + εH
  set k₂ := Real.log (1 / (1 - s)) + εH
  have hk₂_eq : k₂ = δ := by simp only [k₂, hlog1s, εH]; ring
  have hk₁_pos : 0 < k₁ := by linarith [hKG_pos, hlog1s]
  have hk₂_pos : 0 < k₂ := by linarith [hk₂_eq]
  have hCk₂ : C * k₂ ≤ α' := by
    rw [hk₂_eq]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le).trans_eq (mul_div_cancel₀ _ hC0.ne')
  have hk₁_bound : (1 - ε) / d * k₁ ≤ 1 - 4 * α' := by
    have h1 : (1 - ε) / d * KG ≤ 1 - 5 * α' :=
      (mul_le_mul_of_nonneg_left hKG_le (by positivity)).trans_eq (by field_simp)
    have h2 : (1 - ε) / d * δ ≤ α' :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
    have : k₁ = KG + δ := by simp only [k₁, hlog1s, εH]; ring
    rw [this, mul_add]; linarith
  -- Step 3: Build `κG`, `κm`, `κp` from `boundary_tilts_mix`.
  obtain ⟨⟨hρm_lt, hρp_gt, hρp_lt1⟩, ⟨Draw, hDraw⟩, hkl_mix⟩ :=
    boundary_tilts_mix _hK ν hν ha G hGunit hGmean hGtilt hs
  set D := max Draw 1
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDraw_le : Draw ≤ D := le_max_left _ _
  set ρm := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (0 : ℝ)
  set ρp := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (1 : ℝ)
  have hρm_unit : ρm ∈ unitLaws :=
    (mix_mem_unitLaws hGunit (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs.1.le hs.2.le).1
  have hρp_unit : ρp ∈ unitLaws :=
    (mix_mem_unitLaws hGunit (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs.1.le hs.2.le).1
  have hupd : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      ∀ c, IsProbabilityMeasure (Function.update (fun c ↦ ν c) a ρ c) := fun ρ hρ c ↦ by
    rcases eq_or_ne c a with rfl | hc
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hc]; infer_instance
  have := hupd G hGunit.1; have := hupd ρm hρm_unit.1; have := hupd ρp hρp_unit.1
  set κG := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G)
  set κm := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρm)
  set κp := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρp)
  have hκGa : κG a = G := by simp [κG]
  have hκma : κm a = ρm := by simp [κm]
  have hκpa : κp a = ρp := by simp [κp]
  have hνG : ∀ c ≠ a, ν c = κG c := fun c hc ↦ by simp [κG, Function.update_of_ne hc]
  have hνm : ∀ c ≠ a, ν c = κm c := fun c hc ↦ by simp [κm, Function.update_of_ne hc]
  have hνp : ∀ c ≠ a, ν c = κp c := fun c hc ↦ by simp [κp, Function.update_of_ne hc]
  have hmean_le : ∀ c, (ν c)[id] ≤ m := fun c ↦
    le_ciSup (f := fun c ↦ (ν c)[id]) (Set.finite_range _).bddAbove c
  have : Nonempty α := ⟨a⟩
  obtain ⟨bs, hbs⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ (ν c)[id])
  have hbsa : bs ≠ a := by
    rintro rfl; have := ha; rw [gap] at this
    change 0 < m - (ν bs)[id] at this; have : (ν bs)[id] = m := hbs; linarith
  have hmem_bandit : ∀ κ : Kernel α ℝ, (∀ c ≠ a, ν c = κ c) → κ a ∈ unitLaws → (κ a)[id] < 1 →
      κ ∈ unitBandits α := fun κ hκ hκa hκa1 ↦ ⟨fun c ↦ by
      rcases eq_or_ne c a with rfl | hc
      · exact hκa
      · rw [← hκ c hc]; exact hν.1 c, by
      obtain ⟨c₀, hc₀⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ (κ c)[id])
      rw [← hc₀]; rcases eq_or_ne c₀ a with rfl | hc
      · exact hκa1
      · rw [← hκ c₀ hc]; exact (hmean_le c₀).trans_lt hν.2⟩
  have hκm_mem : κm ∈ unitBandits α :=
    hmem_bandit κm hνm (by rwa [hκma]) (by rw [hκma]; exact lt_trans hρm_lt hν.2)
  have hκp_mem : κp ∈ unitBandits α :=
    hmem_bandit κp hνp (by rwa [hκpa]) (by rw [hκpa]; exact hρp_lt1)
  have hgapm : 0 < gap κm a := by
    have h1 := LMLExplore.Bandits.sub_le_gap κm a bs
    rw [hκma, ← hνm bs hbsa] at h1; have : (ν bs)[id] = m := hbs
    change ρm[id] < m at hρm_lt; linarith
  have hgapp : ∀ c ≠ a, 0 < gap κp c := fun c hc ↦ by
    have h1 := LMLExplore.Bandits.sub_le_gap κp c a
    rw [hκpa, ← hνp c hc] at h1; change m < ρp[id] at hρp_gt; linarith [hmean_le c]
  obtain ⟨hACm1, hACm2, ⟨lm1, hlm1⟩, ⟨lm2, hlm2⟩⟩ := hDraw ρm (Or.inl rfl)
  obtain ⟨hACp1, hACp2, ⟨lp1, hlp1⟩, ⟨lp2, hlp2⟩⟩ := hDraw ρp (Or.inr rfl)
  have hlog1s_nn : 0 ≤ Real.log (1 / (1 - s)) := by rw [hlog1s]; exact hεH0.le
  have hkl_toReal : ∀ ρ, (ρ = ρm ∨ ρ = ρp) →
      (klDiv (ν a) ρ).toReal + εH ≤ k₁ ∧ (klDiv G ρ).toReal + εH ≤ k₂ := fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := hkl_mix ρ hρ
    have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGkl_ne, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add hGkl_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog1s_nn] at h1'
    have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal hlog1s_nn] at h2'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hklm1, hklm2⟩ := hkl_toReal ρm (Or.inl rfl)
  obtain ⟨hklp1, hklp2⟩ := hkl_toReal ρp (Or.inr rfl)
  -- Step 4: Choose `b > 0` and take `ℓ` sufficiently large.
  set b := max 1 (D ^ 2 / (8 * εH) * Real.log (12 / η))
  have hb_exp : 4 * Real.exp (-(8 * εH * b / D ^ 2)) ≤ η / 3 := by
    have hle : Real.log (12 / η) ≤ 8 * εH * b / D ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_max_right 1 (D ^ 2 / (8 * εH) * Real.log (12 / η)))
        (show 0 ≤ 8 * εH / D ^ 2 by positivity)
      calc Real.log (12 / η) = (8 * εH / D ^ 2) * (D ^ 2 / (8 * εH) * Real.log (12 / η)) := by
            field_simp
        _ ≤ (8 * εH / D ^ 2) * b := hmul
        _ = 8 * εH * b / D ^ 2 := by ring
    have h1 : Real.exp (-(8 * εH * b / D ^ 2)) ≤ η / 12 :=
      (Real.exp_le_exp.mpr (neg_le_neg hle)).trans_eq (by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp)
    linarith
  have hKα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  set δc := 1 / (8 * (Fintype.card α : ℝ))
  have hδc : 0 < δc := by positivity
  have hδcK : (Fintype.card α : ℝ) * δc ≤ 1 / 8 := le_of_eq (by simp only [δc]; field_simp)
  have hA := (tendsto_order.1 ((hc κm hκm_mem a hgapm α' hα0).comp
    (tendsto_add_atTop_nat 1))).2 δc hδc
  have hB : ∀ᶠ ℓ in atTop, ∀ c, c ≠ a →
      (∫ ω, (pullCount IT.action c (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit κp))) / (g.t (ℓ + 1) : ℝ) ^ α' < δc :=
    eventually_all.2 fun c ↦ by
      by_cases hca : c = a
      · exact Eventually.of_forall fun _ h ↦ absurd hca h
      · exact ((tendsto_order.1 ((hc κp hκp_mem c (hgapp c hca) α' hα0).comp
          (tendsto_add_atTop_nat 1))).2 δc hδc).mono fun _ h _ ↦ h
  have ht_atTop : Tendsto (fun ℓ ↦ (g.t (ℓ + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have h2b : ∀ᶠ ℓ in atTop, 2 * b ≤ α' * Real.log (g.t (ℓ + 1)) :=
    ((Real.tendsto_log_atTop.comp ht_atTop).const_mul_atTop hα0).eventually_ge_atTop (2 * b)
  have hrpow_small : ∀ᶠ ℓ in atTop, (g.t (ℓ + 1) : ℝ) ^ (-α') / 2 ≤ η / 3 :=
    ((tendsto_order.1 (by simpa using ((tendsto_rpow_neg_atTop hα0).comp ht_atTop).div_const 2)).2
      (η / 3) (by positivity)).mono fun _ h ↦ h.le
  have h_ev : ∀ᶠ ℓ in atTop,
      (trajMeasure alg (Environment.bandit ν)).real
        {ω | (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) ≤
          (1 - ε) * Real.log (g.t (ℓ + 1)) / d} ≤ η := by
    filter_upwards [eventually_ge_atTop 1, hCraw, hA, hB, h2b, hrpow_small] with
      ℓ hℓ1 htightℓ hAℓ hBℓ h2bℓ hrpowℓ
    simp only [Function.comp_apply] at hAℓ
    have hr₀r : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
    have hrM : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
    have hMpos : 0 < g.t (ℓ + 1) := by have := g.two_le_t (ℓ := ℓ + 1) (by omega); omega
    have hMposR : (0 : ℝ) < g.t (ℓ + 1) := by exact_mod_cast hMpos
    have hlogpos : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
    have halg₀ : ∀ n < g.t ℓ, SeesRewardsUpTo alg n (g.t (ℓ - 1)) := fun n hn ↦ by
      have : g.t ℓ = g.t ((ℓ - 1) + 1) := by congr 1; omega
      exact hb.seesRewardsUpTo_of_lt (this ▸ hn)
    set B := (1 - 2 * α') * Real.log (g.t (ℓ + 1))
    have hfin_bound := two_batches_tight_finite alg hr₀r hrM hMpos halg₀
      (fun _ hn ↦ hb.seesRewardsUpTo_of_lt hn) hνG hνm hνp (k₁ := k₁) (k₂ := k₂) hD0 hεH0
      (by rwa [hκma]) (by rwa [hκGa, hκma]) (by rwa [hκpa]) (by rwa [hκGa, hκpa])
      ⟨lm1, by rw [hκma]; exact hlm1.mono fun y hy ↦ ⟨by rw [llr_def]; exact hy.1,
        by rw [llr_def]; linarith [hy.2, hDraw_le]⟩⟩
      ⟨lm2, by rw [hκGa, hκma]; exact hlm2.mono fun y hy ↦ ⟨by rw [llr_def]; exact hy.1,
        by rw [llr_def]; linarith [hy.2, hDraw_le]⟩⟩
      ⟨lp1, by rw [hκpa]; exact hlp1.mono fun y hy ↦ ⟨by rw [llr_def]; exact hy.1,
        by rw [llr_def]; linarith [hy.2, hDraw_le]⟩⟩
      ⟨lp2, by rw [hκGa, hκpa]; exact hlp2.mono fun y hy ↦ ⟨by rw [llr_def]; exact hy.1,
        by rw [llr_def]; linarith [hy.2, hDraw_le]⟩⟩
      (by rw [hκma]; exact hklm1) (by rw [hκGa, hκma]; exact hklm2)
      (by rw [hκpa]; exact hklp1) (by rw [hκGa, hκpa]; exact hklp2) (b := b) (B := B)
    have hMp : 0 < (g.t (ℓ + 1) : ℝ) ^ α' := Real.rpow_pos_of_pos hMposR α'
    have hrhs := two_mul_integral_pullCount_div_add_le_rpow_div alg κm κp a hMpos hδc.le hδcK
      ((div_lt_iff₀ hMp).mp hAℓ).le (fun c hc ↦ ((div_lt_iff₀ hMp).mp (hBℓ c hc)).le)
    have hexp_rhs : Real.exp B * ((g.t (ℓ + 1) : ℝ) ^ α' / (g.t (ℓ + 1) : ℝ) / 2) =
        (g.t (ℓ + 1) : ℝ) ^ (-α') / 2 := by
      have h1 : Real.exp B = (g.t (ℓ + 1) : ℝ) ^ (1 - 2 * α') := by
        rw [show B = Real.log (g.t (ℓ + 1)) * (1 - 2 * α') by ring, Real.rpow_def_of_pos hMposR]
      rw [h1, div_div, mul_div_assoc', ← Real.rpow_add hMposR,
        show (g.t (ℓ + 1) : ℝ) ^ (1 - 2 * α' + α') / ((g.t (ℓ + 1) : ℝ) * 2) =
          ((g.t (ℓ + 1) : ℝ) ^ (1 - α') / (g.t (ℓ + 1) : ℝ) ^ (1 : ℝ)) / 2 by
            rw [Real.rpow_one, div_div]; congr 2; ring,
        ← Real.rpow_sub hMposR]
      congr 2; ring
    have hΥ_le : (trajMeasure alg (Environment.bandit ν)).real
        {ω | (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) * k₁ +
          ((pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω) * k₂ +
          2 * b ≤ B} ≤ 2 * (η / 3) := by
      calc (trajMeasure alg (Environment.bandit ν)).real _
          ≤ 4 * Real.exp (-(8 * εH * b / D ^ 2)) +
              Real.exp B * ((g.t (ℓ + 1) : ℝ) ^ α' / (g.t (ℓ + 1) : ℝ) / 2) :=
            hfin_bound.trans
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrhs (Real.exp_pos B).le))
        _ = 4 * Real.exp (-(8 * εH * b / D ^ 2)) + (g.t (ℓ + 1) : ℝ) ^ (-α') / 2 := by rw [hexp_rhs]
        _ ≤ 2 * (η / 3) := by linarith [hb_exp, hrpowℓ]
    have htight_C : (trajMeasure alg (Environment.bandit ν)).real
        {ω | C * Real.log (g.t (ℓ + 1)) <
          (pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω} ≤
        η / 3 :=
      (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith [mul_le_mul_of_nonneg_right (le_max_left Craw 1) hlogpos.le]).trans htightℓ
    have hincl : {ω : ℕ → Round Unit α ℝ |
        (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) ≤ (1 - ε) * Real.log (g.t (ℓ + 1)) / d} ⊆
      {ω | (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) * k₁ +
          ((pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω) * k₂ +
          2 * b ≤ B} ∪
      {ω | C * Real.log (g.t (ℓ + 1)) <
          (pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω} :=
      fun ω hω ↦ by
        by_cases hM_gt : C * Real.log (g.t (ℓ + 1)) <
            (pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω
        · exact Or.inr hM_gt
        · refine Or.inl ?_; push Not at hM_gt; simp only [Set.mem_ofPred_eq] at hω ⊢
          have ht1 : (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) * k₁ ≤
              (1 - 4 * α') * Real.log (g.t (ℓ + 1)) :=
            calc (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ) * k₁
                ≤ ((1 - ε) * Real.log (g.t (ℓ + 1)) / d) * k₁ :=
                  mul_le_mul_of_nonneg_right hω hk₁_pos.le
              _ = ((1 - ε) / d * k₁) * Real.log (g.t (ℓ + 1)) := by ring
              _ ≤ (1 - 4 * α') * Real.log (g.t (ℓ + 1)) :=
                  mul_le_mul_of_nonneg_right hk₁_bound hlogpos.le
          have ht2 : ((pullCount IT.action a (g.t ℓ) ω : ℝ) -
              pullCount IT.action a (g.t (ℓ - 1)) ω) * k₂ ≤ α' * Real.log (g.t (ℓ + 1)) :=
            calc ((pullCount IT.action a (g.t ℓ) ω : ℝ) -
                  pullCount IT.action a (g.t (ℓ - 1)) ω) * k₂
                ≤ (C * Real.log (g.t (ℓ + 1))) * k₂ := mul_le_mul_of_nonneg_right hM_gt hk₂_pos.le
              _ = (C * k₂) * Real.log (g.t (ℓ + 1)) := by ring
              _ ≤ α' * Real.log (g.t (ℓ + 1)) := mul_le_mul_of_nonneg_right hCk₂ hlogpos.le
          linarith
    exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  exact ⟨N, fun ℓ hℓ ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith [hN ℓ hℓ, hη_def]⟩

end Incognita.P000
