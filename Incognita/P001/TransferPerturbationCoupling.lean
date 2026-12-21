/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferCoupling
public import Incognita.P001.TransferPerturbation
public import Incognita.P001.TransferPerturbationStack

/-! # P001, `prop:lowtilt`: the coupling, and the proof of the proposition

The assembly of the proof of the frozen statement `Incognita.Statements.P001.transfer_perturbation`
[INC-P001, Proposition `prop:lowtilt`]: the proof of `thm:lowEF` with the standardized score
`ḡ(X)` embedded in place of the standardized reward (`exists_embedded_stack_score`).

## Main statements

* `abs_sum_lintegral_sub_risk_le_of`: Step 7 on a strong model, for any reward map and any
  log-likelihood `a` with `‖a - log M_h‖_{L²} ≤ λ` and `E[e^{2a}] ≤ C`.
* `lintegral_sq_sum_add_add_le`: Minkowski's inequality for the three terms of Step 6.
* `integral_sq_mean_sub_one_le_pi`: `E[(T⁻¹ ∑_{j < T} D(X_j) - 1)²] ≤ E[D(X_0)²]/T` for i.i.d.
  `X_j` (the second bullet of Step 6).
* `transfer_perturbation`: the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Core

open scoped unitInterval

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **Step 7 of the proof of [INC-P001, Proposition `prop:lowtilt`] on a strong model** (the
general form of `abs_sum_lintegral_sub_risk_le`). Let `ϱ^k_j` be marks as in
`exists_embedded_stack` (nondecreasing `𝒢^k`-stopping times, finite almost surely, `ϱ^k_0 = 0`),
`Z` the simulated rewards with a Borel reward map `z` and uniforms `u'`, `Q̃` the simulated limit
policy and `N_k(T)` the pull counts of the learner run on the seeds `u₀(U)` and on `Z`. Let
`L = exp(a)`, `|h_k| ≤ H`, `‖a - log M_h‖_{L²} ≤ λ`, `E[L²] ≤ C`, `C ≥ e^{K H²}`, and
`E[(max_{n ≤ T} |ϱ^k_n - n/T|)²] ≤ r'²` (Step 5). Then
`|∑_k (max_i h_i - h_k) E[L N_k(T)]/T - r(Q̃, h)| ≤ 2H (2 √C λ) + 2H e^{K H²/2} K r'`. -/
lemma abs_sum_lintegral_sub_risk_le_of (hM : IsStrongModel α P U Y) {T : ℕ} (hT : 1 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (hϱ0 : ∀ k ω, ϱ k 0 ω = 0) (hϱ_mono : ∀ k j ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j,
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j))
    {h : α → ℝ} {H lam r' C : ℝ} (hH : 0 ≤ H) (hh : ∀ k, |h k| ≤ H) (hlam : 0 ≤ lam)
    (hr' : 0 ≤ r')
    (hD : ∀ k, ∫⁻ ω, ENNReal.ofReal
          ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
        ENNReal.ofReal (r' ^ 2))
    (a : Ω → ℝ) (ham : Measurable a)
    (hab : ∫⁻ ω, ENNReal.ofReal ((a ω - ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
      ENNReal.ofReal (lam ^ 2))
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hCH : Real.exp (Fintype.card α * H ^ 2) ≤ C) :
    |(∑ k, ((⨆ i, h i) - h k) * (∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T
          (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ≥0∞) ∂P).toReal) / T -
      (risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h).toReal| ≤
      2 * H * (2 * Real.sqrt C * lam) +
        2 * H * (Real.sqrt (Real.exp (Fintype.card α * H ^ 2)) * (Fintype.card α * r')) := by
  have hPr := hM.isProbabilityMeasure
  have : Nonempty α := ⟨k₀⟩
  obtain ⟨hQ, hrisk⟩ := simulated_isLimitPolicy P U Y hM T hT alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hϱ_mono k j ω) (fun k j _ ↦ hϱ_stop k j) (fun k j _ ↦ hϱ_fin k j) _ hz u₀ hu₀
    _ hu'
  obtain ⟨π, hπ⟩ := exists_discrete_tendsto_simRun P U Y hM T hT alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hϱ_mono k j ω) (fun k j _ ↦ hϱ_stop k j) (fun k j _ ↦ hϱ_fin k j) _ hz u₀ hu₀
    _ hu'
  have hsimm := aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun m ↦
    ((π m).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)).aemeasurable) hπ
  have hτ := ae_of_ae_map hsimm (hQ.ae_mem.mono fun _ h ↦ h.2)
  have hF : ∀ᵐ ω ∂P, ∀ k j, ϱ k j ω ≠ ⊤ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hϱ_fin k j
  -- measurability
  have hϱm : ∀ k j, Measurable (ϱ k j) := fun k j ↦ (hϱ_stop k j).measurable'
  have hZm := measurable_simReward hM.measurable_U hM.measurable_Y hϱm hz hu' T
  have hNm : ∀ k, Measurable fun ω ↦ Learning.pullCount (Bandits.ArrayModel.action alg) k T
      (u₀ (U ω), simReward T U Y ϱ z u' ω) := fun k ↦
    (Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action alg) k T).comp
      ((hu₀.comp hM.measurable_U).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ hZm j k))
  have hYm : ∀ k (t : Ω → ℝ≥0), Measurable t → Measurable fun ω ↦ Y ω k (t ω) := fun k t ht ↦
    continuous_eval.measurable.comp (((measurable_pi_apply k).comp hM.measurable_Y).prodMk ht)
  have hDkm : ∀ k, Measurable fun ω ↦
      ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T| := fun k ↦
    Measurable.iSup fun n ↦ ((((hϱm k n).untopD 0).coe_nnreal_real.sub_const _).abs)
  have hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (Fintype.card α * H ^ 2)) := by
    rw [lintegral_sq_exp_gaussian_eq hM h]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    calc ∑ k, h k ^ 2 ≤ ∑ _k : α, H ^ 2 := Finset.sum_le_sum fun k _ ↦
          sq_le_sq' (abs_le.1 (hh k)).1 (abs_le.1 (hh k)).2
      _ = Fintype.card α * H ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDd : ∫⁻ ω, ENNReal.ofReal ((∑ k, ⨆ n : Fin (T + 1),
      |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card α * r') ^ 2) := by
    have := lintegral_sq_sum_mul_sub_le (P := P) (fun k ↦ (hDkm k).aemeasurable)
      zero_le_one hr' (h := fun _ ↦ 1) (fun _ ↦ by simp) (c := fun _ ↦ 0) (c₀ := 0)
      (fun _ ↦ by simp) hD
    simpa only [one_mul, sub_zero, add_zero] using this
  have hMH : ∀ k, (⨆ i, h i) - h k ≤ 2 * H := fun k ↦ by
    have h1 := abs_le.1 (abs_iSup_le hh)
    have h2 := abs_le.1 (hh k)
    linarith
  have hsum1 : ∀ ω, ∑ k, (Learning.pullCount (Bandits.ArrayModel.action alg) k T
      (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T = 1 :=
    fun ω ↦ sum_pullCount_div_eq_one alg hT _
  have key := abs_toReal_lintegral_sub_le (P := P) (a := a)
    (b := fun ω ↦ ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2))
    (φ := fun ω ↦ ∑ k, ((⨆ i, h i) - h k) * ((Learning.pullCount
      (Bandits.ArrayModel.action alg) k T (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T))
    (ψ := fun ω ↦ max (loss α h (simRun T alg k₀ U Y ϱ z u₀ u' ω)) 0)
    (D := fun ω ↦ ∑ k, ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|)
    (lam := lam) (C' := Real.exp (Fintype.card α * H ^ 2))
    (d := Fintype.card α * r') ham.aemeasurable
    (Finset.measurable_sum _ fun k _ ↦
      ((hYm k _ measurable_const).const_mul _).sub_const _).aemeasurable
    (Finset.measurable_sum _ fun k _ ↦
      ((measurable_from_top.comp (hNm k)).div_const _).const_mul _).aemeasurable
    (((measurable_loss h).comp_aemeasurable hsimm).max aemeasurable_const)
    (Finset.measurable_sum _ fun k _ ↦ hDkm k).aemeasurable hH hlam
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_iSup_nonneg h k) (by positivity))
    (fun ω ↦ (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hMH k)
      (by positivity)).trans_eq (by rw [← Finset.mul_sum, hsum1 ω, mul_one]))
    (fun ω ↦ le_max_right _ 0)
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦
      le_ciSup_of_le (Finite.bddAbove_range _) 0 (abs_nonneg _))
    ((hF.and hτ).mono fun ω hω ↦ abs_sum_pullCount_sub_loss_le hT alg k₀ U Y ϱ _ u₀ _ ω
      (fun k ↦ hϱ0 k ω) (fun k j ↦ hϱ_mono k j ω) hω.1 hω.2 hh)
    hab hA (hB.trans (ENNReal.ofReal_le_ofReal hCH)) hB hDd
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card α * r')] at key
  have hright : risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) *
        max (loss α h (simRun T alg k₀ U Y ϱ z u₀ u' ω)) 0) ∂P := by
    rw [hrisk h]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.exp_sum]
    exact ofReal_mul_max_zero (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
  rw [sum_toReal_lintegral_div_eq ham (lintegral_ofReal_exp_ne_top hA) hNm
    (fun k ω ↦ Learning.pullCount_le _ _ _) fun k ↦ sub_iSup_nonneg h k, hright]
  exact key

end Core

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Minkowski's inequality for the three terms of Step 6** of the proof of
[INC-P001, Proposition `prop:lowtilt`]: if `‖X₁_k‖_{L²} ≤ r₁`, `‖X₂_k‖_{L²} ≤ r₂` and
`|X₃_k| ≤ r₃` for the `K` terms, then `‖∑_k (X₁_k + X₂_k + X₃_k)‖_{L²} ≤ K (r₁ + r₂ + r₃)`, on a
probability space. -/
lemma lintegral_sq_sum_add_add_le [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {X₁ X₂ X₃ : ι → Ω → ℝ} (h₁ : ∀ k, AEMeasurable (X₁ k) P) (h₂ : ∀ k, AEMeasurable (X₂ k) P)
    (h₃ : ∀ k, AEMeasurable (X₃ k) P) {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hr₃ : 0 ≤ r₃)
    (hX₁ : ∀ k, ∫⁻ ω, ENNReal.ofReal (X₁ k ω ^ 2) ∂P ≤ ENNReal.ofReal (r₁ ^ 2))
    (hX₂ : ∀ k, ∫⁻ ω, ENNReal.ofReal (X₂ k ω ^ 2) ∂P ≤ ENNReal.ofReal (r₂ ^ 2))
    (hX₃ : ∀ k ω, |X₃ k ω| ≤ r₃) :
    ∫⁻ ω, ENNReal.ofReal ((∑ k, (X₁ k ω + X₂ k ω + X₃ k ω)) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι * (r₁ + r₂ + r₃)) ^ 2) := by
  have hL2 : ∀ (X : Ω → ℝ) (r : ℝ), AEMeasurable X P → 0 ≤ r →
      ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (r ^ 2) →
      eLpNorm X 2 P ≤ ENNReal.ofReal r := fun X r hX hr h2 ↦ by
    rw [lintegral_ofReal_sq_eq hX.aestronglyMeasurable, ENNReal.ofReal_pow hr] at h2
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2
  have hterm : ∀ k, eLpNorm (fun ω ↦ X₁ k ω + X₂ k ω + X₃ k ω) 2 P ≤
      ENNReal.ofReal (r₁ + r₂ + r₃) := by
    intro k
    have e : (fun ω ↦ X₁ k ω + X₂ k ω + X₃ k ω) = X₁ k + X₂ k + X₃ k := rfl
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add (eLpNorm_add_le one_le_two) le_rfl).trans ?_
    have h3 : eLpNorm (X₃ k) 2 P ≤ ENNReal.ofReal r₃ := by
      refine (eLpNorm_le_of_ae_bound (C := r₃) (h₃ k).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs]; exact hX₃ k ω
      · simp
    rw [ENNReal.ofReal_add (by positivity) hr₃, ENNReal.ofReal_add hr₁ hr₂]
    exact add_le_add (add_le_add (hL2 _ _ (h₁ k) hr₁ (hX₁ k)) (hL2 _ _ (h₂ k) hr₂ (hX₂ k))) h3
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ k, (X₁ k ω + X₂ k ω + X₃ k ω)) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦
      ((h₁ k).add (h₂ k)).add (h₃ k)).aestronglyMeasurable
  have hsum : eLpNorm (fun ω ↦ ∑ k, (X₁ k ω + X₂ k ω + X₃ k ω)) 2 P ≤
      ENNReal.ofReal (Fintype.card ι * (r₁ + r₂ + r₃)) := by
    have e : (fun ω ↦ ∑ k, (X₁ k ω + X₂ k ω + X₃ k ω)) =
        ∑ k, fun ω ↦ X₁ k ω + X₂ k ω + X₃ k ω := by
      funext ω
      simp
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [lintegral_ofReal_sq_eq hmeas, ENNReal.ofReal_pow (by positivity)]
  gcongr

/-- **The empirical mean of i.i.d. variables of mean `1`, on `ν₀^{⊗T}`** (the second bullet of
Step 6 of the proof of [INC-P001, Proposition `prop:lowtilt`], `‖Q_k - 1‖_{L²} ≤ (m₄/T)^{1/2}`):
`E[(T⁻¹ ∑_{j < T} D(y_j) - 1)²] ≤ E[D²]/T` when `E[D] = 1`. It is `integral_sq_mean_sub_one_le`
for `D_j(x) = D(x_j)` under `ν₀^{⊗ℕ}` (Mathlib's `iIndepFun_infinitePi`), read on the first `T`
coordinates. -/
lemma integral_sq_mean_sub_one_le_pi (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] {D : ℝ → ℝ}
    (hD : Measurable D) (hD2 : MemLp D 2 ν₀) (hDmean : ∫ x, D x ∂ν₀ = 1) {T : ℕ}
    (hT : 0 < T) :
    ∫ y, ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1) ^ 2 ∂(Measure.pi fun _ : Fin T ↦ ν₀) ≤
      (∫ x, D x ^ 2 ∂ν₀) / T := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν₀
  set f : (ℕ → ℝ) → Fin T → ℝ := fun x j ↦ x j with hf
  have hfm : Measurable f := by fun_prop
  -- the first `T` coordinates of `ν₀^{⊗ℕ}` have the law `ν₀^{⊗T}`
  have hmap : μ.map f = Measure.pi fun _ : Fin T ↦ ν₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    classical
    have hpre : f ⁻¹' univ.pi s =
        (↑(Finset.range T) : Set ℕ).pi fun n ↦ if h : n < T then s ⟨n, h⟩ else univ := by
      ext x
      simp +contextual [hf, Fin.forall_iff]
    rw [Measure.map_apply hfm (.univ_pi hs), hpre, Measure.infinitePi_pi _ fun n _ ↦ by
      split_ifs
      exacts [hs _, .univ], Finset.prod_range]
    simp
  have hX : ∀ j : ℕ, MeasurePreserving (fun x : ℕ → ℝ ↦ x j) μ ν₀ := fun j ↦
    measurePreserving_eval_infinitePi _ j
  have hcomp : ∀ (j : ℕ) (F : ℝ → ℝ), Measurable F → ∫ x, F (x j) ∂μ = ∫ y, F y ∂ν₀ :=
    fun j F hF ↦ by
      rw [← (hX j).map_eq, integral_map (hX j).measurable.aemeasurable hF.aestronglyMeasurable]
  have hDj : ∀ j, Measurable fun x : ℕ → ℝ ↦ D (x j) := fun j ↦ hD.comp (measurable_pi_apply j)
  have hv := integral_sq_mean_sub_one_le (P := μ) (D := fun j x ↦ D (x j)) hDj
    (iIndepFun_infinitePi fun _ ↦ hD)
    (fun j ↦ ⟨(hDj j).aemeasurable, (hDj 0).aemeasurable, by
      change μ.map (D ∘ fun x ↦ x j) = μ.map (D ∘ fun x ↦ x 0)
      rw [← Measure.map_map hD (measurable_pi_apply j),
        ← Measure.map_map hD (measurable_pi_apply 0), (hX j).map_eq, (hX 0).map_eq]⟩)
    (hD2.comp_measurePreserving (hX 0)) (by rwa [hcomp 0 D hD]) hT
  rw [hcomp 0 (fun y ↦ D y ^ 2) (hD.pow_const 2)] at hv
  have hF : Measurable fun y : Fin T → ℝ ↦ ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1) ^ 2 :=
    (((Finset.measurable_sum _ fun j _ ↦ hD.comp (measurable_pi_apply j)).const_mul _).sub_const
      _).pow_const 2
  have e : ∀ x : ℕ → ℝ, ∑ j : Fin T, D (x j) = ∑ j ∈ Finset.range T, D (x j) := fun x ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ D (x j)) T
  rw [← hmap, integral_map hfm.aemeasurable hF.aestronglyMeasurable]
  simpa only [hf, e] using hv

end Moments

section Stack

open scoped unitInterval

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν₀ : Measure ℝ} {g : ℝ → ℝ}

/-- **The second moment of the likelihood ratio on the stack** (Step 6 of the proof of
[INC-P001, Proposition `prop:lowtilt`]): if the rows of `Z` have the law `U^{⊗ℕ} ⊗ ⨂_k ν₀^{⊗T}`,
then `E_P[L_h²] ≤ e^{K H²}` for `L_h = ∏_k ∏_{j < T} (1 + δ_k g(Z_{j,k}))`,
`δ_k = h_k/√(I T)`, `|h_k| ≤ H` (`prod_integral_one_add_sq_pow_le`, read on the stack through
`lintegral_stack_eq_arrayMeasure`). -/
lemma lintegral_sq_prod_stack_le [MeasurableSpace α] [IsProbabilityMeasure ν₀] (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) {T : ℕ} (hT : 0 < T)
    (hI0 : 0 < ∫ x, g x ^ 2 ∂ν₀) {h : α → ℝ} {H : ℝ} (hh : ∀ k, |h k| ≤ H)
    (U : Ω → ℝ) (u₀ : ℝ → ℕ → I) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀)) :
    ∫⁻ ω, ENNReal.ofReal ((∏ a, ∏ j : Fin T,
        (1 + h a / Real.sqrt ((∫ y, g y ^ 2 ∂ν₀) * T) * g (Z ω j a))) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (Fintype.card α * H ^ 2)) := by
  set Ig := ∫ y, g y ^ 2 ∂ν₀
  set e : α → ℝ → ℝ := fun a x ↦ 1 + h a / Real.sqrt (Ig * T) * g x with he
  have hem : ∀ a, Measurable (e a) := fun a ↦ by fun_prop
  set G : (ℕ → I) × (α → Fin T → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((∏ a, ∏ j : Fin T, e a (x.2 a j)) ^ 2) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _
    fun a _ ↦ Finset.measurable_prod _ fun j _ ↦ (hem a).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_snd))).pow_const 2)
  have hsq : ∀ ω : Bandits.ArrayModel.ProbSpace α ℝ, (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2 =
      ∏ a, ∏ j : Fin T, e a (ω.2 j a) ^ 2 := fun ω ↦ by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ ↦ (Finset.prod_pow _ _ _).symm
  have hint1 : ∀ a, 0 < ∫ x, e a x ^ 2 ∂ν₀ := fun a ↦ by
    simp only [he]
    rw [integral_one_add_mul_sq hg hgb hg0]
    positivity
  have hint : Integrable (fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦
      (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2)
      (Bandits.ArrayModel.arrayMeasure (Kernel.const α ν₀)) := by
    refine Integrable.of_integral_ne_zero ?_
    simp_rw [hsq]
    rw [integral_prod_rows_arrayMeasure _ T (g := fun a x ↦ e a x ^ 2)
      fun a ↦ (hem a).pow_const 2]
    exact Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (hint1 a).ne'
  calc ∫⁻ ω, ENNReal.ofReal ((∏ a, ∏ j : Fin T, e a (Z ω j a)) ^ 2) ∂P
      = ∫⁻ ω, G (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P := rfl
    _ = ∫⁻ ω, G (ω.1, fun a (j : Fin T) ↦ ω.2 j a)
          ∂(Bandits.ArrayModel.arrayMeasure (Kernel.const α ν₀)) :=
        lintegral_stack_eq_arrayMeasure _ T U u₀ Z hm (by simpa using hlaw) hGm
    _ = ENNReal.ofReal (∫ ω, (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2
          ∂(Bandits.ArrayModel.arrayMeasure (Kernel.const α ν₀))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [hsq]
        rw [integral_prod_rows_arrayMeasure _ T (g := fun a x ↦ e a x ^ 2)
          fun a ↦ (hem a).pow_const 2]
        exact prod_integral_one_add_sq_pow_le hg hgb hg0 hT hI0 hh

/-- **The empirical second moment of the scores on the stack** (Step 6 of the proof of
[INC-P001, Proposition `prop:lowtilt`], second bullet): if the rows of `Z` have the law
`U^{⊗ℕ} ⊗ ⨂_k ν₀^{⊗T}` and `D` is bounded with `∫ D dν₀ = 1`, then for `|c| ≤ c'`,
`‖c (T⁻¹ ∑_{j < T} D(Z_{j,k}) - 1)‖_{L²}² ≤ (c' (E D²/T)^{1/2})²` (with `D = ḡ²`,
`E D² = m₄`). -/
lemma lintegral_sq_mean_stack_le [IsProbabilityMeasure ν₀] {D : ℝ → ℝ} (hD : Measurable D)
    {B : ℝ} (hDb : ∀ x, |D x| ≤ B) (hDmean : ∫ x, D x ∂ν₀ = 1) {T : ℕ} (hT : 0 < T)
    (U : Ω → ℝ) (u₀ : ℝ → ℕ → I) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
    (k : α) {c c' : ℝ} (hc : |c| ≤ c') :
    ∫⁻ ω, ENNReal.ofReal ((c * ((T : ℝ)⁻¹ * ∑ j : Fin T, D (Z ω j k) - 1)) ^ 2) ∂P ≤
      ENNReal.ofReal ((c' * Real.sqrt ((∫ x, D x ^ 2 ∂ν₀) / T)) ^ 2) := by
  set F : (Fin T → ℝ) → ℝ := fun y ↦ (c * ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1)) ^ 2 with hF
  have hFm : Measurable F := by
    simp only [hF]
    exact ((Finset.measurable_sum _ fun j _ ↦ hD.comp (measurable_pi_apply j)).const_mul _
      |>.sub_const _ |>.const_mul _).pow_const 2
  have hmp := (measurePreserving_eval (fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀) k).comp
    (measurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
      (ν := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
  have hc' : 0 ≤ c' := (abs_nonneg c).trans hc
  have hD2 : MemLp D 2 ν₀ := MemLp.of_bound hD.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hDb x)
  have hFb : Integrable F (Measure.pi fun _ : Fin T ↦ ν₀) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable ((|c| * (B + 1)) ^ 2)
      (ae_of_all _ fun y ↦ ?_)
    have hB : 0 ≤ B := (abs_nonneg _).trans (hDb 0)
    have hmean : |(T : ℝ)⁻¹ * ∑ j : Fin T, D (y j)| ≤ B := by
      rw [abs_mul, abs_of_pos (inv_pos.2 (Nat.cast_pos.2 hT))]
      calc (T : ℝ)⁻¹ * |∑ j : Fin T, D (y j)| ≤ (T : ℝ)⁻¹ * ∑ _j : Fin T, B := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hDb _)
        _ = B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hX : |(T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1| ≤ B + 1 :=
      (abs_sub _ _).trans (by rw [abs_one]; linarith)
    simp only [hF, Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hX (abs_nonneg c)
  calc ∫⁻ ω, ENNReal.ofReal ((c * ((T : ℝ)⁻¹ * ∑ j : Fin T, D (Z ω j k) - 1)) ^ 2) ∂P
      = ∫⁻ ω, (fun x : (ℕ → I) × (α → Fin T → ℝ) ↦ ENNReal.ofReal (F (x.2 k)))
          (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P := rfl
    _ = ∫⁻ x, ENNReal.ofReal (F (x.2 k)) ∂((Measure.infinitePi fun _ : ℕ ↦
          (volume : Measure I)).prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀)) := by
        have hGm : Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦ ENNReal.ofReal (F (x.2 k)) :=
          ENNReal.measurable_ofReal.comp (hFm.comp ((measurable_pi_apply k).comp measurable_snd))
        rw [← hlaw, lintegral_map hGm hm]
    _ = ∫⁻ y, ENNReal.ofReal (F y) ∂(Measure.pi fun _ : Fin T ↦ ν₀) :=
        hmp.lintegral_comp (f := fun y ↦ ENNReal.ofReal (F y))
          (ENNReal.measurable_ofReal.comp hFm)
    _ = ENNReal.ofReal (∫ y, F y ∂(Measure.pi fun _ : Fin T ↦ ν₀)) :=
        (ofReal_integral_eq_lintegral_ofReal hFb (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hv := integral_sq_mean_sub_one_le_pi ν₀ hD hD2 hDmean hT
        simp only [hF, mul_pow]
        rw [integral_const_mul, Real.sq_sqrt (by
          have := integral_nonneg (μ := ν₀) fun x ↦ sq_nonneg (D x)
          positivity)]
        have hcc : c ^ 2 ≤ c' ^ 2 := by
          rw [← sq_abs c]
          exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        have h0 : 0 ≤ ∫ y, ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1) ^ 2
            ∂(Measure.pi fun _ : Fin T ↦ ν₀) := integral_nonneg fun _ ↦ sq_nonneg _
        calc c ^ 2 * ∫ y, ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1) ^ 2
              ∂(Measure.pi fun _ : Fin T ↦ ν₀)
            ≤ c' ^ 2 * ∫ y, ((T : ℝ)⁻¹ * ∑ j : Fin T, D (y j) - 1) ^ 2
              ∂(Measure.pi fun _ : Fin T ↦ ν₀) := by gcongr
          _ ≤ c' ^ 2 * ((∫ x, D x ^ 2 ∂ν₀) / T) := by gcongr

end Stack

/-- **The log-likelihood ratio** (Step 6 of the proof of [INC-P001, Proposition `prop:lowtilt`]):
if the scores of the `T` rewards `Z_j` of an arm are the increments of a walk `w` started at `0`,
`g(Z_j)/√I = √T (w_{j+1} - w_j)`, then with `u_j = δ g(Z_j)`, `δ = h/√(I T)`,
`∑_j log(1 + u_j) - (h y₁ - h²/2) = h (w_T - y₁) - (h²/2)(Q - 1) + ∑_j q(u_j)`, where
`Q = T⁻¹ ∑_j (g(Z_j)/√I)²` and `q(u) = log(1 + u) - (u - u²/2)`. -/
lemma sum_log_one_add_sub_eq {T : ℕ} (hT : 0 < T) {Iv : ℝ} (hI : 0 < Iv) (g : ℝ → ℝ)
    (Zs : Fin T → ℝ) (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hs : ∀ j : Fin T, g (Zs j) / Real.sqrt Iv = Real.sqrt T * (w (j + 1) - w j)) (h y₁ : ℝ) :
    ∑ j : Fin T, Real.log (1 + h / Real.sqrt (Iv * T) * g (Zs j)) - (h * y₁ - h ^ 2 / 2) =
      h * (w T - y₁) + -(h ^ 2 / 2 * ((T : ℝ)⁻¹ * ∑ j : Fin T, (g (Zs j) / Real.sqrt Iv) ^ 2 - 1)) +
        ∑ j : Fin T, (Real.log (1 + h / Real.sqrt (Iv * T) * g (Zs j)) -
          (h / Real.sqrt (Iv * T) * g (Zs j) - (h / Real.sqrt (Iv * T) * g (Zs j)) ^ 2 / 2)) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsT := Real.sqrt_pos.2 hT'
  have hsI := Real.sqrt_pos.2 hI
  have hu : ∀ j : Fin T, h / Real.sqrt (Iv * T) * g (Zs j) =
      h / Real.sqrt T * (g (Zs j) / Real.sqrt Iv) := fun j ↦ by
    rw [Real.sqrt_mul hI.le]
    field_simp
  have hsum1 : ∑ j : Fin T, g (Zs j) / Real.sqrt Iv = Real.sqrt T * w T := by
    simp_rw [hs]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ w (j + 1) - w j),
      Finset.sum_range_sub, hw0, sub_zero]
  have hsplit : ∑ j : Fin T, Real.log (1 + h / Real.sqrt (Iv * T) * g (Zs j)) =
      ∑ j : Fin T, (h / Real.sqrt Iv * (T : ℝ)⁻¹ * Real.sqrt T * g (Zs j)) -
        h ^ 2 / 2 * ((T : ℝ)⁻¹ * ∑ j : Fin T, (g (Zs j) / Real.sqrt Iv) ^ 2) +
        ∑ j : Fin T, (Real.log (1 + h / Real.sqrt (Iv * T) * g (Zs j)) -
          (h / Real.sqrt (Iv * T) * g (Zs j) - (h / Real.sqrt (Iv * T) * g (Zs j)) ^ 2 / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu j]
    have h1 : h / Real.sqrt Iv * (T : ℝ)⁻¹ * Real.sqrt T * g (Zs j) =
        h / Real.sqrt T * (g (Zs j) / Real.sqrt Iv) := by
      field_simp
      rw [Real.sq_sqrt hT'.le]
    have h2 : h ^ 2 / 2 * ((T : ℝ)⁻¹ * (g (Zs j) / Real.sqrt Iv) ^ 2) =
        (h / Real.sqrt T * (g (Zs j) / Real.sqrt Iv)) ^ 2 / 2 := by
      rw [mul_pow, div_pow h (Real.sqrt T), Real.sq_sqrt hT'.le]
      field_simp
    rw [h1, h2]
    ring
  have hlin : ∑ j : Fin T, (h / Real.sqrt Iv * (T : ℝ)⁻¹ * Real.sqrt T * g (Zs j)) =
      h * w T := by
    rw [← Finset.mul_sum]
    have : ∑ j : Fin T, g (Zs j) = Real.sqrt Iv * (Real.sqrt T * w T) := by
      rw [← hsum1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    rw [this]
    field_simp
    rw [Real.sq_sqrt hT'.le]
  rw [hsplit, hlin]
  ring

/-- **Step 6 of the proof of [INC-P001, Proposition `prop:lowtilt`]**: the `L²` bound
`‖log L_h - log M_h‖_{L²} ≤ λ'_T` on the embedded score stack, combining the Brownian time-change
error, the empirical second moment of `ḡ(Z_{j,k})`, and the Taylor remainder of `log(1 + u)` via
`lintegral_sq_sum_add_add_le`. -/
private lemma lintegral_sq_log_perturbation_sub_le {α : Type*} [Fintype α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hY : Measurable Y) (hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0)
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] {g : ℝ → ℝ} (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) {Iv G Gbar m₄ vbar H : ℝ}
    (hI : Iv = ∫ x, g x ^ 2 ∂ν₀) (hI0 : 0 < Iv) (hG : G = ⨆ x, |g x|)
    (hGbar : Gbar = G / Real.sqrt Iv)
    (hm₄ : m₄ = ∫ y, y ^ 4 ∂(ν₀.map fun x ↦ g x / Real.sqrt Iv))
    (hvbar0 : 0 ≤ vbar) (hH0 : 0 ≤ H) {T : ℕ} (hTpos : 0 < T)
    (hT : 4 * H ^ 2 * Gbar ^ 2 ≤ T)
    (u₀ : ℝ → ℕ → unitInterval) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (Z : Ω → ℕ → α → ℝ)
    (hϱ0 : ∀ k ω, ϱ k 0 ω = 0) (hϱm : ∀ k j, Measurable (ϱ k j))
    (hZm : ∀ j k, Measurable fun ω ↦ Z ω j k)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
    (hscore : ∀ᵐ ω ∂P, ∀ k (j : Fin T), g (Z ω j k) / Real.sqrt Iv =
      Real.sqrt T * (Y ω k (WithTop.untopD 0 (ϱ k (j + 1) ω)) -
        Y ω k (WithTop.untopD 0 (ϱ k j ω))))
    (h6 : ∀ k, ∫⁻ ω, ENNReal.ofReal ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.sqrt (vbar / T)))
    {h : α → ℝ} (hHk : ∀ k, |h k| ≤ H) :
    ∫⁻ ω, ENNReal.ofReal ((∑ k, ∑ j : Fin T,
        Real.log (1 + h k / Real.sqrt (Iv * T) * g (Z ω j k)) -
        ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card α * H * (vbar / T) ^ (1 / 4 : ℝ) +
        Fintype.card α * H ^ 2 / 2 * Real.sqrt (m₄ / T) +
        2 / 3 * (Fintype.card α * H ^ 3 * Gbar ^ 3) / Real.sqrt T) ^ 2) := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hTpos
  have hgbm : Measurable fun x ↦ g x / Real.sqrt Iv := hg.div_const _
  have hG0 : 0 ≤ G := hG ▸ (abs_nonneg _).trans (abs_le_iSup_abs hgb 0)
  have hGbar0 : 0 ≤ Gbar := hGbar ▸ div_nonneg hG0 (Real.sqrt_nonneg _)
  have hgb_le : ∀ x, |g x / Real.sqrt Iv| ≤ Gbar := fun x ↦ by
    rw [hGbar, abs_div, abs_of_pos (Real.sqrt_pos.2 hI0)]
    exact div_le_div_of_nonneg_right (hG ▸ abs_le_iSup_abs hgb x) (Real.sqrt_nonneg _)
  have hYm : ∀ k (t : Ω → ℝ≥0), Measurable t → Measurable fun ω ↦ Y ω k (t ω) := fun k t ht ↦
    continuous_eval.measurable.comp (((measurable_pi_apply k).comp hY).prodMk ht)
  let X₁ : α → Ω → ℝ := fun k ω ↦ h k * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1)
  let X₂ : α → Ω → ℝ := fun k ω ↦
    -(h k ^ 2 / 2 * ((T : ℝ)⁻¹ * ∑ j : Fin T, (g (Z ω j k) / Real.sqrt Iv) ^ 2 - 1))
  let X₃ : α → Ω → ℝ := fun k ω ↦ ∑ j : Fin T,
    (Real.log (1 + h k / Real.sqrt (Iv * T) * g (Z ω j k)) -
      (h k / Real.sqrt (Iv * T) * g (Z ω j k) -
        (h k / Real.sqrt (Iv * T) * g (Z ω j k)) ^ 2 / 2))
  have heq : ∀ᵐ ω ∂P, ENNReal.ofReal ((∑ k, ∑ j : Fin T,
        Real.log (1 + h k / Real.sqrt (Iv * T) * g (Z ω j k)) -
        ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) =
      ENNReal.ofReal ((∑ k, (X₁ k ω + X₂ k ω + X₃ k ω)) ^ 2) := by
    filter_upwards [hY0, hscore] with ω hY0ω hscω
    congr 2
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ sum_log_one_add_sub_eq hTpos hI0 g
      (fun j ↦ Z ω j k) (fun n ↦ Y ω k (WithTop.untopD 0 (ϱ k n ω)))
      (by simp [hϱ0 k ω, hY0ω k]) (fun j ↦ hscω k j) (h k) (Y ω k 1)
  rw [lintegral_congr_ae heq]
  have hX₁ : ∀ k, ∫⁻ ω, ENNReal.ofReal (X₁ k ω ^ 2) ∂P ≤
      ENNReal.ofReal ((H * (vbar / T) ^ (1 / 4 : ℝ)) ^ 2) := fun k ↦ by
    calc ∫⁻ ω, ENNReal.ofReal (X₁ k ω ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (H ^ 2) * ENNReal.ofReal
            ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg H)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [X₁, mul_pow]
          have hh2 : h k ^ 2 ≤ H ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hHk k) 2
          exact mul_le_mul_of_nonneg_right hh2 (sq_nonneg _)
      _ = ENNReal.ofReal (H ^ 2) * ∫⁻ ω, ENNReal.ofReal
            ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (H ^ 2) * ENNReal.ofReal (Real.sqrt (vbar / T)) := by
          gcongr; exact h6 k
      _ = ENNReal.ofReal ((H * (vbar / T) ^ (1 / 4 : ℝ)) ^ 2) := by
          have h14 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
          rw [← ENNReal.ofReal_mul (sq_nonneg H), mul_pow,
            ← Real.rpow_natCast ((vbar / T) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul (div_nonneg hvbar0 hT0.le), h14, Real.sqrt_eq_rpow]
  have hD2 : ∫ x, ((g x / Real.sqrt Iv) ^ 2) ^ 2 ∂ν₀ = m₄ := by
    rw [hm₄, integral_map hgbm.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← pow_mul])
  have hDmean : ∫ x, (g x / Real.sqrt Iv) ^ 2 ∂ν₀ = 1 := by
    simp only [div_pow, Real.sq_sqrt hI0.le, integral_div, ← hI, div_self hI0.ne']
  have hDb : ∀ x, |(g x / Real.sqrt Iv) ^ 2| ≤ Gbar ^ 2 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb_le x) 2
  have hX₂ : ∀ k, ∫⁻ ω, ENNReal.ofReal (X₂ k ω ^ 2) ∂P ≤
      ENNReal.ofReal ((H ^ 2 / 2 * Real.sqrt (m₄ / T)) ^ 2) := fun k ↦ by
    have hc : |h k ^ 2 / 2| ≤ H ^ 2 / 2 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHk k) 2
    have hstep := lintegral_sq_mean_stack_le (hgbm.pow_const 2) hDb hDmean hTpos U u₀ Z hm hlaw
      k hc
    rw [hD2] at hstep
    refine (lintegral_congr fun ω ↦ ?_).trans_le hstep
    simp only [X₂, neg_sq]
  have hX₃ : ∀ k ω, |X₃ k ω| ≤ 2 / 3 * (H ^ 3 * Gbar ^ 3) / Real.sqrt T := fun k ω ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      |Real.log (1 + h k / Real.sqrt (Iv * T) * g (Z ω j k)) -
        (h k / Real.sqrt (Iv * T) * g (Z ω j k) -
          (h k / Real.sqrt (Iv * T) * g (Z ω j k)) ^ 2 / 2)|)]
    simpa only [← hG, ← hGbar] using sum_abs_log_one_add_sub_le hgb hI0
      (by rwa [← hG, ← hGbar]) (hHk k) (fun j ↦ Z ω j k)
  have hm₁ : ∀ k, AEMeasurable (X₁ k) P := fun k ↦
    (((hYm k _ ((hϱm k T).untopD 0)).sub (hYm k _ measurable_const)).const_mul (h k)).aemeasurable
  have hm₂ : ∀ k, AEMeasurable (X₂ k) P := fun k ↦ by
    have hs : Measurable fun ω ↦ ∑ j : Fin T, (g (Z ω j k) / Real.sqrt Iv) ^ 2 :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((hg.comp (hZm j k)).div_const (Real.sqrt Iv)).pow_const 2
    exact (((hs.const_mul (T : ℝ)⁻¹).sub_const 1).const_mul (h k ^ 2 / 2)).neg.aemeasurable
  have hm₃ : ∀ k, AEMeasurable (X₃ k) P := fun k ↦ by
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).aemeasurable
    have hu : Measurable fun ω ↦ h k / Real.sqrt (Iv * T) * g (Z ω j k) :=
      (hg.comp (hZm j k)).const_mul (h k / Real.sqrt (Iv * T))
    exact (Real.measurable_log.comp (hu.const_add 1)).sub (hu.sub ((hu.pow_const 2).div_const 2))
  have hr₁ : 0 ≤ H * (vbar / T) ^ (1 / 4 : ℝ) :=
    mul_nonneg hH0 (Real.rpow_nonneg (div_nonneg hvbar0 hT0.le) _)
  have hr₂ : 0 ≤ H ^ 2 / 2 * Real.sqrt (m₄ / T) :=
    mul_nonneg (div_nonneg (sq_nonneg H) zero_le_two) (Real.sqrt_nonneg _)
  have hr₃ : 0 ≤ 2 / 3 * (H ^ 3 * Gbar ^ 3) / Real.sqrt T :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hH0 3) (pow_nonneg hGbar0 3)))
      (Real.sqrt_nonneg _)
  refine (lintegral_sq_sum_add_add_le (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) hm₁ hm₂ hm₃
    hr₁ hr₂ hr₃ hX₁ hX₂ hX₃).trans_eq ?_
  congr 2
  ring

/-- [INC-P001, Proposition `prop:lowtilt`] **Transfer for bounded perturbations.** For a law `ν₀`
with finite mean `μ₀`, a bounded Borel `g` with `∫ g dν₀ = 0`, `I = ∫ g² dν₀ > 0`, `G = sup |g|`,
`ṁ = ∫ (x - μ₀) g dν₀ > 0`, `c_g = ṁ/√I`, compact `S ⊆ ℝ^K` with `H = max_{h ∈ S} |h|_∞ > 0`
and every integer `T ≥ 4 H² Ḡ²`, `(1 + t g) ν₀` is a probability for `|t| ≤ 1/G`, every
`T`-round policy `π` has a limit policy `Q̃` (independent of `h`) with
`|R_T(π, ν^{g,T,h})/(c_g √T) - r(Q̃, h)| ≤ ε'_T` for `h ∈ S`, and
`c_g ≤ (∫ (x - μ₀)² dν₀)^{1/2}`.

Proof: the first and last claims are `isProbabilityMeasure_withDensity_one_add` and
`ofReal_div_sqrt_le`. For the transfer bound, on a strong model (`exists_isStrongModel`), Step 1
embeds the standardized score `ḡ = g/√I` and draws each reward given its score
(`exists_embedded_stack_score`); Step 2 gives `Q̃ = simLaw …` (`simulated_isLimitPolicy`); Step 3
(`integral_regret_eq_sum_gap_mul_lintegral_stack`, with `dν^g_t/dν₀ = 1 + t g` almost surely) and
Step 4 (`gap_perturbation`) write `R_T/(c_g √T) = ∑_k (max_i h_i - h_k) E_P[L_h N_k(T)]/T`;
Step 6 bounds `‖log L_h - log M_h‖_{L²} ≤ λ'_T` (`lintegral_sq_log_perturbation_sub_le`) and
`E_P[L_h²] ≤ e^{K H²}` (`lintegral_sq_prod_stack_le`); Step 7 (`abs_sum_lintegral_sub_risk_le_of`)
concludes. -/
theorem transfer_perturbation
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ν₀ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν₀]
    (hν₀ : MeasureTheory.Integrable id ν₀) (μ₀ : ℝ) (hμ₀ : μ₀ = ∫ x, x ∂ν₀)
    (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0)
    (I : ℝ) (hI : I = ∫ x, g x ^ 2 ∂ν₀) (hI0 : 0 < I)
    (G : ℝ) (hG : G = ⨆ x, |g x|)
    (mdot : ℝ) (hmdot : mdot = ∫ x, (x - μ₀) * g x ∂ν₀) (hmdot0 : 0 < mdot)
    (cg : ℝ) (hcg : cg = mdot / Real.sqrt I)
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (Gbar : ℝ) (hGbar : Gbar = G / Real.sqrt I)
    (m₄ vbar : ℝ) (hm₄ : m₄ = ∫ y, y ^ 4 ∂(ν₀.map fun x ↦ g x / Real.sqrt I))
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (lam ε : ℕ → ℝ)
    (hlam : ∀ T : ℕ, lam T =
      Fintype.card α * H * (vbar / T) ^ (1 / 4 : ℝ) +
      Fintype.card α * H ^ 2 / 2 * Real.sqrt (m₄ / T) +
      2 / 3 * (Fintype.card α * H ^ 3 * Gbar ^ 3) / Real.sqrt T)
    (hε : ∀ T : ℕ, ε T =
      4 * H * Real.exp (Fintype.card α * H ^ 2 / 2) * lam T +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T))
    (ν : ℕ → (α → ℝ) → ProbabilityTheory.Kernel α ℝ)
    (hν : ∀ (T : ℕ) (h : α → ℝ), ν T h = ProbabilityTheory.Kernel.ofFunOfCountable
      fun k ↦ ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + h k / Real.sqrt (I * T) * g x)) :
    (∀ t : ℝ, |t| ≤ 1 / G → MeasureTheory.IsProbabilityMeasure
      (ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x))) ∧
    (∀ T : ℕ, 4 * H ^ 2 * Gbar ^ 2 ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
          ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (cg * Real.sqrt T)) ≤
            Incognita.StochasticBandits.LimitGame.risk α Q h + ENNReal.ofReal (ε T) ∧
          Incognita.StochasticBandits.LimitGame.risk α Q h ≤
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (cg * Real.sqrt T)) + ENNReal.ofReal (ε T)) ∧
    ENNReal.ofReal cg ≤ (∫⁻ x, ENNReal.ofReal ((x - μ₀) ^ 2) ∂ν₀) ^ (1 / 2 : ℝ) := by
  refine ⟨fun t ht ↦ isProbabilityMeasure_withDensity_one_add hg hgb hg0 (hG ▸ ht), ?_, ?_⟩
  · have hG0 : 0 ≤ G := hG ▸ (abs_nonneg _).trans (abs_le_iSup_abs hgb 0)
    have hGpos : 0 < G := by
      rcases hG0.eq_or_lt with h0 | hpos
      · exfalso
        have hg0' : ∀ x, g x = 0 := fun x ↦ abs_nonpos_iff.1
          (by linarith [hG ▸ abs_le_iSup_abs hgb x])
        simp [hg0'] at hI
        linarith
      · exact hpos
    have hGbar0 : 0 < Gbar := hGbar ▸ div_pos hGpos (Real.sqrt_pos.2 hI0)
    set gb : ℝ → ℝ := fun x ↦ g x / Real.sqrt I with hgb_def
    have hgbm : Measurable gb := hg.div_const _
    have hgb_le : ∀ x, |gb x| ≤ Gbar := fun x ↦ by
      simp only [hgb_def, hGbar, abs_div, abs_of_pos (Real.sqrt_pos.2 hI0)]
      exact div_le_div_of_nonneg_right (hG ▸ abs_le_iSup_abs hgb x) (Real.sqrt_nonneg _)
    have h1 : ∫ y, y ∂(ν₀.map gb) = 0 := by
      rw [integral_map hgbm.aemeasurable (by fun_prop)]
      simp only [hgb_def, integral_div, hg0, zero_div]
    have h2 : ∫ y, y ^ 2 ∂(ν₀.map gb) = 1 := by
      rw [integral_map hgbm.aemeasurable (by fun_prop)]
      simp only [hgb_def, div_pow, Real.sq_sqrt hI0.le, integral_div, ← hI, div_self hI0.ne']
    have h4 : Integrable (fun y ↦ y ^ 4) (ν₀.map gb) := by
      rw [integrable_map_measure (by fun_prop) hgbm.aemeasurable]
      refine Integrable.of_bound (hgbm.pow_const 4).aestronglyMeasurable (Gbar ^ 4)
        (ae_of_all _ fun x ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb_le x) 4
    have hm₄0 : 0 ≤ m₄ := hm₄ ▸ integral_nonneg fun y ↦ by positivity
    have hvbar0 : 0 ≤ vbar := hvbar ▸ mul_nonneg (by positivity) hm₄0
    have hcg0 : 0 < cg := hcg ▸ div_pos hmdot0 (Real.sqrt_pos.2 hI0)
    obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
    obtain ⟨k₀⟩ := (inferInstance : Nonempty α)
    intro T hT alg
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
    have hTpos : 0 < T := by exact_mod_cast hT0
    have hT1 : 1 ≤ T := hTpos
    -- Step 1: embedded score stack; Step 2: simulated limit policy `Q̃`
    obtain ⟨u₀, ϱ, z, u', hu₀, hz, hu', hϱ0, hϱmono, hϱst, hϱfin, hlaw, hscore, h5, h6⟩ :=
      exists_embedded_stack_score hM ν₀ hgbm h1 h2 h4 vbar (by rw [hvbar, hm₄]) T hT1
    obtain ⟨hQ, -⟩ := simulated_isLimitPolicy P U Y hM T hT1 alg k₀ ϱ hϱ0
      (fun k j _ ω ↦ hϱmono k j ω) (fun k j _ ↦ hϱst k j) (fun k j _ ↦ hϱfin k j) z hz u₀ hu₀
      u' hu'
    refine ⟨_, hQ, fun h hh _ ↦ ?_⟩
    have hHk : ∀ k, |h k| ≤ H := fun k ↦ hH ▸ abs_apply_le_sSup_norm hS hh k
    set Z := simReward T U Y ϱ z u' with hZ_def
    set δ : α → ℝ := fun k ↦ h k / Real.sqrt (I * T) with hδ_def
    have hδ_half : ∀ k x, |δ k * g x| ≤ 1 / 2 := fun k x ↦
      abs_div_sqrt_mul_le_half hgb hI0 hT0.le (by rwa [← hG, ← hGbar]) (hHk k) x
    have hpos : ∀ k x, 0 < 1 + δ k * g x := fun k x ↦ by linarith [(abs_le.1 (hδ_half k x)).1]
    have hnonneg : ∀ k x, 0 ≤ 1 + δ k * g x := fun k x ↦ (hpos k x).le
    have hνk : ∀ k, ν T h k = ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + δ k * g x) := fun k ↦ by
      rw [hν]; rfl
    have hϱm : ∀ k j, Measurable (ϱ k j) := fun k j ↦ (hϱst k j).measurable'
    have hZm : ∀ j k, Measurable fun ω ↦ Z ω j k :=
      measurable_simReward hM.measurable_U hM.measurable_Y hϱm hz hu' T
    have hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) :=
      (hu₀.comp hM.measurable_U).prodMk (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun j ↦
        hZm j a)
    -- Step 3 & Step 4: log-likelihood `a`, RN derivative on the stack, exact regret identity
    set a := fun ω ↦ ∑ k, ∑ j : Fin T, Real.log (1 + δ k * g (Z ω j k)) with ha_def
    have ham : Measurable a := Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦
      Real.measurable_log.comp (measurable_const.add ((hg.comp (hZm j k)).const_mul _))
    have hexp_a : ∀ ω, Real.exp (a ω) = ∏ k, ∏ j : Fin T, (1 + δ k * g (Z ω j k)) := fun ω ↦ by
      simp only [ha_def, Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦
        Real.exp_log (hpos k _)
    have hae_rn : ∀ᵐ x ∂ν₀, ∀ k, (ν T h k).rnDeriv ν₀ x = ENNReal.ofReal (1 + δ k * g x) :=
      ae_all_iff.2 fun k ↦ by
        rw [hνk k]
        exact Measure.rnDeriv_withDensity ν₀ (by fun_prop)
    have hae_prod : ∀ᵐ ω ∂P, ∏ k, ∏ j : Fin T, (ν T h k).rnDeriv ((Kernel.const α ν₀) k)
        (Z ω j k) = ENNReal.ofReal (Real.exp (a ω)) := by
      filter_upwards [ae_forall_stack U u₀ Z hm ν₀ hlaw hae_rn] with ω hω
      simp only [Kernel.const_apply]
      simp_rw [hω, hexp_a]
      rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦ Finset.prod_nonneg fun j _ ↦ hnonneg k _]
      exact Finset.prod_congr rfl fun k _ ↦
        (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hnonneg k _).symm
    have hreg := integral_regret_eq_sum_gap_mul_lintegral_stack alg (ν T h) (Kernel.const α ν₀)
      (fun k ↦ by rw [Kernel.const_apply, hνk]; exact withDensity_absolutelyContinuous ν₀ _) T
      U u₀ Z hm (by simpa using hlaw)
    have hgap : ∀ k, Bandits.gap (ν T h) k = cg * ((⨆ j, h j) - h k) / Real.sqrt T := fun k ↦ by
      rw [hν T h, hcg, hmdot, hμ₀, hI]
      exact gap_perturbation hν₀ hg hgb hg0 (hI ▸ hI0)
        (by rw [← hμ₀, ← hmdot]; exact hmdot0.le) hT0
        (fun k x ↦ by rw [← hI]; exact hnonneg k x) k
    have hreg_div : (∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
          (cg * Real.sqrt T) =
        (∑ k, ((⨆ i, h i) - h k) * (∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) *
          (Learning.pullCount (Bandits.ArrayModel.action alg) k T (u₀ (U ω), Z ω) : ℝ≥0∞)
            ∂P).toReal) / T := by
      rw [hreg]
      have hN : ∀ k, ∫⁻ ω, (∏ a, ∏ j : Fin T, (ν T h a).rnDeriv ((Kernel.const α ν₀) a)
          (Z ω j a)) * (Learning.pullCount (Bandits.ArrayModel.action alg) k T
            (u₀ (U ω), Z ω) : ℝ≥0∞) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) *
            (Learning.pullCount (Bandits.ArrayModel.action alg) k T (u₀ (U ω), Z ω) : ℝ≥0∞) ∂P :=
        fun k ↦ lintegral_congr_ae (hae_prod.mono fun ω hω ↦ by dsimp only; rw [hω])
      simp_rw [hgap, hN]
      have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp
      rw [Real.sq_sqrt hT0.le]
      ring
    -- Step 6: `E[L_h²] ≤ e^{K H²}` and `‖log L_h - log M_h‖_{L²} ≤ lam T`
    have hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤
        ENNReal.ofReal (Real.exp (Fintype.card α * H ^ 2)) := by
      simp_rw [hexp_a]
      simpa only [← hI] using lintegral_sq_prod_stack_le hg hgb hg0 hTpos (hI ▸ hI0) hHk U u₀ Z hm
        hlaw
    have hPr := hM.isProbabilityMeasure
    have hab : ∫⁻ ω, ENNReal.ofReal ((a ω - ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
        ENNReal.ofReal (lam T ^ 2) := by
      rw [hlam T]
      exact lintegral_sq_log_perturbation_sub_le hM.measurable_Y
        (ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero) hg hgb hI hI0 hG hGbar hm₄
        hvbar0 hH0.le hTpos hT u₀ ϱ Z hϱ0 hϱm hZm hm hlaw hscore h6 hHk
    -- Step 7: conclude
    have hstep7 : |(∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
          (cg * Real.sqrt T) -
        (risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h).toReal| ≤ ε T := by
      rw [hreg_div]
      refine (abs_sum_lintegral_sub_risk_le_of hM hT1 alg k₀ ϱ hϱ0 hϱmono hϱst hϱfin z hz u₀ hu₀
        u' hu' (r' := 2 * Real.sqrt (vbar / T)) hH0.le hHk (by rw [hlam T]; positivity)
        (by positivity)
        (fun k ↦ (h5 k).trans_eq (by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hvbar0 hT0.le)]
          ring_nf))
        a ham hab hA le_rfl).trans_eq ?_
      rw [← Real.exp_half, hε T]
      ring
    have hr_le : risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h ≤ ENNReal.ofReal (2 * H) := by
      refine (risk_le_spread hQ h).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := abs_le.1 (abs_iSup_le hHk)
      have h2 : -H ≤ ⨅ k, h k := le_ciInf fun k ↦ neg_le_of_abs_le (hHk k)
      linarith
    have hrtop : risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_le
    have hε0 : 0 ≤ ε T := (abs_nonneg _).trans hstep7
    rw [abs_le] at hstep7
    have hrr : risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h =
        ENNReal.ofReal (risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h).toReal :=
      (ENNReal.ofReal_toReal hrtop).symm
    exact ⟨by rw [hrr, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε0]
              exact ENNReal.ofReal_le_ofReal (by linarith),
           by rw [hrr]
              exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le⟩
  · rw [hcg, hmdot, hI]
    exact ofReal_div_sqrt_le hν₀ μ₀ hg hgb (hI ▸ hI0)

end Incognita.P001
