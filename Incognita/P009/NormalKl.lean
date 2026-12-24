/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Process.Lorden
public import Incognita.P009.Explosion
public import Incognita.P009.FrozenReduction
public import Incognita.P009.Ghosts
public import Incognita.P009.GlrIndex
public import Incognita.P009.RobbinsMixture
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import LMLExplore.Probability.Moments.MGF.Dominated
public import Mathlib.Basic.Real.ENatENNReal

/-! # P009, `lem:normal-kl`: the normal cost of a sub-optimal arm with the restricted index

* `normal_kl_passage` [INC-P009, Lemma `lem:normal-kl`(a)]:
  `I(θ_a, w) (E τ_a(w) - 1) ≤ ℓ + 2 r`;
* `normal_kl_returns` [INC-P009, Lemma `lem:normal-kl`(b)]: `I(θ_a, w) E G_a(w) ≤ ℓ + 6 r`.

As in the paper, the index at the count `n` is below `w` once the log-likelihood ratio `Y_n` of
`θ_a` against `w` is above `ℓ` (`glrIndex_lt_of_lt_llr`). `Y` is a random walk of mean `I(θ_a, w)`,
with the second moment at most `I² + 2 r I` (`llr_step_moments`) and `P(Y_n < 0) ≤ e^{-n x}`,
`x = v₋ (w - θ_a)² / 8` (`integral_exp_llr_step_le` and Chernoff's bound). Lorden's inequality
(`Incognita.mul_sum_measureReal_walk_le_le`) bounds the mean of its first passage above `ℓ`. For
(b), the paper's strong Markov property at that passage is replaced by the comparison of the visits
of `(-∞, ℓ]` with the passage (`Incognita.sum_measureReal_walk_le_le`), with the same constant. -/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.P009

section Walk

open InformationTheory Real

open ProbabilityTheory (cgf mgf_nonneg integrableExpSet HasLaw IdentDistrib iIndepFun
  variance_eq_integral)

variable {𝔪 : Measure ℝ} {a₁ a₂ θa w vm vp : ℝ}

/-- [INC-P009, proof of Lemma `lem:normal-kl`, Step 1] The restricted index at the count `n` is
below `w` when the log-likelihood ratio of `θ_a` against `w` on the first `n` samples is above
`ℓ`. -/
lemma glrIndex_lt_of_lt_llr (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ)
    (h : ℓ < ∑ i ∈ Finset.range n, ((θa - w) * x i + (cgf id 𝔪 w - cgf id 𝔪 θa))) :
    Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n ((∑ i ∈ Finset.range n, x i) / n) < w := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [glrIndex_lt_iff hA hℓ n _ ⟨hθa.1.trans_lt hθw, hw.2⟩]
  refine h.trans_le (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (le_glrSup hA _ hw ⟨hθa.1, hθw.le⟩) hn'.le))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- [INC-P009, proof of Lemma `lem:normal-kl`, Setting] The log-likelihood ratio of one sample of
law `P_{θ_a}` has a second moment, the mean `I = I(θ_a, w)` and the second moment
`(w - θ_a)² ψ''(θ_a) + I²`, at most `I² + 2 (v₊ / v₋) I`. -/
lemma llr_step_moments [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vp)
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) :
    let φ : ℝ → ℝ := fun x ↦ (θa - w) * x + (cgf id 𝔪 w - cgf id 𝔪 θa)
    let I := (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal
    MemLp φ 2 (𝔪.expFamily id θa) ∧ ∫ x, φ x ∂(𝔪.expFamily id θa) = I ∧
      ∫ x, φ x ^ 2 ∂(𝔪.expFamily id θa) ≤ I ^ 2 + 2 * (vp / vm) * I := by
  intro φ I
  have hθI := hA hθa
  have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) (interior_subset hθI)
  have h2 : MemLp (fun x : ℝ ↦ x) 2 (𝔪.expFamily id θa) := Measure.memLp_expFamily hθI 2
  have hφ : MemLp φ 2 (𝔪.expFamily id θa) := (h2.const_mul (θa - w)).add (memLp_const _)
  set m := deriv (cgf id 𝔪) θa with hm
  have hmean : ∫ x, x ∂(𝔪.expFamily id θa) = m := Measure.integral_expFamily hθI
  have hI : I = cgf id 𝔪 w - cgf id 𝔪 θa - m * (w - θa) :=
    Measure.toReal_klDiv_expFamily hθI (interior_subset (hA hw))
  have hi := h2.integrable one_le_two
  have hEφ : ∫ x, φ x ∂(𝔪.expFamily id θa) = I := by
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hmean, hI]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  refine ⟨hφ, hEφ, ?_⟩
  have hvar : ∫ x, (x - m) ^ 2 ∂(𝔪.expFamily id θa) = iteratedDeriv 2 (cgf id 𝔪) θa := by
    rw [← Measure.variance_expFamily hθI, variance_eq_integral aemeasurable_id]
    simp only [id, hmean]
  have hsq : Integrable (fun x ↦ (x - m) ^ 2) (𝔪.expFamily id θa) :=
    (h2.sub (memLp_const m)).integrable_sq
  have hE2 : ∫ x, φ x ^ 2 ∂(𝔪.expFamily id θa) =
      (w - θa) ^ 2 * iteratedDeriv 2 (cgf id 𝔪) θa + I ^ 2 := by
    have h1 : ∀ x, φ x ^ 2 = ((w - θa) ^ 2 * (x - m) ^ 2 + 2 * I * φ x) - I ^ 2 := fun x ↦ by
      simp only [φ, hI]; ring
    simp_rw [h1]
    rw [integral_sub (f := fun x ↦ (w - θa) ^ 2 * (x - m) ^ 2 + 2 * I * φ x)
      ((hsq.const_mul _).add ((hφ.integrable one_le_two).const_mul _))
      (integrable_const _), integral_add (hsq.const_mul _)
      ((hφ.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hvar, hEφ]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hθa.1.trans hθa.2) hA hvm hvp
  have hI0 : vm * (w - θa) ^ 2 / 2 ≤ I := (hquad θa hθa w hw).1
  have hv := (iteratedDeriv_two_cgf_mem_Icc hA hvm hvp hθa).2
  have hvp0 : 0 ≤ vp := hv0.le.trans ((iteratedDeriv_two_cgf_mem_Icc hA hvm hvp hθa).1.trans hv)
  rw [hE2]
  have h1 : (w - θa) ^ 2 * vp = 2 * (vp / vm) * (vm * (w - θa) ^ 2 / 2) := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg (w - θa))
  have h3 := mul_le_mul_of_nonneg_left hI0 (by positivity : 0 ≤ 2 * (vp / vm))
  linarith

/-- [INC-P009, proof of Lemma `lem:normal-kl`, Step 2] The log-likelihood ratio `ξ` of one sample of
law `P_{θ_a}` satisfies `E e^{-ξ/2} ≤ e^{-v₋ (w - θ_a)² / 8}`: the exponent is the mean of the two
divergences from the midpoint of `θ_a` and `w`. -/
lemma integral_exp_llr_step_le [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) :
    let φ : ℝ → ℝ := fun x ↦ (θa - w) * x + (cgf id 𝔪 w - cgf id 𝔪 θa)
    Integrable (fun x ↦ exp (-(1 / 2) * φ x)) (𝔪.expFamily id θa) ∧
      ∫ x, exp (-(1 / 2) * φ x) ∂(𝔪.expFamily id θa) ≤ exp (-(vm * (w - θa) ^ 2 / 8)) := by
  intro φ
  set ψ := cgf id 𝔪
  have hmid : (θa + w) / 2 ∈ Set.Icc a₁ a₂ := ⟨by linarith [hθa.1, hw.1], by linarith [hθa.2, hw.2]⟩
  obtain ⟨hi, he⟩ := integral_exp_mul_expFamily 𝔪 (interior_subset (hA hθa))
    (interior_subset (hA hmid))
  have hexp : ∀ x, exp (-(1 / 2) * φ x) =
      exp (-((ψ w - ψ θa) / 2)) * exp (((θa + w) / 2 - θa) * x) := fun x ↦ by
    rw [← exp_add]; congr 1; simp only [φ]; ring
  simp_rw [hexp]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, ← exp_add]
  obtain ⟨-, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hθa.1.trans hθa.2) hA hvm rfl
  have h1 := (hquad _ hmid θa hθa).1
  have h2 := (hquad _ hmid w hw).1
  rw [Measure.toReal_klDiv_expFamily (hA hmid) (interior_subset (hA hθa))] at h1
  rw [Measure.toReal_klDiv_expFamily (hA hmid) (interior_subset (hA hw))] at h2
  refine exp_le_exp.2 ?_
  change -((ψ w - ψ θa) / 2) + (ψ ((θa + w) / 2) - ψ θa) ≤ _
  nlinarith

/-- **Chernoff's bound** for a walk with i.i.d. steps of law `μ`: `P(S_n < 0) ≤ q^n` if
`∫ e^{-x/2} dμ ≤ q` (the case `t = -1/2`, `a = 0` of
`ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_mul_mgf_pow`). -/
private lemma measureReal_walk_neg_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hi : Integrable (fun x ↦ exp (-(1 / 2) * x)) μ) (hq : ∫ x, exp (-(1 / 2) * x) ∂μ ≤ q) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | ∑ i ∈ Finset.range n, x i < 0} ≤ q ^ n := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id
  have hid : ∀ i : ℕ, IdentDistrib (fun x : ℕ → ℝ ↦ x i) id (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
      rw [Measure.infinitePi_map_eval, Measure.map_id]⟩
  have h := hind.measureReal_sum_le_le_exp_mul_mgf_pow (s := Finset.range n) (Λ := Set.univ)
    (t := -(1 / 2)) (fun i _ ↦ (hid i).mgfDominatedOn) 0 (Set.mem_univ _) (by norm_num) hi
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ le_of_lt hx)).trans (h.trans ?_)
  rw [mul_zero, exp_zero, one_mul, Finset.card_range]
  exact pow_le_pow_left₀ mgf_nonneg hq n

/-- [INC-P009, proof of Lemma `lem:normal-kl`, Steps 3 and 4] For the walk `Y` of the
log-likelihood ratios of `θ_a` against `w` under `P_{θ_a}`, with `I = I(θ_a, w)` and
`r = v₊ / v₋`: `∑_{k < n} P(Y_j ≤ ℓ for all j ≤ k) ≤ (ℓ + 2 r) / I + 1` and
`∑_{k < n} P(Y_k ≤ ℓ) ≤ (ℓ + 6 r) / I + 1`. -/
lemma llr_walk_passage_visits [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vp)
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θa) ℙ) (hXind : iIndepFun X ℙ) (n : ℕ) :
    let Y : ℕ → Ω → ℝ := fun k ω ↦
      ∑ i ∈ Finset.range k, ((θa - w) * X i ω + (cgf id 𝔪 w - cgf id 𝔪 θa))
    let I := (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal
    ∑ k ∈ Finset.range n, ℙ.real {ω | ∀ j ≤ k, Y j ω ≤ ℓ} ≤ (ℓ + 2 * (vp / vm)) / I + 1 ∧
      ∑ k ∈ Finset.range n, ℙ.real {ω | Y k ω ≤ ℓ} ≤ (ℓ + 6 * (vp / vm)) / I + 1 := by
  intro Y I
  obtain ⟨hφ2, hφ1, hφsq⟩ := llr_step_moments h𝔪 hA hvm hvp hθa hw
  set φ : ℝ → ℝ := fun x ↦ (θa - w) * x + (cgf id 𝔪 w - cgf id 𝔪 θa)
  have hφm : Measurable φ := by fun_prop
  have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) (interior_subset (hA hθa))
  set μ := (𝔪.expFamily id θa).map φ with hμ
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
  have hξ : ∀ i, HasLaw (fun ω ↦ φ (X i ω)) μ ℙ := fun i ↦
    ⟨hφm.comp_aemeasurable (hX i).aemeasurable, by
      rw [hμ, ← (hX i).map_eq, AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable
        (hX i).aemeasurable]; rfl⟩
  have hlaw : HasLaw (fun ω i ↦ φ (X i ω)) (Measure.infinitePi fun _ : ℕ ↦ μ) ℙ :=
    (hXind.comp (fun _ ↦ φ) fun _ ↦ hφm).hasLaw_infinitePi hξ
      (aemeasurable_pi_iff.2 fun i ↦ (hξ i).aemeasurable)
  have hm2 : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hφm.aemeasurable).2 hφ2
  have hmean : ∫ x, x ∂μ = I :=
    (integral_map hφm.aemeasurable aestronglyMeasurable_id).trans hφ1
  have hsq : ∫ x, max x 0 ^ 2 ∂μ ≤ I ^ 2 + 2 * (vp / vm) * I := by
    rw [integral_map hφm.aemeasurable (by fun_prop)]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) hφ2.integrable_sq
      (ae_of_all _ fun x ↦ ?_)) hφsq
    rcases le_total (φ x) 0 with h | h <;> simp [h, sq_nonneg]
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hθa.1.trans hθa.2) hA hvm hvp
  have hd : 0 < w - θa := sub_pos.2 hθw
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) (hquad θa hθa w hw).1
  have hIle : I ≤ vp * (w - θa) ^ 2 / 2 := (hquad θa hθa w hw).2
  -- the first passage: Lorden's inequality
  have hpass : ∑ k ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ ℓ} ≤ (ℓ + 2 * (vp / vm)) / I + 1 := by
    have h := mul_sum_measureReal_walk_le_le hm2 (hmean ▸ hI0) n hℓ
    rw [hmean] at h
    have h1 : (∫ x, max x 0 ^ 2 ∂μ) / I ≤ I + 2 * (vp / vm) := by
      rw [div_le_iff₀ hI0]; linarith
    rw [div_add_one hI0.ne', le_div_iff₀' hI0]
    linarith
  have hE : ∀ k, ℙ.real {ω | Y k ω ≤ ℓ} = (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∑ i ∈ Finset.range k, x i ≤ ℓ} := fun k ↦
    hlaw.measureReal_eq (p := fun x ↦ ∑ i ∈ Finset.range k, x i ≤ ℓ)
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hE' : ∀ k, ℙ.real {ω | ∀ j ≤ k, Y j ω ≤ ℓ} = (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ ℓ} := fun k ↦
    hlaw.measureReal_eq (p := fun x ↦ ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ ℓ) (by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (by fun_prop) (by fun_prop))
  rw [Finset.sum_congr rfl fun k _ ↦ hE k, Finset.sum_congr rfl fun k _ ↦ hE' k]
  refine ⟨hpass, ?_⟩
  -- the returns: Chernoff's bound and a geometric series
  set x := vm * (w - θa) ^ 2 / 8 with hx
  have hx0 : 0 < x := by positivity
  have hret : ∀ N, ∑ k ∈ Finset.range N, (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∑ i ∈ Finset.range (k + 1), x i < 0} ≤ 4 * (vp / vm) / I := by
    intro N
    have h1 : ∀ k, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∑ i ∈ Finset.range (k + 1), x i < 0} ≤ exp (-x) * exp (-x) ^ k := fun k ↦ by
      rw [← pow_succ']
      obtain ⟨hi, hle⟩ := integral_exp_llr_step_le h𝔪 hA hvm hθa hw
      exact measureReal_walk_neg_le ((integrable_map_measure (by fun_prop) hφm.aemeasurable).2 hi)
        ((integral_map hφm.aemeasurable (by fun_prop)).trans_le hle) (k + 1)
    refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
    rw [← Finset.mul_sum]
    have h2 : 0 < 1 - exp (-x) := by simpa using hx0
    have h3 : ∑ k ∈ Finset.range N, exp (-x) ^ k ≤ 1 / (1 - exp (-x)) := by
      rw [le_div_iff₀' h2, mul_neg_geom_sum]
      linarith [pow_nonneg (exp_pos (-x)).le N]
    have h4 : exp (-x) * (1 / (1 - exp (-x))) ≤ 1 / x := by
      rw [mul_one_div, div_le_div_iff₀ h2 hx0]
      have h5 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
      nlinarith [add_one_le_exp x, exp_pos (-x)]
    refine (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans (h4.trans ?_)
    rw [div_le_div_iff₀ hx0 hI0]
    have h6 : 4 * (vp / vm) * x = vp * (w - θa) ^ 2 / 2 := by rw [hx]; field_simp; ring
    linarith
  refine (sum_measureReal_walk_le_le hret n hℓ).trans ((add_le_add_left hpass _).trans
    (le_of_eq ?_))
  ring

/-- [INC-P009, proof of Lemma `lem:normal-kl`, Step 4] The mean number of the counts `n ≥ 1` with
`Y_n ≤ ℓ` is at most `(ℓ + 6 r) / I`: `llr_walk_passage_visits` without the count `0`. -/
lemma tsum_measure_llr_walk_le [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vp)
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θa) ℙ) (hXind : iIndepFun X ℙ) :
    ∑' n : ℕ, ℙ {ω | ∑ i ∈ Finset.range (n + 1),
        ((θa - w) * X i ω + (cgf id 𝔪 w - cgf id 𝔪 θa)) ≤ ℓ} ≤
      ENNReal.ofReal ((ℓ + 6 * (vp / vm)) /
        (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [Finset.sum_congr rfl fun n _ ↦ (ofReal_measureReal (measure_ne_top ℙ _)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (llr_walk_passage_visits h𝔪 hA hvm hvp hθa hw hθw hℓ hX hXind (N + 1)).2
  rw [Finset.sum_range_succ'] at h
  simp only [Finset.range_zero, Finset.sum_empty, hℓ, Set.ofPred_true, probReal_univ] at h
  exact le_of_add_le_add_right h

end Walk

/-- [INC-P009, Lemma `lem:normal-kl`(a)] Let `𝒜 = [a₁, a₂]` be compact, `θ_a < w` in `𝒜`, `ℓ > 0`,
and let arm `a`, of parameter `θ_a`, have the frozen index `I_a(n) = U^ℓ_{a,n}` (the restricted
index of its first `n` samples), and `τ_a(w) = min {n ≥ 1 : I_a(n) < w}` (`min ∅ = ∞`). Then
`I(θ_a, w) (E τ_a(w) - 1) ≤ ℓ + 2 r`, where `r = v₊ / v₋`, `v₋ = min_𝒜 ψ''`, `v₊ = max_𝒜 ψ''`.

`τ_a(w)` is at most the first passage above `ℓ` of the walk of the log-likelihood ratios, whose
mean is the sum of its tails, bounded by `llr_walk_passage_visits`. `SigmaFinite 𝔪`, of the frozen
type, is not used. -/
@[nolint unusedArguments]
theorem normal_kl_passage (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {θa w : ℝ} (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θa) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let τ : Ω → ℕ∞ := fun ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n) < w})
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        (∫⁻ ω, (τ ω : ℝ≥0∞) ∂ℙ - 1) ≤
      ENNReal.ofReal (ℓ + 2 * (vmax / vmin)) := by
  intro ψ vmin vmax τ
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  set I := (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal
  have hd : 0 < w - θa := sub_pos.2 hθw
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) (hquad θa hθa w hw).1
  set Y : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ((θa - w) * X i ω + (ψ w - ψ θa))
  -- the first passage of the walk above `ℓ`
  let σ : Ω → ℕ∞ := fun ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧ -Y n ω < -ℓ})
  have hτσ : ∀ ω, τ ω ≤ σ ω := fun ω ↦ sInf_le_sInf (Set.image_mono fun n hn ↦
    ⟨hn.1, glrIndex_lt_of_lt_llr hA hθa hw hθw hℓ.le hn.1 (fun i ↦ X i ω) (neg_lt_neg_iff.1 hn.2)⟩)
  have hσ : AEMeasurable σ ℙ :=
    ((measurable_pi_apply (-ℓ)).comp measurable_passage_returns.fst).comp_aemeasurable
      (AEMeasurable.of_eval (f := fun ω n ↦ -Y n ω) fun n ↦ (Finset.aemeasurable_fun_sum _ fun i _ ↦
        ((hX i).aemeasurable.const_mul _).add_const _).neg)
  have hE := lintegral_toENNReal_le_add_tsum_measure_compl hσ
    (E := fun n ↦ {ω | ∃ j ≤ n, 1 ≤ j ∧ ℓ < Y j ω}) (T₀ := 0) fun n _ ω hω ↦ by
      obtain ⟨j, hjn, hj, hY⟩ := hω
      have h : σ ω ≤ j := sInf_le ⟨j, ⟨hj, neg_lt_neg hY⟩, rfl⟩
      exact h.trans (Nat.cast_le.2 hjn)
  have hterm : ∀ n : ℕ, ℙ {ω | ∃ j ≤ n + 0, 1 ≤ j ∧ ℓ < Y j ω}ᶜ =
      ENNReal.ofReal (ℙ.real {ω | ∀ j ≤ n, Y j ω ≤ ℓ}) := fun n ↦ by
    rw [ofReal_measureReal]
    congr 1
    ext ω
    simp only [add_zero, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
    refine ⟨fun h j hj ↦ ?_, fun h j hj _ ↦ h j hj⟩
    rcases j with _ | j
    · simpa [Y] using hℓ.le
    · exact h _ hj (by omega)
  simp_rw [hterm] at hE
  have hsum : ∑' n : ℕ, ENNReal.ofReal (ℙ.real {ω | ∀ j ≤ n, Y j ω ≤ ℓ}) ≤
      ENNReal.ofReal ((ℓ + 2 * (vmax / vmin)) / I + 1) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (llr_walk_passage_visits h𝔪 hA rfl rfl hθa hw hθw hℓ.le hX hXind N).1
  have hvp : 0 ≤ vmax := by
    have := iteratedDeriv_two_cgf_mem_Icc hA (vm := vmin) (vp := vmax) rfl rfl hθa
    exact hv0.le.trans (this.1.trans this.2)
  have h1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂ℙ - 1 ≤ ENNReal.ofReal ((ℓ + 2 * (vmax / vmin)) / I) := by
    rw [tsub_le_iff_right]
    refine (lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (hτσ ω)).trans (hE.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one] at hsum
    simpa using hsum
  refine (mul_le_mul_of_nonneg_left h1 zero_le).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hI0.le, mul_div_cancel₀ _ hI0.ne']

/-- [INC-P009, Lemma `lem:normal-kl`(b)] Let `𝒜 = [a₁, a₂]` be compact, `θ_a < w` in `𝒜`, `ℓ > 0`,
and let arm `a`, of parameter `θ_a`, have the frozen index `I_a(n) = U^ℓ_{a,n}` (the restricted
index of its first `n` samples), and `G_a(w) = #{n ≥ 1 : I_a(n) ≥ w}`. Then
`I(θ_a, w) E G_a(w) ≤ ℓ + 6 r`, where `r = v₊ / v₋`, `v₋ = min_𝒜 ψ''`, `v₊ = max_𝒜 ψ''`.

`G_a(w)` is at most the number of the counts `n ≥ 1` at which the walk of the log-likelihood ratios
is at most `ℓ`, whose mean is bounded by `llr_walk_passage_visits`. `SigmaFinite 𝔪`, of the frozen
type, is not used. -/
@[nolint unusedArguments]
theorem normal_kl_returns (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {θa w : ℝ} (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θa) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let G : Ω → ℕ∞ := fun ω ↦ {n : ℕ | 1 ≤ n ∧
      w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n)}.encard
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (ℓ + 6 * (vmax / vmin)) := by
  intro ψ vmin vmax G
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  set I := (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal
  have hd : 0 < w - θa := sub_pos.2 hθw
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) (hquad θa hθa w hw).1
  set Y : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ((θa - w) * X i ω + (ψ w - ψ θa))
  -- the counts at which the index is at least `w` are visits of `(-∞, ℓ]` by the walk
  have hG : ∀ ω, (G ω : ℝ≥0∞) ≤ ∑' n : ℕ, {ω | Y (n + 1) ω ≤ ℓ}.indicator (fun _ ↦ 1) ω := by
    intro ω
    have h1 : {n : ℕ | 1 ≤ n ∧ w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n)} ⊆ Nat.succ '' {n : ℕ | Y (n + 1) ω ≤ ℓ} := by
      rintro n ⟨hn, hwn⟩
      refine ⟨n - 1, ?_, by simp only [Nat.succ_eq_add_one]; omega⟩
      simp only [Set.mem_ofPred_eq, Nat.sub_add_cancel hn]
      by_contra! h
      exact (glrIndex_lt_of_lt_llr hA hθa hw hθw hℓ.le hn (fun i ↦ X i ω) h).not_ge hwn
    have h2 := (Set.encard_le_encard h1).trans_eq (Nat.succ_injective.encard_image _)
    refine (ENat.toENNReal_le.2 h2).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_indicator_one]
    exact tsum_congr fun n ↦ by simp only [Set.indicator, Set.mem_ofPred_eq]
  have hYm : ∀ n, NullMeasurableSet {ω | Y (n + 1) ω ≤ ℓ} ℙ := fun n ↦
    nullMeasurableSet_le (Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hX i).aemeasurable.const_mul _).add_const _) aemeasurable_const
  have h1 : ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤ ENNReal.ofReal ((ℓ + 6 * (vmax / vmin)) / I) := by
    refine (lintegral_mono hG).trans ?_
    rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hYm n)]
    simp_rw [lintegral_indicator_const₀ (hYm _), one_mul]
    exact tsum_measure_llr_walk_le h𝔪 hA rfl rfl hθa hw hθw hℓ.le hX hXind
  refine (mul_le_mul_of_nonneg_left h1 zero_le).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hI0.le, mul_div_cancel₀ _ hI0.ne']

end Incognita.P009
