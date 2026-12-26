/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferPerturbation
public import Incognita.P001.VarianceEstimate
public import Incognita.P016.CeilingFormula
public import Incognita.P016.ExchangeRateSource
public import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio

/-! # P016, prop:price (i): the price of a rate, for every learner

Proof of `Incognita.Statements.P016.price_every_learner` [INC-P016, Proposition `prop:price`(i)],
following the paper.

* `exists_tilt`, `exists_mix_smul_le` (Step 1): the source law of the critical arm is multiplied by
  the density `1 + θ (y - m(ν'_a))` and its target law is mixed with `δ_1`.
* `infinitePi_lt_sum_neg_log_le`, `measure_lt_priorLogRatio_le` (Step 2): Chebyshev's inequality for
  the log-likelihood ratio of the source data.
* `one_le_add_exp_mul_priorGame` (Steps 3 and 4 at one horizon): the change of measure
  `change_of_measure` when the log-likelihood ratio of the arm is bounded.
* `mul_exp_neg_le_integral_sub`: the resulting lower bound on the number of errors.
* `exists_alternative_of_le`: the alternative and its errors at one horizon, for a gap `η`.

The density must be nonnegative on the whole line, so `y` is clipped to `[0, 1]` in it
(`max 0 (min y 1) - m`), which changes nothing on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P016

/-! ### Step 1: the alternative -/

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 1] **The source law.** For a law `P` on
`[0, 1]` there is a bounded centred `g`, equal to `y - m(P)` on `[0, 1]`, such that for
`θ ∈ [0, 1/2]` the density `1 + θ g` gives a law on `[0, 1]` of mean `m(P) + θ Var(P)`. -/
lemma exists_tilt {P : Measure ℝ} (hP : P ∈ unitLaws) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, |g y| ≤ 1) ∧ ∫ y, g y ∂P = 0 ∧
      ∫ y, g y ^ 2 ∂P = Var[id; P] ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        (P.withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y)) ∈ unitLaws ∧
        (P.withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y))[id] = P[id] + θ * Var[id; P] := by
  have hP1 := hP.1
  have hm := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP
  have hid := BatchedBandits.integrable_id_of_mem_unitLaws hP
  obtain ⟨m, hmP⟩ : ∃ m : ℝ, m = P[id] := ⟨_, rfl⟩
  rw [← hmP] at hm
  have hg : Measurable fun y : ℝ ↦ max 0 (min y 1) - m := by fun_prop
  have hg1 (y : ℝ) : |max 0 (min y 1) - m| ≤ 1 := by
    have h0 : 0 ≤ max 0 (min y 1) := le_max_left _ _
    have h1 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hae : (fun y : ℝ ↦ max 0 (min y 1) - m) =ᵐ[P] fun y ↦ y - m := by
    filter_upwards [hP.2] with y hy
    rw [min_eq_left hy.2, max_eq_right hy.1]
  have hg0 : ∫ y, (max 0 (min y 1) - m) ∂P = 0 := by
    rw [integral_congr_ae hae, integral_sub (f := fun y ↦ y) hid (integrable_const m)]
    simp [hmP]
  have hvar : Var[id; P] = ∫ y, (y - m) ^ 2 ∂P := by
    rw [variance_eq_integral aemeasurable_id, hmP]
    rfl
  refine ⟨_, hg, hg1, hg0, ?_, fun θ hθ0 hθ ↦ ?_⟩
  · rw [hvar]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]
  have hpos (y : ℝ) : 0 ≤ 1 + θ * (max 0 (min y 1) - m) := by
    nlinarith [(abs_le.1 (hg1 y)).1]
  refine ⟨⟨P001.isProbabilityMeasure_withDensity_one_add_of_nonneg hg ⟨1, hg1⟩ hg0 hpos,
    (withDensity_absolutelyContinuous _ _).ae_le hP.2⟩, ?_⟩
  refine (P001.integral_id_withDensity_one_add hid hg ⟨1, hg1⟩ hg0 hpos).trans ?_
  have hmP' : ∫ y, y ∂P = m := hmP.symm
  rw [hvar, hmP', ← hmP]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hy, sq]

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 1] **The target law.** A law `P` on
`[0, 1]` can be mixed with `δ_1` to have any mean `b ∈ [m(P), 1]`; the mixture is at least
`c P` when `c (1 - m(P)) ≤ 1 - b`. -/
lemma exists_mix_smul_le {P : Measure ℝ} (hP : P ∈ unitLaws) {b c : ℝ} (hP1 : P[id] < 1)
    (hb : P[id] ≤ b) (hb1 : b ≤ 1) (hc : c * (1 - P[id]) ≤ 1 - b) :
    ∃ Q ∈ unitLaws, Q[id] = b ∧ c.toNNReal • P ≤ Q := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = P[id] := ⟨_, rfl⟩
  rw [← hp] at hP1 hb hc
  have h1 : 0 < 1 - p := by linarith
  have hs1 : (b - p) / (1 - p) ≤ 1 := (div_le_one h1).2 (by linarith)
  obtain ⟨hQ, hQm⟩ := BatchedBandits.mix_mem_unitLaws hP
    (BatchedBandits.dirac_mem_unitLaws (x := 1) ⟨zero_le_one, le_rfl⟩)
    (div_nonneg (sub_nonneg.2 hb) h1.le) hs1
  refine ⟨_, hQ, ?_, ?_⟩
  · rw [hQm, ← hp, integral_dirac]
    simp only [id]
    field_simp
    ring
  · refine le_trans ?_ (Measure.le_add_right le_rfl)
    have hle : c ≤ 1 - (b - p) / (1 - p) := by
      rw [one_sub_div h1.ne', le_div_iff₀ h1]
      linarith
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    gcongr
    exact ENNReal.ofReal_le_ofReal hle

/-! ### Step 2: the source term -/

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 2] For `n` i.i.d. draws, a centred `g`
with `|g| ≤ 1` and `∫ g² = V`, and `θ ∈ [0, 1/2]`, the sum of the `-log (1 + θ g)` exceeds
`n (θ² V / 2 + θ³)` by `b` with probability at most `4 n θ² V / b²`. -/
lemma infinitePi_lt_sum_neg_log_le {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) (hg0 : ∫ y, g y ∂P = 0) {V : ℝ}
    (hV : ∫ y, g y ^ 2 ∂P = V) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : 0 < b) :
    (Measure.infinitePi fun _ : ℕ ↦ P) {x | n * (θ ^ 2 / 2 * V + θ ^ 3) + b <
        ∑ i ∈ Finset.range n, -Real.log (1 + θ * g (x i))} ≤
      ENNReal.ofReal (4 * n * θ ^ 2 * V / b ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun y ↦ -Real.log (1 + θ * g y) := ⟨_, rfl⟩
  have hWm : Measurable W := hW ▸ (by fun_prop)
  have hu (y : ℝ) : |θ * g y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hθ0]
    nlinarith [hg1 y, abs_nonneg (g y)]
  have hrem (y : ℝ) := abs_le.1 (P001.abs_log_one_add_sub_le (hu y))
  -- pointwise bounds
  have hW1 (y : ℝ) : W y ≤ -θ * g y + θ ^ 2 / 2 * g y ^ 2 + θ ^ 3 := by
    have h3 : |θ * g y| ^ 3 ≤ θ ^ 3 := by
      rw [abs_mul, abs_of_nonneg hθ0, mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (hg1 y))
    rw [hW]
    nlinarith [(hrem y).1, pow_nonneg hθ0 3]
  have hW2 (y : ℝ) : |W y| ≤ 2 * |θ * g y| := by
    have h0 := abs_nonneg (θ * g y)
    have h1 := le_abs_self (θ * g y)
    have h2 := neg_abs_le (θ * g y)
    have h3 : (θ * g y) ^ 2 = |θ * g y| ^ 2 := (sq_abs _).symm
    have h4 : |θ * g y| ^ 2 ≤ 1 / 2 * |θ * g y| := by nlinarith [hu y]
    have h5 : |θ * g y| ^ 3 ≤ 1 / 4 * |θ * g y| := by nlinarith [hu y, sq_nonneg |θ * g y|]
    rw [hW, abs_neg, abs_le]
    constructor <;> nlinarith [(hrem y).1, (hrem y).2, sq_nonneg |θ * g y|]
  have hgi : Integrable g P := .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hg1)
  have hg2i : Integrable (fun y ↦ g y ^ 2) P :=
    .of_bound (hg.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hg1 y))
  have hWL : MemLp W 2 P := .of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]
    linarith [hW2 y, hu y])
  have hmean : ∫ y, W y ∂P ≤ θ ^ 2 / 2 * V + θ ^ 3 := by
    have h1 := (hgi.const_mul (-θ)).add (hg2i.const_mul (θ ^ 2 / 2))
    refine (integral_mono (hWL.integrable one_le_two) (h1.add (integrable_const (θ ^ 3)))
      hW1).trans_eq ?_
    rw [integral_add' h1 (integrable_const _),
      integral_add' (hgi.const_mul (-θ)) (hg2i.const_mul (θ ^ 2 / 2)), integral_const_mul,
      integral_const_mul, hg0, hV]
    simp
  have hvar : variance W P ≤ 4 * θ ^ 2 * V := by
    refine (variance_le_expectation_sq hWm.aestronglyMeasurable).trans ?_
    rw [← hV, ← integral_const_mul]
    refine integral_mono hWL.integrable_sq (hg2i.const_mul _) fun y ↦ ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hW2 y) 2
    rw [sq_abs, mul_pow, sq_abs] at h
    simp only [Pi.pow_apply]
    linarith
  -- Chebyshev's inequality for the mean of the `W (x i)`
  have hmp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i
  have hind : iIndepFun (fun (i : Fin n) (x : ℕ → ℝ) ↦ W (x i))
      (Measure.infinitePi fun _ : ℕ ↦ P) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ ↦ W) fun _ ↦ hWm).precomp
      Fin.val_injective
  have hcheb := P001.measure_le_abs_mean_sub_le (P := Measure.infinitePi fun _ : ℕ ↦ P) hn
    (U := fun i x ↦ W (x i)) (fun i ↦ hWL.comp_measurePreserving (hmp i)) hind
    (m := ∫ y, W y ∂P) (V := 4 * θ ^ 2 * V) (c := b / n)
    (fun i ↦ (hmp i).hasLaw.integral_comp hWm.aestronglyMeasurable)
    (fun i ↦ ((hmp i).variance_fun_comp hWm.aemeasurable).trans_le hvar) (by positivity)
  refine (measure_mono fun x hx ↦ ?_).trans (hcheb.trans_eq ?_)
  · have hx' : n * (θ ^ 2 / 2 * V + θ ^ 3) + b < ∑ i ∈ Finset.range n, W (x i) := by
      rw [hW]
      exact hx
    rw [Finset.sum_range] at hx'
    rw [Set.mem_ofPred_eq]
    refine le_trans ?_ (le_abs_self _)
    rw [one_div, inv_mul_eq_div, le_sub_iff_add_le, div_add' _ _ _ hn0.ne']
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hmean hn0.le]
  · congr 1
    field_simp

/-- The log-likelihood ratio of a law against its product with the density `1 + θ g > 0`. -/
lemma ae_llr_withDensity_one_add {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) {θ : ℝ} (hpos : ∀ y, 0 < 1 + θ * g y)
    [SigmaFinite (P.withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y))] :
    P ≪ P.withDensity (fun y ↦ ENNReal.ofReal (1 + θ * g y)) ∧
      ∀ᵐ y ∂P, llr P (P.withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y)) y =
        -Real.log (1 + θ * g y) := by
  have hm : AEMeasurable (fun y ↦ ENNReal.ofReal (1 + θ * g y)) P := by fun_prop
  have hac := withDensity_absolutelyContinuous' hm
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (hpos y)).ne')
  refine ⟨hac, ?_⟩
  filter_upwards [llr_withDensity_ae_eq hm hac, llr_self P] with y h1 h2
  rw [h1, h2, ENNReal.toReal_ofReal (hpos y).le, Pi.zero_apply, zero_sub]

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 2] **The source term.** If the source laws
differ only at `a`, by the density `1 + θ g`, and the sizes are constant, then the log-likelihood
ratio of the source data exceeds `n_a (θ² V / 2 + θ³)` by `b` with probability at most
`4 n_a θ² V / b²`. -/
lemma measure_lt_priorLogRatio_le {ι : Type*} [Finite ι] [MeasurableSpace ι] {ν' νt' : Kernel ι ℝ}
    [IsMarkovKernel ν'] [IsMarkovKernel νt'] {a : ι} (hoff : ∀ k, k ≠ a → νt' k = ν' k) {g : ℝ → ℝ}
    (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) (hg0 : ∫ y, g y ∂(ν' a) = 0) {V : ℝ}
    (hV : ∫ y, g y ^ 2 ∂(ν' a) = V) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hνt' : νt' a = (ν' a).withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y)) {n : ι → ℕ}
    (hn : 1 ≤ n a) {b : ℝ} (hb : 0 < b) :
    sourceLaw ν' (constSize n) {z | ((n a * (θ ^ 2 / 2 * V + θ ^ 3) + b : ℝ) : EReal) <
        priorLogRatio (sourceLaw ν' (constSize n)) (sourceLaw νt' (constSize n)) z} ≤
      ENNReal.ofReal (4 * n a * θ ^ 2 * V / b ^ 2) := by
  classical
  have := Fintype.ofFinite ι
  have hpos (y : ℝ) : 0 < 1 + θ * g y := by
    nlinarith [(abs_le.1 (hg1 y)).1]
  have : SigmaFinite ((ν' a).withDensity fun y ↦ ENNReal.ofReal (1 + θ * g y)) := by
    rw [← hνt']
    infer_instance
  obtain ⟨hac, hllr⟩ := ae_llr_withDensity_one_add (P := ν' a) hg hpos
  rw [← hνt'] at hac hllr
  have hacs : ∀ j, ν' j ≪ νt' j := fun j ↦ by
    by_cases hj : j = a
    · rw [hj]
      exact hac
    · rw [hoff j hj]
  have hsize : IsSizeRule (constSize (α := ι) n) := isSizeRule_constSize n
  -- almost surely, `λ` is the sum over the stack of `a`
  have hval : ∀ᵐ ω ∂(sourceMeasure ν'), ∀ j i, llr (ν' j) (νt' j) (ω.2 j i) =
      if j = a then -Real.log (1 + θ * g (ω.2 j i)) else 0 := by
    refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun i ↦ ?_
    have hj : ∀ᵐ y ∂(ν' j), llr (ν' j) (νt' j) y =
        if j = a then -Real.log (1 + θ * g y) else 0 := by
      by_cases hj : j = a
      · subst hj
        simpa using hllr
      · rw [hoff j hj]
        filter_upwards [llr_self (ν' j)] with y hy
        rw [hy, ite_eq_right hj, Pi.zero_apply]
    exact (MeasurePreserving.mk (f := fun ω : SourceSpace ι ↦ ω.2 j i) (by fun_prop)
      (map_eval_sourceMeasure ν' j i)).quasiMeasurePreserving.ae hj
  have hstack : MeasurePreserving (fun ω : SourceSpace ι ↦ ω.2 a) (sourceMeasure ν')
      (Measure.infinitePi fun _ : ℕ ↦ ν' a) :=
    (measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k) a).comp
      measurePreserving_snd
  refine le_trans ?_ (infinitePi_lt_sum_neg_log_le hg hg1 hg0 hV hθ0 hθ hn hb)
  rw [sourceLaw, Measure.map_apply (measurable_sourceData hsize.measurable)
    (measurableSet_lt measurable_const (measurable_priorLogRatio _ _)), ← hstack.map_eq]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hstack.measurable.aemeasurable _)
  filter_upwards [hval, priorLogRatio_sourceData_ae_eq hacs hsize] with ω h1 h2 hω
  have h3 : ((n a * (θ ^ 2 / 2 * V + θ ^ 3) + b : ℝ) : EReal) <
      priorLogRatio (sourceLaw ν' (constSize n)) (sourceLaw νt' (constSize n))
        (sourceData (constSize n) ω) := hω
  rw [h2, EReal.coe_lt_coe_iff] at h3
  refine h3.trans_eq ?_
  simp only [h1, constSize]
  rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

/-! ### Steps 3 and 4 at one horizon -/

/-- [INC-P016, proof of Proposition `prop:price`(i), Steps 3 and 4] If the log-likelihood ratio of
the arm `a` is at most `B` and `B r ≤ v₂`, then, for prior data of laws `P` and `P'`,
`1 ≤ P(λ > v₁) + ℙ(N_a(T) > r) + e^{v₁ + v₂} ℙ̃(N_a(T) ≤ r)`. -/
lemma one_le_add_exp_mul_priorGame {α 𝒵 : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace 𝒵] (hK : 2 ≤ Fintype.card α) {P P' : Measure 𝒵}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ν νt : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞) {B : ℝ} (hB : 0 ≤ B)
    (hllr : ∀ᵐ y ∂(ν a), llr (ν a) (νt a) y ≤ B) {v₁ v₂ r : ℝ} (hr : B * r ≤ v₂)
    (π : PriorDataAlgorithm 𝒵 α) (T : ℕ) :
    1 ≤ P.real {z | (v₁ : EReal) < priorLogRatio P P' z} +
      (priorGame P ν π T).real {x | r < onlineCount a x.2} +
        Real.exp (v₁ + v₂) * (priorGame P' νt π T).real {x | (onlineCount a x.2 : ℝ) ≤ r} := by
  have := hν.1
  have := hνt.1
  have : Nonempty α := ⟨a⟩
  obtain ⟨f, hfm, hf⟩ := exists_priorGame_eq_map_priorStackHist π
  obtain ⟨Q, hQ, hQP⟩ : ∃ Q : Measure (ℕ → unitInterval),
      Q = (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ∧
        IsProbabilityMeasure Q := ⟨_, rfl, inferInstance⟩
  simp only [← hQ] at hf
  have hφ : Measurable fun x : 𝒵 × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦
      (x.1, priorStackHist f T x) := measurable_fst.prodMk (measurable_priorStackHist hfm T)
  have hcount : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount a h : ℝ) :=
    measurable_from_top.comp (measurable_onlineCount a)
  have hle : MeasurableSet {x : 𝒵 × (Fin T → α × ℝ) | (onlineCount a x.2 : ℝ) ≤ r} :=
    measurableSet_le (hcount.comp measurable_snd) measurable_const
  have hlt : MeasurableSet {x : 𝒵 × (Fin T → α × ℝ) | r < onlineCount a x.2} :=
    measurableSet_lt measurable_const (hcount.comp measurable_snd)
  -- the change of measure for the event `N_a(T) ≤ r`
  have hchange := change_of_measure hK (P := P) (P' := P') (Q := Q) hν hνt hoff hκ0 hκ hfm T
    (E := {p | (onlineCount a p.2.2 : ℝ) ≤ r})
    (measurableSet_le (hcount.comp measurable_snd.snd) measurable_const) (v₁ + v₂)
  have hae : ∀ᵐ x ∂(priorStackMeasure P Q ν), ∀ i, llr (ν a) (νt a) (x.2.2 a i) ≤ B :=
    ae_all_iff.2 fun i ↦ ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν a) i).comp
      (measurePreserving_stack_priorStackMeasure P Q ν a)).quasiMeasurePreserving.ae hllr
  have hfst : MeasurePreserving Prod.fst (priorStackMeasure P Q ν) P := measurePreserving_fst
  -- the three events cover the space, almost surely
  have hcover : (1 : ℝ≥0∞) ≤ P {z | (v₁ : EReal) < priorLogRatio P P' z} +
      priorGame P ν π T {x | r < onlineCount a x.2} +
        ENNReal.ofReal (Real.exp (v₁ + v₂)) *
          priorGame P' νt π T {x | (onlineCount a x.2 : ℝ) ≤ r} := by
    rw [hf P ν T, hf P' νt T, Measure.map_apply hφ hlt, Measure.map_apply hφ hle,
      ← hfst.measure_preimage (measurableSet_lt measurable_const
        (measurable_priorLogRatio P P')).nullMeasurableSet]
    refine le_trans ?_ (add_le_add_right hchange _)
    refine le_trans ?_ (add_le_add_left (measure_union_le _ _) _)
    refine le_trans ?_ (measure_union_le _ _)
    rw [← measure_univ (μ := priorStackMeasure P Q ν)]
    refine measure_mono_ae ?_
    filter_upwards [hae] with x hx _
    by_cases h1 : (v₁ : EReal) < priorLogRatio P P' x.1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : r < onlineCount a (priorStackHist f T x)
    · exact Or.inl (Or.inr h2)
    refine Or.inr ⟨not_lt.1 h2, ?_⟩
    rw [EReal.coe_add]
    refine add_le_add (not_lt.1 h1) (EReal.coe_le_coe_iff.2 ?_)
    calc ∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)), llr (ν a) (νt a) (x.2.2 a i)
        ≤ ∑ _i ∈ Finset.range (onlineCount a (priorStackHist f T x)), B :=
          Finset.sum_le_sum fun i _ ↦ hx i
      _ = B * onlineCount a (priorStackHist f T x) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ B * r := mul_le_mul_of_nonneg_left (not_lt.1 h2) hB
      _ ≤ v₂ := hr
  have h := ENNReal.toReal_mono (by finiteness) hcover
  rwa [ENNReal.toReal_one, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 4] The two uses of Markov's inequality,
for a variable `0 ≤ N ≤ T` under two laws: if `1 ≤ p + μ(N > r) + e μ'(N ≤ r)`, `p ≤ 1/4`,
`∫ N dμ ≤ r / 4` and `r ≤ T / 2`, then `∫ (T - N) dμ' ≥ T / (4 e)`. -/
lemma mul_inv_le_integral_sub {Ω : Type*} [MeasurableSpace Ω] {μ μ' : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {N : Ω → ℝ} (hN : Measurable N) {T r p e : ℝ}
    (h0 : ∀ x, 0 ≤ N x) (hT : ∀ x, N x ≤ T) (hr0 : 0 < r) (hrT : r ≤ T / 2) (he : 0 < e)
    (hp : p ≤ 1 / 4) (hint : ∫ x, N x ∂μ ≤ r / 4)
    (h : 1 ≤ p + μ.real {x | r < N x} + e * μ'.real {x | N x ≤ r}) :
    T * e⁻¹ / 4 ≤ ∫ x, (T - N x) ∂μ' := by
  have hNi (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable N ρ :=
    .of_bound hN.aestronglyMeasurable T (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (h0 x)]
      exact hT x)
  have hmarkov : μ.real {x | r < N x} ≤ 1 / 4 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) (hNi μ) r
    have h2 : μ.real {x | r < N x} ≤ μ.real {x | r ≤ N x} :=
      measureReal_mono fun x (hx : r < N x) ↦ hx.le
    refine h2.trans (le_of_mul_le_mul_left ?_ hr0)
    linarith
  have hlow := mul_meas_ge_le_integral_of_nonneg (μ := μ') (f := fun x ↦ T - N x)
    (ae_of_all _ fun x ↦ sub_nonneg.2 (hT x)) ((integrable_const T).sub (hNi μ')) (T / 2)
  have hsub : μ'.real {x | N x ≤ r} ≤ μ'.real {x | T / 2 ≤ T - N x} :=
    measureReal_mono fun x (hx : N x ≤ r) ↦ (by linarith : T / 2 ≤ T - N x)
  have hq : e⁻¹ / 2 ≤ μ'.real {x | N x ≤ r} := by
    rw [div_le_iff₀ two_pos, inv_le_iff_one_le_mul₀' he]
    linarith
  have hT0 : 0 ≤ T / 2 := hr0.le.trans hrT
  calc T * e⁻¹ / 4 = T / 2 * (e⁻¹ / 2) := by ring
    _ ≤ T / 2 * μ'.real {x | T / 2 ≤ T - N x} :=
      mul_le_mul_of_nonneg_left (hq.trans hsub) hT0
    _ ≤ _ := hlow

/-- [INC-P016, proof of Proposition `prop:price`(i), Step 4] **The errors at one horizon.** If
`P(λ > v₁) ≤ 1/4`, `E N_a(T) ≤ r / 4` and `r ≤ T / 2`, then the learner makes at least
`T e^{-(v₁ + v₂)} / 4` errors on the alternative. -/
lemma mul_exp_neg_le_integral_sub {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {P P' : Measure (Source α)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ν νt : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞) {B : ℝ} (hB : 0 ≤ B)
    (hllr : ∀ᵐ y ∂(ν a), llr (ν a) (νt a) y ≤ B) {v₁ v₂ r : ℝ} (hr : B * r ≤ v₂) (hr0 : 0 < r)
    (π : PriorDataAlgorithm (Source α) α) {T : ℕ} (hrT : r ≤ T / 2)
    (h1 : P.real {z | (v₁ : EReal) < priorLogRatio P P' z} ≤ 1 / 4)
    (h2 : ∫ x, (onlineCount a x.2 : ℝ) ∂(priorGame P ν π T) ≤ r / 4) :
    T * Real.exp (-(v₁ + v₂)) / 4 ≤
      ∫ x, ((T : ℝ) - onlineCount a x.2) ∂(priorGame P' νt π T) := by
  have := hν.1
  have := hνt.1
  rw [Real.exp_neg]
  exact mul_inv_le_integral_sub
    (measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd))
    (fun x ↦ Nat.cast_nonneg _) (fun x ↦ Nat.cast_le.2 (P002.onlineCount_le a x.2)) hr0 hrT
    (Real.exp_pos _) h1 h2 (one_le_add_exp_mul_priorGame hK hν hνt hoff hκ0 hκ hB hllr hr π T)

/-- [INC-P016, proof of Proposition `prop:price`(i)] **One horizon.** The alternative with the gap
`η` and the tilt `θ = w η / Var(ν'_a)`, `w > 1`, and the errors of the learner on it, under
explicit conditions on `η` and on the horizon. -/
lemma exists_alternative_of_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)} (hI : I = meanBand L ∨ I = strictMeanBand L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcrit : IsCriticalArm unitMeanClass L ν ν' a) (hvar : 0 < Var[id; ν' a])
    {η w θ : ℝ} (hη0 : 0 < η) (hη : η ≤ (1 - bestMean ν) / 2) (hw : 1 < w)
    (hηL : (w - 1) * η < 2 * L a) (hθ : θ = w * η / Var[id; ν' a]) (hθ2 : θ ≤ 1 / 2)
    {n : α → ℕ} (hn : 1 ≤ n a) {b v₁ v₂ r : ℝ} (hb : 0 < b)
    (hv₁ : n a * (θ ^ 2 / 2 * Var[id; ν' a] + θ ^ 3) + b ≤ v₁)
    (hb4 : 4 * n a * θ ^ 2 * Var[id; ν' a] / b ^ 2 ≤ 1 / 4)
    (hr : -Real.log ((1 - bestMean ν) / (2 * (1 - (ν a)[id]))) * r ≤ v₂) (hr0 : 0 < r)
    (π : PriorDataAlgorithm (Source α) α) {T : ℕ} (hrT : r ≤ T / 2)
    (hN : ∫ x, (onlineCount a x.2 : ℝ) ∂(priorGame (sourceLaw ν' (constSize n)) ν π T) ≤ r / 4) :
    ∃ νt νt' : Kernel α ℝ, (νt, νt') ∈ I ∧
      (∀ k, k ≠ a → νt k = ν k ∧ νt' k = ν' k) ∧
      (∀ k, k ≠ a → (νt k)[id] < (νt a)[id]) ∧
      IsLeast ((fun k ↦ (νt a)[id] - (νt k)[id]) '' {k | k ≠ a}) η ∧
      T * Real.exp (-(v₁ + v₂)) / 4 ≤
        ∫ x, ((T : ℝ) - onlineCount a x.2) ∂(priorGame (sourceLaw νt' (constSize n)) νt π T) := by
  have hmem : ν ∈ unitBandits α ∧ ν' ∈ unitBandits α := by
    rcases hI with rfl | rfl <;> exact ⟨hνν'.1, hνν'.2.1⟩
  obtain ⟨hν, hν'⟩ := hmem
  have := hν.1
  have := hν'.1
  have : Nonempty α := ⟨a⟩
  have hνa := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a
  have hν'a := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν' a
  have hm1 : bestMean ν < 1 := hcrit.2.1
  -- a critical arm is at the distance `L a` from the best mean
  have hceil : (ν' a)[id] + L a = bestMean ν := by
    have h : unitCeiling unitMeanClass (L a) (ν' a) = min ((ν' a)[id] + L a) 1 :=
      unitCeiling_eq_min (P := ⟨ν' a, hν'a.1⟩) (Or.inl rfl)
        (mem_unitIntervalLaws_iff.2 hν'a.2) (hL a).le
    rw [hcrit.1] at h
    rcases min_choice ((ν' a)[id] + L a) 1 with h' | h' <;> rw [h'] at h
    · exact h.symm
    · exact absurd h hm1.ne
  -- Step 1: the alternative
  obtain ⟨g, hg, hg1, hg0, hgV, htilt⟩ := exists_tilt hν'a
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg (mul_nonneg (by linarith) hη0.le) hvar.le
  obtain ⟨hQ', hQ'm⟩ := htilt θ hθ0 hθ2
  have hp1 : 0 < 1 - (ν a)[id] := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - bestMean ν) / (2 * (1 - (ν a)[id])) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (by linarith) (by linarith)
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by linarith)]
    linarith
  have hcp : c * (1 - (ν a)[id]) = (1 - bestMean ν) / 2 := by
    rw [hc]
    field_simp
  obtain ⟨Q, hQ, hQm, hQc⟩ := exists_mix_smul_le hνa (b := bestMean ν + η) (c := c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨νt, hνt, hνta, hoff⟩ := P008.exists_update hν a hQ
  obtain ⟨νt', hνt', hνt'a, hoff'⟩ := P008.exists_update hν' a hQ'
  have := hνt.1
  have := hνt'.1
  have hma : (νt a)[id] = bestMean ν + η := by rw [hνta, hQm]
  have hma' : (νt' a)[id] = (ν' a)[id] + w * η := by
    rw [hνt'a, hQ'm, hθ, div_mul_cancel₀ _ hvar.ne']
  have hk (k : α) (hk : k ≠ a) : (νt k)[id] ≤ bestMean ν := by
    rw [hoff k hk]
    exact P008.integral_id_le_bestMean ν k
  refine ⟨νt, νt', ?_, fun k hk ↦ ⟨hoff k hk, hoff' k hk⟩, fun k hka ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · refine P008.mem_of_update (hI.imp_right Or.inl) hνν' hνt hνt'
      (fun k hk ↦ ⟨hoff k hk, hoff' k hk⟩) ?_ fun _ ↦ ?_ <;> rw [hma, hma'] <;> nlinarith
  · linarith [hk k hka]
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    have hj' : (ν j)[id] = bestMean ν := hj
    have hja : j ≠ a := fun h ↦ by
      rw [h] at hj'
      exact ha.ne hj'
    refine ⟨j, hja, ?_⟩
    simp only [hma]
    rw [hoff j hja, hj']
    ring
  · rintro _ ⟨k, hka, rfl⟩
    simp only [hma]
    linarith [hk k hka]
  -- Steps 2 to 4
  have hc' : 0 < c.toNNReal := Real.toNNReal_pos.2 hc0
  rw [← hνta] at hQc
  have hκ : klDiv (ν a) (νt a) < ∞ :=
    (klDiv_le_ofReal_neg_log_of_smul_le hc' hQc).trans_lt ENNReal.ofReal_lt_top
  have hllr := ae_llr_le_neg_log_of_smul_le hc' hQc
  rw [Real.coe_toNNReal c hc0.le] at hllr
  have hκ0 : 0 < klDiv (ν a) (νt a) := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [klDiv_eq_zero_iff.1 h] at ha
    linarith
  rw [← hc] at hr
  refine mul_exp_neg_le_integral_sub hK hν hνt hoff hκ0 hκ
    (neg_nonneg.2 (Real.log_nonpos hc0.le hc1)) hllr hr hr0 π hrT ?_ hN
  have hsrc := measure_lt_priorLogRatio_le hoff' hg hg1 hg0 hgV hθ0 hθ2 hνt'a hn hb
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono fun z hz ↦ ?_).trans
    (hsrc.trans (ENNReal.ofReal_le_ofReal hb4)))
  exact (EReal.coe_le_coe_iff.2 hv₁).trans_lt hz

/-- [INC-P016, Proposition `prop:price`(i)] For a mean drift, a learner that pulls a critical arm
`o(log T)` times with `n_a(T)` source samples of it, `n_a(T)/log T → ∞`, makes `T^{1 - c²/2 - ε}`
errors on an instance of the class where this arm is the only optimal one, by a gap
`c √(Var(ν'_a) log T/n_a(T))`. -/
theorem price_every_learner {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass unitMeanClass L ∨ I = unitDriftClass unitMeanClass L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcrit : IsCriticalArm unitMeanClass L ν ν' a) (hvar : 0 < Var[id; ν' a])
    {π : ℕ → PriorDataAlgorithm (Source α) α} {n : ℕ → α → ℕ}
    (hn : Tendsto (fun T : ℕ ↦ (n T a : ℝ) / Real.log T) atTop atTop)
    (hπ : Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ)
      ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) / Real.log T) atTop (𝓝 0))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∃ νt νt' : Kernel α ℝ, (νt, νt') ∈ I ∧
      (∀ k, k ≠ a → νt k = ν k ∧ νt' k = ν' k) ∧
      (∀ k, k ≠ a → (νt k)[id] < (νt a)[id]) ∧
      IsLeast ((fun k ↦ (νt a)[id] - (νt k)[id]) '' {k | k ≠ a})
        (c * √(Var[id; ν' a] * Real.log T / n T a)) ∧
      (T : ℝ) ^ (1 - c ^ 2 / 2 - ε) ≤ ∫ x, ((T : ℝ) - onlineCount a x.2)
        ∂(sourceGame νt' (fun T ↦ constSize (n T)) νt π T) := by
  rw [unitClosedDriftClass_unitMeanClass, unitDriftClass_unitMeanClass] at hI
  have hm1 : bestMean ν < 1 := hcrit.2.1
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Var[id; ν' a] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = -Real.log ((1 - bestMean ν) / (2 * (1 - (ν a)[id]))) := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB, neg_pos]
    refine Real.log_neg (div_pos (by linarith) (by linarith)) ?_
    rw [div_lt_one (by linarith)]
    linarith
  -- the factor `w > 1` of the tilt, with `w² c² = c² + ε / 2`
  obtain ⟨w, hw1, hw⟩ : ∃ w : ℝ, 1 < w ∧ w ^ 2 * c ^ 2 = c ^ 2 + ε / 2 := by
    refine ⟨√(1 + ε / (2 * c ^ 2)), Real.lt_sqrt_of_sq_lt ?_, ?_⟩
    · have : 0 < ε / (2 * c ^ 2) := by positivity
      linarith
    · rw [Real.sq_sqrt (by positivity)]
      field_simp
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the gap tends to `0`
  have hη : Tendsto (fun T : ℕ ↦ c * √(V * Real.log T / n T a)) atTop (𝓝 0) := by
    have h := ((hn.inv_tendsto_atTop.const_mul V).sqrt).const_mul c
    rw [mul_zero, Real.sqrt_zero, mul_zero] at h
    refine h.congr fun T ↦ ?_
    rw [Pi.inv_apply, inv_div, mul_div_assoc]
  have hθ : Tendsto (fun T : ℕ ↦ w * (c * √(V * Real.log T / n T a)) / V) atTop (𝓝 0) := by
    simpa using (hη.const_mul w).div_const V
  have hηL : Tendsto (fun T : ℕ ↦ (w - 1) * (c * √(V * Real.log T / n T a))) atTop (𝓝 0) := by
    simpa using hη.const_mul (w - 1)
  rw [← hV] at hvar
  have hsmall : 0 < ε * V / (8 * (c ^ 2 + ε / 2)) := by positivity
  have hlogT : ∀ᶠ T : ℕ in atTop, ‖Real.log T‖ ≤ 2 * B / ε * ‖(T : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.def (by positivity))
  filter_upwards [hlog.eventually_gt_atTop 0, hn.eventually_gt_atTop 0,
    hη.eventually_le_const (show 0 < (1 - bestMean ν) / 2 by linarith),
    hηL.eventually_lt_const (show 0 < 2 * L a by linarith [hL a]),
    hθ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hθ.eventually_le_const hsmall,
    hlog.eventually_ge_atTop (1024 * (c ^ 2 + ε / 2) / ε ^ 2), hlogT,
    hπ.eventually_le_const (show 0 < ε / (16 * B) by positivity),
    hlog.eventually_ge_atTop (Real.log 4 / (ε / 4)), eventually_gt_atTop 0]
    with T hℓ hnT h1 h2 h3 h4 h5 h6 h7 h8 hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hN0 : (0 : ℝ) < n T a := by
    by_contra h
    exact hnT.not_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hℓ.le)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log T := ⟨_, rfl⟩
  obtain ⟨η, hηe⟩ : ∃ η : ℝ, η = c * √(V * Real.log T / n T a) := ⟨_, rfl⟩
  obtain ⟨θ, hθe⟩ : ∃ θ : ℝ, θ = w * η / V := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηe]
    positivity
  -- the two sizes of the tilt
  have hNη : n T a * η ^ 2 = c ^ 2 * V * l := by
    rw [hηe, mul_pow, Real.sq_sqrt (by positivity), ← hl]
    field_simp
  have hNθ : n T a * θ ^ 2 * V = (c ^ 2 + ε / 2) * l := by
    calc n T a * θ ^ 2 * V = w ^ 2 * (n T a * η ^ 2) / V := by
          rw [hθe]
          field_simp
      _ = w ^ 2 * c ^ 2 * l := by
          rw [hNη]
          field_simp
      _ = _ := by rw [hw]
  rw [← hV, ← hηe]
  rw [← hηe] at h1 h2 h3 h4
  rw [← hθe] at h3 h4
  rw [← hl] at hℓ h5 h6 h7 h8
  have hθ3 : n T a * θ ^ 3 ≤ ε / 8 * l := by
    calc n T a * θ ^ 3 = θ * (n T a * θ ^ 2 * V) / V := by field_simp
      _ = θ * ((c ^ 2 + ε / 2) * l) / V := by rw [hNθ]
      _ ≤ ε * V / (8 * (c ^ 2 + ε / 2)) * ((c ^ 2 + ε / 2) * l) / V := by gcongr
      _ = ε / 8 * l := by field_simp
  obtain ⟨νt, νt', hmem, hoff, hlt, hleast, hint⟩ := exists_alternative_of_le hK hL hI hνν' ha hcrit
    (hV ▸ hvar) (η := η) (w := w) (θ := θ) hη0 h1 hw1 h2 (hV ▸ hθe) h3 (n := n T)
    (by exact_mod_cast hN0) (b := ε / 8 * l) (v₁ := (c ^ 2 / 2 + ε / 2) * l) (v₂ := ε / 4 * l)
    (r := ε * l / (4 * B)) (by positivity)
    (by
      rw [← hV]
      linarith)
    (by
      rw [← hV, show 4 * (n T a : ℝ) * θ ^ 2 * V = 4 * (n T a * θ ^ 2 * V) by ring, hNθ,
        div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h5
      nlinarith)
    (by
      rw [← hB]
      refine le_of_eq ?_
      field_simp)
    (by positivity) (π T) (T := T)
    (by
      rw [Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg hT0.le] at h6
      rw [div_le_iff₀ (by positivity)]
      calc ε * l ≤ ε * (2 * B / ε * T) := by gcongr
        _ = T / 2 * (4 * B) := by
          field_simp
          ring)
    (by
      refine ((div_le_iff₀ hℓ).1 h7).trans_eq ?_
      field_simp
      ring)
  refine ⟨νt, νt', hmem, hoff, hlt, hleast, le_trans ?_ hint⟩
  -- `T e^{-(c² / 2 + 3 ε / 4) log T} / 4 ≥ T^{1 - c² / 2 - ε}`
  have h4e : 4 ≤ Real.exp (ε / 4 * l) := by
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at h8
    linarith
  rw [le_div_iff₀ (by norm_num), Real.rpow_def_of_pos hT0, ← hl]
  calc Real.exp (l * (1 - c ^ 2 / 2 - ε)) * 4
      ≤ Real.exp (l * (1 - c ^ 2 / 2 - ε)) * Real.exp (ε / 4 * l) := by gcongr
    _ = Real.exp l * Real.exp (-((c ^ 2 / 2 + ε / 2) * l + ε / 4 * l)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ = T * Real.exp (-((c ^ 2 / 2 + ε / 2) * l + ε / 4 * l)) := by
        rw [hl, Real.exp_log hT0]

end Incognita.P016
