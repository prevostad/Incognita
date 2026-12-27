/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.P009.GaussMixture
public import Incognita.P015.Replay
public import LMLExplore.EValues.TestSupermartingale.Predictor
public import LMLExplore.Probability.Distributions.Gaussian.Real
public import LMLExplore.SequentialLearning.Means
public import TauCeti.MeasureTheory.Integral.Pi

/-! # P015, `lem:noise`(iv): the exponential moments of the noise

Proof of the frozen statement `Incognita.Statements.P015.noise_exp_moment` [INC-P015, Lemma
`lem:noise`(iv)]. The paper conditions on the batches one after the other. Here the squares are
made linear first: `exp(a² / 2)` is the mean of `exp(ξ a)` for a standard Gaussian `ξ`, so
`exp(θ Z_ℓ)` is the mean of `exp(∑ ξ_{c,j} √θ √m_{c,j} (X̄_{c,j} - μ_c))` over independent
`ξ_{c,j}`. For fixed `ξ` this is a sum over the rounds with a predictable parameter, because the
counts `m_{c,j}` of a batch are decided at its start (`exists_batchCount_eq`): its exponential is a
test supermartingale (`ProbabilityTheory.isTestSupermartingale_prod_of_hasCondLaw`).

* `lintegral_exp_sum_noise_le`: the exponential moment for fixed `ξ`.
* `lintegral_exp_information_le`: the first bound of (iv).
* `exp_min_le`: the second bound follows from the first one, outcome by outcome.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P015

/-! ### The first bound of (iv) -/

lemma lintegral_exp_mul_sub_gaussianReal (m l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (l * (y - m) - l ^ 2 / 2)) ∂gaussianReal m 1 = 1 := by
  have h : ∀ y, ENNReal.ofReal (Real.exp (l * (y - m) - l ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp (-(m * l + l ^ 2 / 2))) * ENNReal.ofReal (Real.exp (l * y)) :=
    fun y ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
  simp only [h]
  rw [lintegral_const_mul _ (by fun_prop), LMLExplore.lintegral_ofReal_exp_mul_gaussianReal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- Along a Gaussian run, the exponential weights with a predictable parameter `l` have a product of
mean at most `1`: this product is a test supermartingale. -/
private lemma lintegral_prod_exp_le_one {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ}
    {P : Measure (ℕ → Round Unit α ℝ)} [IsProbabilityMeasure P] {μ : α → ℝ}
    (h : IsAlgEnvSeq IT.obs IT.action IT.feedback alg
      (Environment.bandit (meanBandit (gaussianReal 0 1) μ)) P)
    {l : (n : ℕ) → Hist Unit α ℝ n → α → ℝ} (hl : ∀ n c, Measurable fun z ↦ l n z c) (N : ℕ) :
    ∫⁻ ω', ∏ i ∈ Finset.range N, ENNReal.ofReal (Real.exp (l i (IT.hist i ω') (IT.action i ω') *
      (IT.feedback i ω' - μ (IT.action i ω')) - l i (IT.hist i ω') (IT.action i ω') ^ 2 / 2)) ∂P
      ≤ 1 := by
  let w : (n : ℕ) → Hist Unit α ℝ n → α → ℝ → ℝ≥0∞ := fun n z c y ↦
    ENNReal.ofReal (Real.exp (l n z c * (y - μ c) - l n z c ^ 2 / 2))
  have hw : ∀ n, Measurable fun p : Hist Unit α ℝ n × α × ℝ ↦ w n p.1 p.2.1 p.2.2 := fun n ↦ by
    have h1 : ∀ c, Measurable fun q : Hist Unit α ℝ n × ℝ ↦ w n q.1 c q.2 := fun c ↦ by
      have := hl n c
      simp only [w]
      fun_prop
    have h2 : Measurable fun q : α × (Hist Unit α ℝ n × ℝ) ↦ w n q.2.1 q.1 q.2.2 :=
      measurable_from_prod_countable_right h1
    exact h2.comp (by fun_prop :
      Measurable fun p : Hist Unit α ℝ n × α × ℝ ↦ (p.2.1, (p.1, p.2.2)))
  exact (isTestSupermartingale_prod_of_hasCondLaw
    (r := fun n ω' y ↦ w n (IT.hist n ω') (IT.action n ω') y)
    (fun n ↦ h.measurable_feedback_filtrationAction_of_lt n.lt_succ_self) h.hasCondLaw_feedback
    (fun n ↦ (hw n).comp (((h.measurable_history_filtrationAction n).comp measurable_fst).prodMk
      (((h.adapted_action_filtrationAction n).comp measurable_fst).prodMk measurable_snd)))
    fun n ↦ ae_of_all _ fun ω' ↦ by
      rw [Environment.feedbackKernel_bandit, meanBandit_gaussianReal,
        LMLExplore.Bandits.gaussianBandit_apply]
      exact (lintegral_exp_mul_sub_gaussianReal _ _).le).lintegral_le_one (Set.mem_singleton P) N

section Moment

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The exponential moment of a linear form of the noise of the batches, with coefficients `s`. -/
lemma lintegral_exp_sum_noise_le (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) (μ : α → ℝ) (ℓ : ℕ)
    (s : α → ℕ → ℝ) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (∑ c, ∑ j ∈ Finset.Icc 1 ℓ,
        s c j * (√(NAP.batchCount g (IT.hist (g.t ℓ) ω') j c) *
          (NAP.batchMean g (IT.hist (g.t ℓ) ω') j c - μ c))))
      ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
      ENNReal.ofReal (Real.exp (∑ c, ∑ j ∈ Finset.Icc 1 ℓ, s c j ^ 2 / 2)) := by
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  have hseq := IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  choose M hM hMr using fun n ↦ exists_batchCount_eq e g β ω n
  -- the predictable parameter
  let l : (n : ℕ) → Hist Unit α ℝ n → α → ℝ := fun n h c ↦ s c (g.batchOf n) / √(M n h c)
  have hl : ∀ n c, Measurable fun h ↦ l n h c := fun n c ↦ by
    have := hM n c
    simp only [l]
    fun_prop
  have hprod := lintegral_prod_exp_le_one hseq hl (g.t ℓ)
  have hae : ∀ᵐ ω' ∂P, ENNReal.ofReal (Real.exp (∑ c, ∑ j ∈ Finset.Icc 1 ℓ,
        s c j * (√(NAP.batchCount g (IT.hist (g.t ℓ) ω') j c) *
          (NAP.batchMean g (IT.hist (g.t ℓ) ω') j c - μ c)))) ≤
      (∏ i ∈ Finset.range (g.t ℓ), ENNReal.ofReal (Real.exp (l i (IT.hist i ω') (IT.action i ω') *
        (IT.feedback i ω' - μ (IT.action i ω')) - l i (IT.hist i ω') (IT.action i ω') ^ 2 / 2))) *
        ENNReal.ofReal (Real.exp (∑ c, ∑ j ∈ Finset.Icc 1 ℓ, s c j ^ 2 / 2)) := by
    filter_upwards [hseq.action_ae_all_eq_deterministic] with ω' hrun
    have h := sum_noise_le_sum_rounds g ℓ (IT.hist (g.t ℓ) ω') μ s
      (l := fun i ↦ l i (IT.hist i ω') (IT.action i ω')) fun i ↦ by
        simp only [l, hMr i ω' hrun ℓ i.isLt]
        rfl
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h.trans_eq ?_))
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i ↦ l i (IT.hist i ω') (IT.action i ω') *
      (IT.feedback i ω' - μ (IT.action i ω')) - l i (IT.hist i ω') (IT.action i ω') ^ 2 / 2) _
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_of_le_one_left' hprod

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A sum over the pairs (arm, batch) as a double sum. -/
lemma sum_prod_Icc {ℓ : ℕ} (f : α → ℕ → ℝ) :
    ∑ p : α × Finset.Icc 1 ℓ, f p.1 p.2 = ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, f c j := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_coe_sort _ (f c)

/-- [INC-P015, Lemma `lem:noise`(iv)] The exponential moment of order `θ` of the noise. -/
lemma lintegral_exp_information_le (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) (μ : α → ℝ) (ℓ : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ))
      ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
      ENNReal.ofReal ((1 - θ) ^ (-((Fintype.card α : ℝ) * ℓ / 2))) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  let ι := α × Finset.Icc 1 ℓ
  let γ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let a : (ℕ → Round Unit α ℝ) → α → ℕ → ℝ := fun ω' c j ↦
    √(NAP.batchCount g (IT.hist (g.t ℓ) ω') j c) * (NAP.batchMean g (IT.hist (g.t ℓ) ω') j c - μ c)
  have ham : ∀ c j, Measurable fun ω' ↦ a ω' c j := fun c j ↦ by
    have hc : Measurable fun h : Hist Unit α ℝ (g.t ℓ) ↦ NAP.batchCount g h j c :=
      measurable_batchCount g j c
    have hi : ∀ i, Measurable fun h : Hist Unit α ℝ (g.t ℓ) ↦ NAP.batchInd g h j c i := fun i ↦ by
      simp only [NAP.batchInd_eq_sub]
      exact (HY.measurable_ind _ c i).sub (HY.measurable_ind _ c i)
    have hm : Measurable fun h : Hist Unit α ℝ (g.t ℓ) ↦ NAP.batchMean g h j c :=
      (Finset.measurable_sum _ fun i _ ↦ (hi i).mul (HY.measurable_feedback_apply i)).div hc
    exact (hc.sqrt.mul (hm.sub_const _)).comp (IT.measurable_hist (g.t ℓ))
  -- one Gaussian variable makes one square linear
  have hlin : ∀ b : ι → ℝ, ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ p, b p * ξ p)) ∂γ =
      ENNReal.ofReal (Real.exp (∑ p, b p ^ 2 / 2)) := fun b ↦ by
    simp only [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ gaussianReal 0 1)
      (f := fun p y ↦ ENNReal.ofReal (Real.exp (b p * y))) fun p ↦ by fun_prop]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [LMLExplore.lintegral_ofReal_exp_mul_gaussianReal]; simp
  have hsq : ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ p : ι, θ * ξ p ^ 2 / 2)) ∂γ =
      ENNReal.ofReal ((1 - θ) ^ (-((Fintype.card α : ℝ) * ℓ / 2))) := by
    have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y ^ 2 / 2)) ∂gaussianReal 0 1 =
        ENNReal.ofReal ((1 - θ) ^ (-(1 / 2) : ℝ)) := by
      have h := P009.lintegral_ofReal_exp_quadratic_gaussianReal one_ne_zero (a := -(θ / 2))
        (by rw [NNReal.coe_one]; linarith) 0 0
      refine (lintegral_congr fun y ↦ ?_).trans (h.trans ?_)
      · congr 2; ring
      · congr 1
        have h2 : -(θ / 2) + 1 / (2 * ((1 : NNReal) : ℝ)) = (1 - θ) / 2 := by
          rw [NNReal.coe_one]; ring
        have h3 : 0 < 1 - θ := by linarith
        rw [h2, NNReal.coe_one, ← Real.sqrt_inv, Real.rpow_neg h3.le, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_inv]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
          Real.exp_zero, mul_one]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
    simp only [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ gaussianReal 0 1)
      (f := fun (p : ι) y ↦ ENNReal.ofReal (Real.exp (θ * y ^ 2 / 2))) fun p ↦ by fun_prop]
    simp only [h1, Finset.prod_const, Finset.card_univ]
    rw [← ENNReal.ofReal_pow (by have : 0 < 1 - θ := by linarith
                                 positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    congr 2
    simp only [ι, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
    push_cast
    ring
  calc ∫⁻ ω', ENNReal.ofReal (Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)) ∂P
      = ∫⁻ ω', ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ p : ι, √θ * a ω' p.1 p.2 * ξ p)) ∂γ ∂P := by
        refine lintegral_congr fun ω' ↦ ?_
        rw [hlin]
        congr 2
        rw [sum_prod_Icc fun c j ↦ (√θ * a ω' c j) ^ 2 / 2, NAP.information, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hθ0.le, mul_pow, Real.sq_sqrt (NAP.batchCount_nonneg _ _ _ _)]
        ring
    _ = ∫⁻ ξ, ∫⁻ ω', ENNReal.ofReal (Real.exp (∑ p : ι, √θ * a ω' p.1 p.2 * ξ p)) ∂P ∂γ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine (Finset.measurable_sum _ fun p _ ↦ ?_).exp.ennreal_ofReal
        exact (((ham p.1 p.2).comp measurable_fst).const_mul _).mul
          ((measurable_pi_apply p).comp measurable_snd)
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ p : ι, θ * ξ p ^ 2 / 2)) ∂γ := by
        refine lintegral_mono fun ξ ↦ ?_
        let s : α → ℕ → ℝ := fun c j ↦
          if hj : j ∈ Finset.Icc 1 ℓ then √θ * ξ (c, ⟨j, hj⟩) else 0
        have hs : ∀ p : ι, s p.1 p.2 = √θ * ξ p := fun p ↦ by
          simp only [s, p.2.prop, dite_true]
          rfl
        have h := lintegral_exp_sum_noise_le e g β ω μ ℓ s
        rw [← sum_prod_Icc fun c j ↦ s c j ^ 2 / 2] at h
        simp only [hs] at h
        refine le_trans (le_of_eq (lintegral_congr fun ω' ↦ ?_)) (h.trans_eq ?_)
        · congr 2
          rw [← sum_prod_Icc fun c j ↦ s c j * a ω' c j]
          exact Finset.sum_congr rfl fun p _ ↦ by rw [hs]; ring
        · congr 2
          exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow, Real.sq_sqrt hθ0.le]
    _ = _ := hsq

end Moment

/-! ### The second bound of (iv) -/

/-- With `θ = r / (r + 1)`, `e^{min(z, r)} ≤ 1 + e r e^{θ z}` for all `z ≥ 0`: the second bound of
[INC-P015, Lemma `lem:noise`(iv)] holds outcome by outcome. -/
lemma exp_min_le {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    Real.exp (min z r) ≤ 1 + Real.exp 1 * r * Real.exp (r / (r + 1) * z) := by
  set m := min z r
  have hm0 : 0 ≤ m := le_min hz hr
  have h1 : Real.exp m ≤ 1 + m * Real.exp m := by
    have h := Real.add_one_le_exp (-m)
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos m).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have h2 : Real.exp m ≤ Real.exp 1 * Real.exp (r / (r + 1) * z) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : r / (r + 1) * m ≤ r / (r + 1) * z :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h4 : m - r / (r + 1) * m = m / (r + 1) := by field_simp; ring
    have h5 : m / (r + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [min_le_right z r]
    linarith
  calc Real.exp m ≤ 1 + m * Real.exp m := h1
    _ ≤ 1 + r * (Real.exp 1 * Real.exp (r / (r + 1) * z)) := by
        gcongr
        exact min_le_right _ _
    _ = _ := by ring

lemma information_nonneg {K n : ℕ} {α : Type*} [DecidableEq α] [Fintype α] (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (u : α → ℝ) : 0 ≤ NAP.information g ℓ h u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (NAP.batchCount_nonneg g h j c) (sq_nonneg _))

lemma measurable_information_hist {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (g : Grid K) (ℓ : ℕ) (μ : α → ℝ) :
    Measurable fun ω' : ℕ → Round Unit α ℝ ↦ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ := by
  have h := NAP.measurable_information (n := g.t ℓ) g ℓ (u := fun _ ↦ μ) fun c ↦ measurable_const
  exact h.comp (IT.measurable_hist (g.t ℓ))

/-- [INC-P015, Lemma `lem:noise`(iv)] The exponential moments of the noise. -/
theorem noise_exp_moment {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {x : ℝ} (_hx : 1 < x) (g : Grid (Fintype.card α)) (_hg : Tendsto g.ratio atTop (nhds x))
    (e : Fin (Fintype.card α) ≃ α) {β ω : ℕ → ℝ} (_hs : NAP.IsSchedule x β ω)
    {μ : α → ℝ} (_hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun ω' ↦ Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ))
        (trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ∧
      ∫ ω', Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        (1 - θ) ^ (-((Fintype.card α : ℝ) * ℓ / 2))) ∧
    ∀ r : ℝ, 0 ≤ r →
      ∫ ω', Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) r)
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        1 + Real.exp 1 * r * (r + 1) ^ ((Fintype.card α : ℝ) * ℓ / 2) := by
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  have hZm := measurable_information_hist g ℓ μ
  have h1 : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun ω' ↦ Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)) P ∧
      ∫ ω', Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) ∂P ≤
        (1 - θ) ^ (-((Fintype.card α : ℝ) * ℓ / 2)) := fun θ hθ ↦ by
    have h := lintegral_exp_information_le e g β ω μ ℓ hθ
    have hm : Measurable fun ω' : ℕ → Round Unit α ℝ ↦
        Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) := (hZm.const_mul θ).exp
    refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg (by linarith [hθ.2]) _) h
  refine ⟨h1, fun r hr ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr0
  · simp [min_eq_right (information_nonneg g ℓ _ μ)]
  have hr1 : 0 < r + 1 := by linarith
  have hθ : r / (r + 1) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one hr1]; linarith⟩
  obtain ⟨hi, hle⟩ := h1 _ hθ
  have hpow : (1 - r / (r + 1)) ^ (-((Fintype.card α : ℝ) * ℓ / 2)) =
      (r + 1) ^ ((Fintype.card α : ℝ) * ℓ / 2) := by
    rw [show 1 - r / (r + 1) = (r + 1)⁻¹ by field_simp; ring, Real.inv_rpow hr1.le,
      Real.rpow_neg hr1.le, inv_inv]
  rw [hpow] at hle
  calc ∫ ω', Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) r) ∂P
      ≤ ∫ ω', (1 + Real.exp 1 * r *
          Real.exp (r / (r + 1) * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          ((integrable_const _).add (hi.const_mul _))
          (ae_of_all _ fun ω' ↦ exp_min_le (information_nonneg g ℓ _ μ) hr)
    _ = 1 + Real.exp 1 * r *
          ∫ ω', Real.exp (r / (r + 1) * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) ∂P := by
        rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
        simp
    _ ≤ _ := by gcongr

end Incognita.P015
