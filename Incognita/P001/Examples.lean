/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.MainTheorem
public import LMLExplore.Probability.Distributions.Bernoulli

/-! # P001, `cor:examples`: the constant for bounded, Bernoulli and Gaussian rewards

The five limits of [INC-P001, Corollary `cor:examples`], from `tendsto_minimaxRegret`: each class is
regular with the announced variance.

* `isRegular_of_bernoulli`: a class of laws on `[a, b]` that contains the laws
  `p δ_b + (1 - p) δ_a`, `p ≤ 1/2`, is regular with variance `(b - a)/2`. (R1) is Popoviciu's
  inequality and Hoeffding's lemma (`intervalLaws_subset_subGaussClass`). For (R2), the exponential
  family through `(δ_a + δ_b)/2` stays in the class on the side `θ ≤ 0`
  (`exists_expFamily_eq_bernoulliMeasure`).
* `examples_interval`, `examples_bernoulli`, `examples_bernoulli_half`: from this lemma, on one side
  of the family as in the paper's case of the Bernoulli laws of mean at most `1/2`.
* `examples_unitLaws`: the laws on `[0, 1]` (`isRegular_unitLaws`).
* `examples_gaussian`: the Gaussian laws (`isRegular_gaussian`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits

/-- The laws on `[a, b]` lie in `𝒞(a, b, (b - a)/2, (b - a)/2)`: Popoviciu's inequality for the
variance, Hoeffding's lemma for the sub-Gaussian bound [INC-P001, proof of the upper bounds of
`cor:examples`]. For `[0, 1]` this is `unitLaws_subset_subGaussClass`. -/
lemma intervalLaws_subset_subGaussClass (a b : ℝ) :
    {Q : Measure ℝ | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc a b} ⊆
      subGaussClass a b ((b - a) / 2) ((b - a) / 2) := by
  rintro Q ⟨hQ, hQab⟩
  refine ⟨hQ, integral_id_mem_Icc_of_ae_mem_Icc hQab, ?_, ?_⟩
  · have hmem : MemLp id 2 Q := memLp_of_bounded hQab aestronglyMeasurable_id 2
    rw [← hmem.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (variance_le_sq_of_bounded hQab aemeasurable_id)
  · refine (hasSubgaussianMGF_of_mem_Icc (X := id) aemeasurable_id hQab).mono (le_of_eq ?_)
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sq_nonneg _)]
    simp [div_pow]

/-- The law `p δ_b + (1 - p) δ_a` is a law on `[a, b]`. -/
lemma bernoulliMeasure_mem_intervalLaws {a b : ℝ} (hab : a ≤ b) (p : I) :
    bernoulliMeasure b a p ∈
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc a b} :=
  ⟨inferInstance, Set.uIcc_of_ge hab ▸ LMLExplore.ae_mem_uIcc_bernoulliMeasure b a p⟩

/-- **The two-point exponential family** [INC-P001, proof of the lower bounds of `cor:examples`]:
the tilt by `e^{θ x}` of `(δ_a + δ_b)/2` is `p δ_b + (1 - p) δ_a` with
`p = e^{θ b}/(e^{θ a} + e^{θ b})`, which is at most `1/2` for `θ ≤ 0`. -/
lemma exists_expFamily_eq_bernoulliMeasure {a b : ℝ} (hab : a ≤ b) {p₀ : I} (hp₀ : (p₀ : ℝ) = 1 / 2)
    (θ : ℝ) : ∃ p : I, (θ ≤ 0 → (p : ℝ) ≤ 1 / 2) ∧
      (bernoulliMeasure b a p₀).expFamily id θ = bernoulliMeasure b a p := by
  rw [Measure.expFamily_def, tilted_bernoulliMeasure]
  refine ⟨_, fun hθ ↦ ?_, rfl⟩
  have : Real.exp (θ * b) ≤ Real.exp (θ * a) := Real.exp_le_exp.2 (by nlinarith)
  simp only [hp₀, id]
  rw [div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- **A regular class of bounded laws** [INC-P001, proof of `cor:examples`]: a class of laws on
`[a, b]` that contains `p δ_b + (1 - p) δ_a` for `p ≤ 1/2` is regular with variance `(b - a)/2`. -/
lemma isRegular_of_bernoulli {a b : ℝ} (hab : a < b) {C : Set (Measure ℝ)}
    (hC : C ⊆ {Q : Measure ℝ | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc a b})
    (hC' : ∀ p : I, (p : ℝ) ≤ 1 / 2 → bernoulliMeasure b a p ∈ C) :
    IsRegular C ((b - a) / 2) := by
  refine ⟨⟨by linarith, a, b, _, hab, le_rfl, hC.trans (intervalLaws_subset_subGaussClass a b)⟩,
    fun σ₀ hσ₀ hσ₀' ↦ ?_⟩
  set p₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hint : ∀ f : ℝ → ℝ, Integrable f (bernoulliMeasure b a p₀) :=
    integrable_bernoulliMeasure b a p₀
  have hmem := bernoulliMeasure_mem_intervalLaws hab.le p₀
  refine ⟨_, hC' p₀ le_rfl, hmem.1, hint _, ?_, Or.inl ⟨?_, 1, one_pos,
    Or.inr (Or.inl fun θ hθ ↦ ?_)⟩⟩
  · have hL2 : MemLp id 2 (bernoulliMeasure b a p₀) :=
      memLp_of_bounded hmem.2 aestronglyMeasurable_id 2
    rw [← hL2.ofReal_variance_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [variance_eq_integral aemeasurable_id, integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp only [id, smul_eq_mul, p₀]
    nlinarith
  · simp
  · obtain ⟨p, hp, h⟩ := exists_expFamily_eq_bernoulliMeasure hab.le (p₀ := p₀) rfl θ
    rw [h]
    exact hC' p (hp hθ.2)

/-- [INC-P001, Corollary `cor:examples`, rewards in `[a, b]`]
For every `K ≥ 2` and `a < b`, `lim_T R⋆_K(T) / √T = (b - a) V_K / 2` for the rewards in
`[a, b]`. -/
theorem examples_interval
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b : ℝ} (hab : a < b) :
    (∀ c < ENNReal.ofReal ((b - a) / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
              ∀ᵐ x ∂Q, x ∈ Set.Icc a b}) T) ∧
    (∀ c > ENNReal.ofReal ((b - a) / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
              ∀ᵐ x ∂Q, x ∈ Set.Icc a b}) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) :=
  tendsto_minimaxRegret
    (isRegular_of_bernoulli hab subset_rfl fun p _ ↦ bernoulliMeasure_mem_intervalLaws hab.le p)

/-- [INC-P001, Corollary `cor:examples`, rewards in `[0, 1]`]
For every `K ≥ 2`, `lim_T R⋆_K(T) / √T = V_K / 2` for the rewards in `[0, 1]`. -/
theorem examples_unitLaws
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    (∀ c < ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            Incognita.BatchedBandits.unitLaws) T) ∧
    (∀ c > ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            Incognita.BatchedBandits.unitLaws) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) :=
  tendsto_minimaxRegret isRegular_unitLaws

/-- [INC-P001, Corollary `cor:examples`, Bernoulli rewards]
For every `K ≥ 2`, `lim_T R⋆_K(T) / √T = V_K / 2` for Bernoulli rewards. -/
theorem examples_bernoulli
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    (∀ c < ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) T) ∧
    (∀ c > ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  have h := isRegular_of_bernoulli zero_lt_one
    (C := Set.range fun p : I ↦ bernoulliMeasure (1 : ℝ) 0 p)
    (Set.range_subset_iff.2 (bernoulliMeasure_mem_intervalLaws zero_le_one)) fun p _ ↦ ⟨p, rfl⟩
  rw [sub_zero] at h
  exact tendsto_minimaxRegret h

/-- [INC-P001, Corollary `cor:examples`, Bernoulli rewards of mean at most `1/2`]
For every `K ≥ 2`, `lim_T R⋆_K(T) / √T = V_K / 2` for the Bernoulli rewards of mean at most
`1/2`. -/
theorem examples_bernoulli_half
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    (∀ c < ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ p : unitInterval, (p : ℝ) ≤ 1 / 2 ∧
              ν = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p}) T) ∧
    (∀ c > ENNReal.ofReal (1 / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ p : unitInterval, (p : ℝ) ≤ 1 / 2 ∧
              ν = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p}) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  have h := isRegular_of_bernoulli zero_lt_one
    (C := {ν | ∃ p : I, (p : ℝ) ≤ 1 / 2 ∧ ν = bernoulliMeasure (1 : ℝ) 0 p})
    (by rintro _ ⟨p, -, rfl⟩; exact bernoulliMeasure_mem_intervalLaws zero_le_one p)
    fun p hp ↦ ⟨p, hp, rfl⟩
  rw [sub_zero] at h
  exact tendsto_minimaxRegret h

/-- [INC-P001, Corollary `cor:examples`, Gaussian rewards]
For every `K ≥ 2`, `a < b` and `σ̄ > 0`, `lim_T R⋆_K(T) / √T = σ̄ V_K` for the Gaussian
rewards `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄`. -/
theorem examples_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
              ν = ProbabilityTheory.gaussianReal μ v}) T) ∧
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
              ν = ProbabilityTheory.gaussianReal μ v}) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) :=
  tendsto_minimaxRegret (isRegular_gaussian hab hσ)

end Incognita.P001
