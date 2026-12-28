/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerConstant
public import Incognita.P009.LowerSegment
public import Incognita.P009.WitnessesLower

/-! # P009, `thm:main`: the lower bounds with a known horizon

Proofs of the frozen statements `lower_bound` and `uniformClass_eq_empty` [INC-P009, Theorem
`thm:main`(i)] and `lower_bound_third` [INC-P009, Theorem `thm:main`(ii)], with exactly their types,
from `lower_segment` [INC-P009, Theorem `thm:lower`(i)] on a segment of the parameter set.

* `IsParameterSet.exists_segment`: a parameter set contains a segment `[ϑ₀ - 4w₀, ϑ₀ + w₀]`.
* `toReal_expFamilyKinf_pos`: `𝒦_a > 0` for a sub-optimal arm.
* `le_div_kinf_add_one_of_mul_sub_one_le`: `𝒦_a (N - 1) ≤ X` gives `N ≤ X / 𝒦_a + 1`.
* `eventually_class_lt_lower`: for `c < -3/2`, the class bound is below the lower bound.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

/-- A parameter set contains a segment `[ϑ₀ - 4w₀, ϑ₀ + w₀]`, `w₀ > 0`. -/
lemma _root_.Incognita.StochasticBandits.IsParameterSet.exists_segment {𝔪 : Measure ℝ} {A : Set ℝ}
    (hA : IsParameterSet 𝔪 A) : ∃ ϑ₀ w₀ : ℝ, 0 < w₀ ∧ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A := by
  rcases hA with ⟨a₁, a₂, h, rfl, -⟩ | ⟨-, rfl⟩
  · exact ⟨a₁ + 4 * ((a₂ - a₁) / 5), (a₂ - a₁) / 5, by linarith,
      Icc_subset_Icc (by linarith) (by linarith)⟩
  · exact ⟨0, 1, one_pos, subset_univ _⟩

/-- `𝒦_a > 0` for a sub-optimal arm `a` of an instance with parameters in a parameter set. -/
lemma toReal_expFamilyKinf_pos {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {A : Set ℝ}
    (hA : IsParameterSet 𝔪 A) {α : Type*} [Finite α] {θ : α → ℝ} (hθ : ∀ k, θ k ∈ A) {a : α}
    (ha : θ a < ⨆ k, θ k) : 0 < (expFamilyKinf 𝔪 θ a).toReal := by
  have : Nonempty α := ⟨a⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hsup : (⨆ k, θ k) ∈ A := hj ▸ hθ j
  have hconn : OrdConnected A := by
    rcases hA with ⟨a₁, a₂, -, rfl, -⟩ | ⟨-, rfl⟩
    exacts [ordConnected_Icc, ordConnected_univ]
  have hJ := (hconn.out (hθ a) hsup).trans hA.subset_interior
  obtain ⟨h0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 ha.le hJ rfl rfl
  rw [expFamilyKinf_eq_klDiv h𝔪 (hA.subset_interior (hθ a)) (hA.subset_interior hsup)]
  refine lt_of_lt_of_le ?_ (hquad _ (left_mem_Icc.2 ha.le) _ (right_mem_Icc.2 ha.le)).1
  have : 0 < (⨆ k, θ k) - θ a := by linarith
  positivity

/-- For a sub-optimal arm `a` of an instance with parameters in a parameter set,
`𝒦_a (N - 1) ≤ X` gives `N ≤ X / 𝒦_a + 1`. -/
lemma le_div_kinf_add_one_of_mul_sub_one_le {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : IsParameterSet 𝔪 A) {α : Type*} [Finite α] {θ : α → ℝ} (hθ : ∀ k, θ k ∈ A)
    {a : α} (ha : θ a < ⨆ k, θ k) {N X : ℝ} (h : (expFamilyKinf 𝔪 θ a).toReal * (N - 1) ≤ X) :
    N ≤ X / (expFamilyKinf 𝔪 θ a).toReal + 1 := by
  rwa [← sub_le_iff_le_add, le_div_iff₀ (toReal_expFamilyKinf_pos h𝔪 hA hθ ha), mul_comm]

/-- A horizon above `e^x` has `log T ≥ x`. -/
lemma le_log_of_ceil_exp_le {x : ℝ} {T : ℕ} (h : ⌈Real.exp x⌉₊ ≤ T) : x ≤ Real.log T :=
  (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (Nat.ceil_le.1 h))).2 (Nat.ceil_le.1 h)

/-- For `c < -3/2`, the bound of the class `𝒰_c` is eventually below the lower bound of
[INC-P009, Theorem `thm:main`(i)], by more than `1`. -/
lemma eventually_class_lt_lower {c : ℝ} (hc : c < -3 / 2) (C C₁ : ℝ) :
    ∀ᶠ T : ℕ in atTop, Real.log T + c * Real.log (Real.log T) + C <
      Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - C₁ - 1 := by
  have hd : 0 < -3 / 2 - c := by linarith
  have h1 : ∀ᶠ y : ℝ in atTop, Real.log y + (C + C₁ + 1) < (-3 / 2 - c) * y := by
    have ho := Real.isLittleO_log_id_atTop.add
      (Asymptotics.isLittleO_const_id_atTop (C + C₁ + 1))
    filter_upwards [ho.bound (half_pos hd), eventually_gt_atTop 0] with y hy hy0
    rw [Real.norm_eq_abs, id, Real.norm_of_nonneg hy0.le] at hy
    have := (le_abs_self _).trans hy
    nlinarith [mul_pos hd hy0]
  have h2 : Tendsto (fun T : ℕ ↦ Real.log (Real.log (T : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h2.eventually h1] with T hT
  linarith

end Incognita.P009

/-- [INC-P009, Theorem `thm:main`(i), lower bound] Proof of the frozen statement
`Incognita.Statements.P009.lower_bound`: `lower_segment` on a segment of the parameter set. -/
theorem Incognita.P009.lower_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) :
    ∃ C₁ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ θ : α → ℝ, (∀ k, θ k ∈ A) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - C₁ - ε) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) := by
  obtain ⟨ϑ₀, w₀, hw₀, hseg⟩ := hA.exists_segment
  obtain ⟨vm, hvm⟩ : ∃ vm, sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm :=
    ⟨_, rfl⟩
  obtain ⟨vp, hvp⟩ : ∃ vp, sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp :=
    ⟨_, rfl⟩
  refine ⟨Real.log (8 / (0.0526 * Real.exp (-10.98 - 4.2 * (vp / vm)) /
    (vp / vm * (1 + 2 * (vp / vm)) ^ (1.1 : ℝ)) * vm * w₀ ^ 2 * Real.exp (-(vp * w₀ ^ 2 / 2)) /
      (64 * √2 * Real.exp 4))), fun α _ _ _ _ _ ↦ ?_⟩
  obtain ⟨LE, hLE⟩ := lower_segment (α := α) vm vp w₀ hw₀
  refine ⟨⌈Real.exp LE⌉₊, fun T hT alg ε hε ↦ ?_⟩
  obtain ⟨θ, hθ, a, ha, h⟩ := hLE 𝔪 h𝔪 A hA ϑ₀ hseg hvm hvp T (le_log_of_ceil_exp_le hT) alg ε hε
  refine ⟨θ, fun k ↦ hseg (hθ k), a, ha, ?_⟩
  intro _
  rw [← le_sub_iff_add_le,
    div_le_iff₀' (toReal_expFamilyKinf_pos h𝔪 hA (fun k ↦ hseg (hθ k)) ha)]
  exact h

/-- [INC-P009, Theorem `thm:main`(ii), lower bound] Proof of the frozen statement
`Incognita.Statements.P009.lower_bound_third`: `lower_segment` on `[-4, 1]` for the Gaussian family,
with `C_LB ≤ 31` (`lower_constant_gaussian`). -/
theorem Incognita.P009.lower_bound_third {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ θ : α → ℝ, ∃ a, θ a < (⨆ k, θ k) ∧
        (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - 31 - ε) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) := by
  obtain ⟨⟨_, _, h𝔪, hA⟩, h1, hseg, hvm, hvp⟩ := gaussian_segment_hyps
  obtain ⟨LE, hLE⟩ := lower_segment (α := α) 1 1 1 h1
  have hC := lower_constant_gaussian
  refine ⟨⌈Real.exp LE⌉₊, fun T hT alg ε hε ↦ ?_⟩
  obtain ⟨θ, hθ, a, ha, h⟩ := hLE _ h𝔪 _ hA 0 hseg hvm hvp T (le_log_of_ceil_exp_le hT) alg ε hε
  refine ⟨θ, a, ha, ?_⟩
  rw [← le_sub_iff_add_le,
    div_le_iff₀' (toReal_expFamilyKinf_pos h𝔪 hA (fun k ↦ hseg (hθ k)) ha)]
  exact le_trans (by dsimp only at hC ⊢; linarith) h

/-- [INC-P009, Theorem `thm:main`(i), "in particular", `𝒰_c = ∅` for `c < -3/2`] Proof of the frozen
statement `Incognita.Statements.P009.uniformClass_eq_empty`: the bound of `𝒰_c` contradicts
`lower_bound` at a large horizon. -/
theorem Incognita.P009.uniformClass_eq_empty {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {c : ℝ} (hc : c < -3 / 2) :
    Incognita.StochasticBandits.uniformClass (α := α) 𝔪 A c = ∅ := by
  obtain ⟨_⟩ := nonempty_fintype α
  refine eq_empty_of_forall_notMem fun π ⟨C, T₀, _, hπ⟩ ↦ ?_
  obtain ⟨C₁, hC₁⟩ := lower_bound 𝔪 h𝔪 hA
  obtain ⟨T₁, hT₁⟩ := hC₁ α
  obtain ⟨T, ⟨hTc, hT0⟩, hT1⟩ := (((eventually_class_lt_lower hc C C₁).and
    (eventually_ge_atTop T₀)).and (eventually_ge_atTop T₁)).exists
  obtain ⟨θ, hθ, a, ha, h⟩ := hT₁ T hT1 (π T) 1 one_pos
  have : IsMarkovKernel (StochasticBandits.expFamilyBandit 𝔪 θ) :=
    StochasticBandits.isMarkovKernel_expFamilyBandit fun k ↦
      interior_subset (hA.subset_interior (hθ k))
  have h1 := h.trans (hπ T hT0 θ hθ a ha)
  rw [add_le_add_iff_right,
    div_le_div_iff_of_pos_right (toReal_expFamilyKinf_pos h𝔪 hA hθ ha)] at h1
  linarith
