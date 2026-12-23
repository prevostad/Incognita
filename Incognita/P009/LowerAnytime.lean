/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerBlocks
public import Incognita.P009.LowerBound
public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009: the lower bounds for anytime learners

Proofs of the frozen statements `lower_segment_anytime`, `lower_segment_anytime_third` [INC-P009,
Theorem `thm:lower`(ii), (iii)], `lower_bound_anytime`, `uniformClassAnytime_eq_empty`,
`lower_bound_anytime_third` [INC-P009, Theorem `thm:main`(iii), (iv)] and `ucbC_not_uniform`
[INC-P009, Proposition `prop:fixed`(ii)], with exactly their types.

* `eventually_anytime_budget_conditions`: the condition (G1) of the paper on `T`.
* `exists_anytime_threshold`: the third-order lower bound for anytime learners on a segment, for
  every family; both parts of `thm:lower` follow from it.
* `anytime_constant_gaussian`: its constant is at most `32` for the Gaussian family.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

/-- The condition (G1) [INC-P009, proof of Theorem `thm:lower`(iii)]: for `L = log T` large and
every `l = log t ∈ [L / 2, L]`, the budget `l - (1/2) log l - log log L - d - η` is in
`[l / 2, L - 1]` for every `η ∈ [0, 1]`. -/
lemma eventually_anytime_budget_conditions (d k : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L ∧ k ≤ Real.log L ∧ ∀ l ∈ Icc (L / 2) L,
      1 / 2 * Real.log l + Real.log (Real.log L) + d + 1 ≤ l / 2 ∧
      1 ≤ 1 / 2 * Real.log l + Real.log (Real.log L) + d := by
  have h1 : Tendsto (fun L : ℝ ↦ L / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [h1.eventually (eventually_budget_conditions (d + 1) 0 k), eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1 - d)]
    with L ⟨h2, h3, h4, _⟩ hL h5
  have h6 : Real.log L = Real.log (L / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h7 : Real.log (Real.log L) ≤ Real.log (L / 2) := by
    refine Real.log_le_log (by linarith) ?_
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < L / 2)
    linarith
  have h8 : 0 ≤ Real.log (Real.log (L / 2)) := Real.log_nonneg h2
  refine ⟨by linarith, by linarith, fun l hl ↦ ?_⟩
  have h9 : Real.log (L / 2) ≤ Real.log l := Real.log_le_log (by positivity) hl.1
  have h10 : Real.log l ≤ Real.log L := Real.log_le_log (by linarith [hl.1]) hl.2
  simp only [Function.comp_apply] at h5
  exact ⟨by linarith [hl.1], by linarith⟩

/-- For a round `t ≥ √T`, `log t ≥ (log T) / 2`. -/
lemma half_log_le_log {T t : ℕ} (hT : 0 < T) (ht : √(T : ℝ) ≤ t) :
    Real.log T / 2 ≤ Real.log t := by
  have h : (0 : ℝ) < T := by exact_mod_cast hT
  rw [← Real.log_sqrt h.le]
  exact Real.log_le_log (Real.sqrt_pos.2 h) ht

/-- **The third-order lower bound for anytime learners on a segment**, for every family: the proof
of [INC-P009, Theorem `thm:lower`(iii)] does not use the Gaussian family. With
`q = 3200 √2 e⁴ log 2 / (c'_E(r) v₋ w₀²)`, no anytime learner has
`𝒦_a (E N_a(t) - 1) ≤ log t - (1/2) log log t - log log log T - log q - v₊ w₀² / 2 - ε` at every
round `t ∈ [√T, T]`, even on the only instances whose arms `i₁`, `i₂` differ by at most `w₀`. -/
lemma exists_anytime_threshold (α : Type*) [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (vm vp w₀ : ℝ) (hw₀ : 0 < w₀) :
    let r := vp / vm
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    let q := 3200 * √2 * Real.exp 4 * Real.log 2 / (cE' * vm * w₀ ^ 2)
    ∃ LA : ℝ, ∀ (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪], (∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) →
      ∀ A : Set ℝ, IsParameterSet 𝔪 A → ∀ ϑ₀ : ℝ, Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A →
      sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm →
      sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp →
      ∀ i₁ i₂ : α, i₁ ≠ i₂ → ∀ T : ℕ, LA ≤ Real.log T → ∀ alg : Algorithm Unit α ℝ,
      ∀ ε : ℝ, 0 < ε → ¬ ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
        ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) → |θ i₁ - θ i₂| ≤ w₀ →
        ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
          (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
              Real.log t - 1 / 2 * Real.log (Real.log t) - Real.log (Real.log (Real.log T)) -
                (Real.log q + vp * w₀ ^ 2 / 2) - ε := by
  intro r cE' q
  obtain ⟨_⟩ := nonempty_fintype α
  -- `v₋ > 0` and `v₋ ≤ v₊`, otherwise there is no segment
  by_cases hv : 0 < vm ∧ vm ≤ vp
  swap
  · refine ⟨0, fun 𝔪 _ _ h𝔪 A hA ϑ₀ hseg hvm hvp ↦ (hv ?_).elim⟩
    have hJ := hseg.trans hA.subset_interior
    have h1 := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp (t := ϑ₀) ⟨by linarith, by linarith⟩
    exact ⟨(sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 (by linarith) hJ hvm hvp).1,
      h1.1.trans h1.2⟩
  -- there are two arms, otherwise nothing to prove
  rcases subsingleton_or_nontrivial α with hα | hα
  · exact ⟨0, fun 𝔪 _ _ _ A _ ϑ₀ _ _ _ i₁ i₂ hi ↦ (hi (Subsingleton.elim _ _)).elim⟩
  obtain ⟨hvm0, hvmp⟩ := hv
  have hvp0 : 0 < vp := hvm0.trans_le hvmp
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr0 : 0 < r := div_pos hvp0 hvm0
  have hcE0 : 0 < cE' := by positivity
  have hq0 : 0 < q := by positivity
  have hqe : q * (cE' * vm * w₀ ^ 2) = 3200 * √2 * Real.exp 4 * Real.log 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hK2 : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card (α := α)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2)) = k := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [← hk]; positivity
  obtain ⟨cX, hcX⟩ : ∃ cX, vm * w₀ ^ 2 * (3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
      Real.exp (-(5 * r)) / √r) / (64 * √2 * Real.exp 4) = cX := ⟨_, rfl⟩
  have hcX0 : 0 < cX := by rw [← hcX]; positivity
  -- the threshold
  obtain ⟨LA, hLA⟩ := eventually_atTop.1 (((eventually_stage_conditions hr0 hvm0 hw₀ hk0
    (sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))})).and
    (eventually_explosion_gt hvm0 hw₀ hcX0 (q := q * Real.exp (-1)) (by positivity) hk0)).and
    ((eventually_anytime_budget_conditions (Real.log q) k).and (eventually_ge_atTop 96)))
  refine ⟨LA, fun 𝔪 _ _ h𝔪 A hA ϑ₀ hseg hvm hvp i₁ i₂ hi T hT alg ε hε hcl ↦ ?_⟩
  obtain ⟨⟨hcond, hE3⟩, ⟨hl1, hkl, hbud⟩, hL96⟩ := hLA _ hT
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp only [h, Nat.cast_zero, Real.log_zero] at hL96; linarith
    · exact h
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hT3 : 3 ≤ T := by
    have h1 := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT0] at h1
    exact_mod_cast (by linarith : (3 : ℝ) ≤ T)
  have hη0 : 0 < min ε 1 := lt_min hε one_pos
  have hη1 := min_le_right ε 1
  have hlog : ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
      (0 : ℝ) < t ∧ Real.log t ∈ Icc (Real.log T / 2) (Real.log T) := fun t ht1 ht2 ↦ by
    have ht0 : (0 : ℝ) < t := (Real.sqrt_pos.2 hT0).trans_le ht1
    exact ⟨ht0, half_log_le_log hTpos ht1, Real.log_le_log ht0 (by exact_mod_cast ht2)⟩
  -- the budget left by the class bound at the round `t`
  refine not_class_bound_anytime h𝔪 hw₀ hvm hvp hA hseg hi alg hT3 rfl rfl rfl hcE0 hq0 hqe hcX
    hcX0.le hk hk0 hL96 hl1 hkl hcond hE3
    (B := fun t ↦ Real.log t - 1 / 2 * Real.log (Real.log t) - Real.log (Real.log (Real.log T)) -
      Real.log q - min ε 1)
    (fun t ht1 ht2 ↦ by linarith [(hbud _ (hlog t ht1 ht2).2).1])
    (fun t ht1 ht2 ↦ by linarith [(hbud _ (hlog t ht1 ht2).2).2, (hlog t ht1 ht2).2.2])
    (fun t ht1 ht2 ↦ ?_)
    fun t ht1 ht2 θ hθ hθ' _ a ha ↦ (hcl t ht1 ht2 θ hθ hθ' a ha).trans ?_
  · obtain ⟨ht0, hl⟩ := hlog t ht1 ht2
    have hl0 : 0 < Real.log t := by linarith [hl.1]
    have hsq : √(Real.log t) = Real.exp (1 / 2 * Real.log (Real.log t)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl0, mul_comm]
    calc q * √(Real.log t) * Real.log (Real.log T) / t
        = Real.exp (Real.log q + 1 / 2 * Real.log (Real.log t) +
            Real.log (Real.log (Real.log T)) - Real.log t) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hq0, ← hsq,
            Real.exp_log (by linarith), Real.exp_log ht0]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · linarith [min_le_left ε 1]

/-- The constant of `exists_anytime_threshold` for the Gaussian family (`v₋ = v₊ = w₀ = 1`) is at
most `32` [INC-P009, proof of Theorem `thm:lower`(iii), Goal]. -/
lemma anytime_constant_gaussian :
    Real.log (3200 * √2 * Real.exp 4 * Real.log 2 /
      (0.0526 * Real.exp (-10.98 - 4.2 * (1 / 1)) / (1 / 1 * (1 + 2 * (1 / 1)) ^ (1.1 : ℝ)) * 1 *
        1 ^ 2)) + 1 * 1 ^ 2 / 2 ≤ 32 := by
  have hcE := mixture_constants_gaussian.2
  simp only [div_one, one_pow, mul_one, one_mul] at hcE ⊢
  generalize 0.0526 * Real.exp (-10.98 - 4.2) / (1 + 2) ^ (1.1 : ℝ) = cE at hcE ⊢
  have hcE0 : 0 < cE := lt_of_lt_of_le (by norm_num) hcE
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt : √2 ≤ 1.41422 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h27 : (5.32e11 : ℝ) ≤ Real.exp 27 := by
    calc (5.32e11 : ℝ) ≤ 2.7182818283 ^ 27 := by norm_num
      _ ≤ Real.exp 1 ^ 27 := by gcongr; exact Real.exp_one_gt_d9.le
      _ = Real.exp 27 := by rw [← Real.exp_natCast_mul]; norm_num
  have h05 : 1.5 ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
  have h31 : Real.exp 31.5 = Real.exp 27 * Real.exp 0.5 * Real.exp 4 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 : 3200 * √2 * Real.log 2 ≤ Real.exp 27 * Real.exp 0.5 * cE := by
    calc 3200 * √2 * Real.log 2 ≤ 3200 * 1.41422 * 0.6931471808 := by
          gcongr; exact Real.log_two_lt_d9.le
      _ ≤ 5.32e11 * 1.5 * 4.0e-9 := by norm_num
      _ ≤ Real.exp 27 * Real.exp 0.5 * cE := by gcongr
  have h2 : Real.log (3200 * √2 * Real.exp 4 * Real.log 2 / cE) ≤ 31.5 := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hcE0, h31]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos 4).le]
  linarith

end Incognita.P009

/-- [INC-P009, Theorem `thm:lower`(ii)] Proof of the frozen statement
`Incognita.Statements.P009.lower_segment_anytime`: for `c < -1/2`, the class bound is below the
third-order bound of `exists_anytime_threshold` on `[√T, T]`, for `T` large. -/
theorem Incognita.P009.lower_segment_anytime {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (c C : ℝ) (hc : c < -1 / 2)
    (vm vp w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ L₂ : ℝ, ∀ (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪],
      (∀ x : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ x) →
      ∀ A : Set ℝ, Incognita.StochasticBandits.IsParameterSet 𝔪 A →
      ∀ ϑ₀ : ℝ, Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A →
      sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm →
      sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp →
      ∀ T : ℕ, L₂ ≤ Real.log T → ∀ alg : Learning.Algorithm Unit α ℝ,
        ¬ ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
          ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
          ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
          ∀ a, θ a < (⨆ k, θ k) →
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
                (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                  ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                    (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
              Real.log t + c * Real.log (Real.log t) + C := by
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  obtain ⟨LA, hLA⟩ := exists_anytime_threshold α vm vp w₀ hw₀
  generalize Real.log _ + vp * w₀ ^ 2 / 2 = d at hLA
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_class_lt_lower (c := c - 1) (by linarith)
    (C - (c + 1 / 2) * Real.log 2) d)
  refine ⟨max LA (max 1 (Real.log T₁)), fun 𝔪 _ _ h𝔪 A hA ϑ₀ hseg hvm hvp T hT alg hcl ↦ ?_⟩
  obtain ⟨hTA, hT1, hTT₁⟩ := by simpa only [max_le_iff] using hT
  have hT0 : 0 < T := Nat.pos_of_ne_zero fun h ↦ by norm_num [h] at hT1
  have hTT : T₁ ≤ T := by
    rcases Nat.eq_zero_or_pos T₁ with h | h
    · omega
    · exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast h) (by exact_mod_cast hT0)).1 hTT₁
  refine hLA 𝔪 h𝔪 A hA ϑ₀ hseg hvm hvp i₁ i₂ hi T hTA alg 1 one_pos
    fun t ht1 ht2 θ hθ _ _ a ha ↦ (hcl t ht1 ht2 θ hθ a ha).trans ?_
  have h1 := hT₁ T hTT
  have h2 : Real.log (Real.log T) - Real.log 2 ≤ Real.log (Real.log t) := by
    rw [← Real.log_div (by linarith) two_ne_zero]
    exact Real.log_le_log (by linarith) (half_log_le_log hT0 ht1)
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ -1 / 2 - c)]

/-- [INC-P009, Theorem `thm:lower`(iii)] Proof of the frozen statement
`Incognita.Statements.P009.lower_segment_anytime_third`: `exists_anytime_threshold` on `[-4, 1]` for
the Gaussian family, with `anytime_constant_gaussian`. The instance `Nontrivial α` of the frozen
type is not used (it follows from `i₁ ≠ i₂`). -/
@[nolint unusedArguments]
theorem Incognita.P009.lower_segment_anytime_third {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₃ : ℕ, ∀ i₁ i₂ : α, i₁ ≠ i₂ → ∀ T : ℕ, T₃ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧
        ∃ θ : α → ℝ, |θ i₁ - θ i₂| ≤ 1 ∧ ∃ a, θ a < (⨆ k, θ k) ∧
          -Real.log (Real.log (Real.log T)) - 32 - ε ≤
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit
                    (ProbabilityTheory.gaussianReal 0 1) θ))) - 1) -
              Real.log t + 1 / 2 * Real.log (Real.log t) := by
  obtain ⟨⟨_, _, h𝔪, hA⟩, h1, hseg, hvm, hvp⟩ := gaussian_segment_hyps
  obtain ⟨LA, hLA⟩ := exists_anytime_threshold α 1 1 1 h1
  refine ⟨⌈Real.exp LA⌉₊, fun i₁ i₂ hi T hT alg ε hε ↦ ?_⟩
  by_contra! hne
  refine hLA _ h𝔪 _ hA 0 hseg hvm hvp i₁ i₂ hi T (le_log_of_ceil_exp_le hT) alg ε hε
    fun t ht1 ht2 θ _ hθ _ a ha ↦ ?_
  have h2 := hne t ht1 ht2 θ hθ a ha
  have h3 := anytime_constant_gaussian
  linarith

/-- [INC-P009, Theorem `thm:main`(iii), lower bound] Proof of the frozen statement
`Incognita.Statements.P009.lower_bound_anytime`: `lower_segment_anytime` on a segment of the
parameter set. -/
theorem Incognita.P009.lower_bound_anytime {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A)
    {c : ℝ} (hc : c < -1 / 2) (C : ℝ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧ ∃ θ : α → ℝ, (∀ k, θ k ∈ A) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        (Real.log t + c * Real.log (Real.log t) + C) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 <
          ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) := by
  obtain ⟨ϑ₀, w₀, hw₀, hseg⟩ := hA.exists_segment
  obtain ⟨L₂, hL₂⟩ := lower_segment_anytime (α := α) c C hc _ _ w₀ hw₀
  refine ⟨⌈Real.exp L₂⌉₊, fun T hT alg ↦ ?_⟩
  by_contra! hne
  refine hL₂ 𝔪 h𝔪 A hA ϑ₀ hseg rfl rfl T (le_log_of_ceil_exp_le hT) alg
    fun t ht1 ht2 θ hθ _ a ha ↦ ?_
  have hθA := fun k ↦ hseg (hθ k)
  obtain ⟨_, h⟩ := hne t ht1 ht2 θ hθA a ha
  rwa [← sub_le_iff_le_add, le_div_iff₀' (toReal_expFamilyKinf_pos h𝔪 hA hθA ha)] at h

/-- [INC-P009, Theorem `thm:main`(iii), "in particular", `𝒰^any_c = ∅` for `c < -1/2`] Proof of the
frozen statement `Incognita.Statements.P009.uniformClassAnytime_eq_empty`: the bound of `𝒰^any_c`
contradicts `lower_bound_anytime` at a round `t ≥ √T`. -/
theorem Incognita.P009.uniformClassAnytime_eq_empty {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {c : ℝ} (hc : c < -1 / 2) :
    Incognita.StochasticBandits.uniformClassAnytime (α := α) 𝔪 A c = ∅ := by
  refine eq_empty_of_forall_notMem fun alg ⟨C, T₀, _, hπ⟩ ↦ ?_
  obtain ⟨T₁, hT₁⟩ := lower_bound_anytime (α := α) 𝔪 h𝔪 hA hc C
  obtain ⟨t, ht1, -, θ, hθ, a, ha, h⟩ := hT₁ (max T₁ (T₀ ^ 2)) (le_max_left _ _) alg
  have : IsMarkovKernel (StochasticBandits.expFamilyBandit 𝔪 θ) :=
    StochasticBandits.isMarkovKernel_expFamilyBandit fun k ↦
      interior_subset (hA.subset_interior (hθ k))
  have ht : T₀ ≤ t := by
    have h1 : √((T₀ : ℝ) ^ 2) ≤ √((max T₁ (T₀ ^ 2) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast le_max_right _ _)
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
    exact_mod_cast h1.trans ht1
  exact (h.trans_le (hπ t ht θ hθ a ha)).false

/-- [INC-P009, Theorem `thm:main`(iv)] Proof of the frozen statement
`Incognita.Statements.P009.lower_bound_anytime_third`: `lower_segment_anytime_third` for any two
arms. -/
theorem Incognita.P009.lower_bound_anytime_third {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧ ∃ θ : α → ℝ, ∃ a, θ a < (⨆ k, θ k) ∧
        (Real.log t - 1 / 2 * Real.log (Real.log t) - Real.log (Real.log (Real.log T)) - 32 - ε) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) := by
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  obtain ⟨T₃, hT₃⟩ := lower_segment_anytime_third (α := α)
  refine ⟨T₃, fun T hT alg ε hε ↦ ?_⟩
  obtain ⟨t, ht1, ht2, θ, -, a, ha, h⟩ := hT₃ i₁ i₂ hi T hT alg ε hε
  refine ⟨t, ht1, ht2, θ, a, ha, ?_⟩
  rw [← le_sub_iff_add_le, div_le_iff₀' (toReal_expFamilyKinf_pos gaussian_segment_hyps.1.2.2.1
    gaussian_segment_hyps.1.2.2.2 (fun _ ↦ mem_univ _) ha)]
  linarith

/-- [INC-P009, Proposition `prop:fixed`(ii)] Proof of the frozen statement
`Incognita.Statements.P009.ucbC_not_uniform`: `uniformClass_eq_empty` for the Gaussian family. -/
theorem Incognita.P009.ucbC_not_uniform :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α],
      (∀ c : ℝ, c < -3 / 2 →
        Incognita.StochasticBandits.uniformClass (α := α) (ProbabilityTheory.gaussianReal 0 1)
          Set.univ c = ∅) ∧
      ∀ β : ℝ, 3 / 2 < β → ∀ κ : ℝ, ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T)) →
        ∀ c : ℝ, c < -3 / 2 →
          π ∉ Incognita.StochasticBandits.uniformClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ c := by
  intro α _ _ _ _ _
  obtain ⟨⟨_, _, h𝔪, hA⟩, -⟩ := gaussian_segment_hyps
  have h : ∀ c : ℝ, c < -3 / 2 → StochasticBandits.uniformClass (α := α)
      (ProbabilityTheory.gaussianReal 0 1) univ c = ∅ :=
    fun c hc ↦ uniformClass_eq_empty _ h𝔪 hA hc
  exact ⟨h, fun β _ κ π _ c hc ↦ by simp [h c hc]⟩
