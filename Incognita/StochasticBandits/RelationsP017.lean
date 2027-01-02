/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ValuesAttained
public import Incognita.P017.LowerWindow
public import Incognita.P017.ScalingExtend
public import Incognita.P017.ScalingRescale
public import Incognita.P017.Strict
public import Incognita.P017.UpperGaussian

/-! # Two claims of P017 outside its labelled results, and two implications

[INC-P017] makes two claims in the paragraphs that follow its theorems, without a label. Both are
proved here from the results of the paper. In the two implications, the implying result is a
hypothesis in the form of its frozen statement.

## Main statements

* `Relations.exists_forall_ofReal_integral_regret_le_value`: [INC-P017, paragraph "Known horizon"
  after Theorem `thm:upper`]: for each horizon `T` there is a policy, `Follow-the-game` for a
  minimiser of `V_K` rescaled to the horizon, with `R_T ≤ σ V_K √(T - 1) + ∑_k Δ_k` on all
  the Gaussian instances of variance `σ²`.
* `Relations.exists_fixed_ratio_lower`: [INC-P017, paragraph "A fixed ratio of times is enough"
  after Theorem `thm:lower`]: the lower bound with a constant `c > V_K` already holds at one of the
  times of a window `[η T, T]`, with a fixed `η`.
* `Relations.main_lower_of_lower_window`: [INC-P017, Theorem `thm:lower`] implies [INC-P017, Theorem
  `thm:main`(i)].
* `Relations.main_upper_of_attain_upper`: [INC-P017, Theorem `thm:attain`, first claim] implies
  [INC-P017, Theorem `thm:main`(ii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped ENNReal NNReal

namespace Incognita.StochasticBandits.Relations

open LimitGame Incognita.P017

/-- **Known horizon** [INC-P017, paragraph after Theorem `thm:upper`]: for every horizon `T ≥ 1`
there is a policy whose regret at `T` is at most `σ V_K √(T - 1) + ∑_k Δ_k` on every instance
`(𝒩(μ_k, σ²))_k`. The policy is `Follow-the-game` for a minimiser of `V_K` rescaled to the horizon
`T - 1`; it depends on `T` and `σ`, not on the means. -/
lemma exists_forall_ofReal_integral_regret_le_value {α : Type*} [Fintype α] [Nontrivial α]
    [LinearOrder α] [MeasurableSpace α] [MeasurableSingletonClass α] {σ : ℝ} (hσ : 0 < σ) {T : ℕ}
    (hT : 1 ≤ T) :
    ∃ alg : Algorithm Unit α ℝ, ∀ (μ : α → ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν],
      (∀ k, ν k = gaussianReal (μ k) (σ ^ 2).toNNReal) →
        ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))) ≤
          ENNReal.ofReal σ * value α * ENNReal.ofReal √((T : ℝ) - 1) +
            ENNReal.ofReal (∑ k, gap ν k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
  -- a minimiser of `V_K`, rescaled to the horizon `L = max m 1`
  obtain ⟨Q₀, hQ₀, hQ₀V⟩ := (Incognita.P001.values_attained (α := α) (H := Set.univ)
    Set.univ_nonempty (Measure.dirac (0 : α → ℝ))).2.2
  have hL : (0 : ℝ≥0) < max (m : ℝ≥0) 1 := lt_max_of_lt_right one_pos
  obtain ⟨Q, hQ, hQQ₀⟩ := scaling_extend Q₀ hQ₀ hL
  have := hQ.isProbabilityMeasure
  refine ⟨followTheGame Q σ, fun μ ν _ hν ↦
    (ofReal_integral_regret_followTheGame_le hQ hσ μ ν hν m).trans ?_⟩
  rw [mul_assoc]
  gcongr
  have hsq : √(((m + 1 : ℕ) : ℝ) - 1) = √((m : ℝ≥0) : ℝ) := by simp
  rw [hsq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (le_of_eq ?_).trans zero_le
    refine lintegral_eq_zero_of_ae_eq_zero (hQ.ae_mem.mono fun ω hω ↦ ?_)
    simp [lossAt, hω.2.2.1]
  · have hm1 : max (m : ℝ≥0) 1 = m := max_eq_left (by exact_mod_cast hm)
    rw [hm1] at hL hQQ₀
    rw [(scaling_rescale.1 Q _ hQ hL).2, hQQ₀, mul_comm]
    gcongr
    rw [← hQ₀V]
    exact le_iSup (fun h ↦ risk α Q₀ h) _

/-- **A fixed ratio of times is enough** [INC-P017, paragraph after Theorem `thm:lower`]: there is
a constant `c > V_K` such that, for every class with (R2) and `σ̄ > 0`, for some `η ∈ (0, 1)` and
all large `T`, every policy has a worst-case regret at least `c σ̄ √n` at a time `n ∈ [η T, T]`. -/
lemma exists_fixed_ratio_lower {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ c : ℝ≥0∞, value α < c ∧ ∀ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar → RegularR2 C σbar →
      ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Algorithm Unit α ℝ,
        ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
          c * ENNReal.ofReal σbar * ENNReal.ofReal √n ≤
            worstCaseRegret alg (productClass fun _ : α ↦ C) n := by
  have hW : anytimeValue α ≠ ⊤ :=
    ((value_bounds (α := α)).2.2.1.trans_lt value_bounds.2.2.2.1).ne
  obtain ⟨c, hVc, hcW⟩ := exists_between (strict (α := α))
  refine ⟨c, hVc, fun C σbar hσ hC ↦ ?_⟩
  have hσ0 : ENNReal.ofReal σbar ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  -- the margin of `lower_window`
  set e : ℝ≥0∞ := ENNReal.ofReal σbar * (anytimeValue α - c) with he
  have he0 : e ≠ 0 := mul_ne_zero hσ0 (tsub_pos_of_lt hcW).ne'
  have heT : e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sub_ne_top hW)
  obtain ⟨η, hη, T₀, h⟩ := lower_window (α := α) hC (ENNReal.toReal_pos he0 heT)
  refine ⟨η, hη, T₀, fun T hT alg ↦ ?_⟩
  obtain ⟨n, hn, hnT, hle⟩ := h T hT alg
  refine ⟨n, hn, hnT, ENNReal.mul_le_of_le_div ?_⟩
  rw [ENNReal.ofReal_toReal heT] at hle
  refine (ENNReal.add_le_add_iff_right heT).1 (le_trans (le_of_eq ?_) hle)
  rw [he, mul_comm c, ← mul_add, add_tsub_cancel_of_le hcW.le]

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]

/-- **Implication** [INC-P017, `thm:lower` ⇒ `thm:main`(i)]: the lower bound at one of the times of
each window `[η T, T]`, for policies that may depend on `T`, gives the one on the upper limit for an
anytime policy, with the same constant `σ̄ W_K` and for the same class. -/
lemma main_lower_of_lower_window {C : Set (Measure ℝ)} {σbar : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Algorithm Unit α ℝ, ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
        ENNReal.ofReal σbar * anytimeValue α ≤
          worstCaseRegret alg (productClass fun _ : α ↦ C) n / ENNReal.ofReal √n +
            ENNReal.ofReal ε)
    (alg : Algorithm Unit α ℝ) :
    ENNReal.ofReal σbar * anytimeValue α ≤ limsup (fun T : ℕ ↦
      worstCaseRegret alg (productClass fun _ : α ↦ C) T / ENNReal.ofReal √T) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, T₀, hT₀⟩ := h ε (NNReal.coe_pos.2 hε)
  rw [← tsub_le_iff_right]
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ?_)
  obtain ⟨n, hn, -, h⟩ := hT₀ (max T₀ ⌈N / η⌉₊) (le_max_left _ _) alg
  refine ⟨n, ?_, ?_⟩
  · have h1 := (Nat.le_ceil (N / η)).trans (Nat.cast_le.2 (le_max_right T₀ _))
    exact_mod_cast ((div_le_iff₀' hη.1).1 h1).trans hn
  · rwa [ENNReal.ofReal_coe_nnreal, ← tsub_le_iff_right] at h

/-- **Implication** [INC-P017, `thm:attain`, first claim ⇒ `thm:main`(ii)]: the upper bound for the
subsets of a class `𝒞(a, b, σ̄, σ_p)` gives the one for a regular class, which is such a subset by
(R1). Same bound `(σ̄ W_K + ε) √T + B`; the condition (R2) is not used. -/
lemma main_upper_of_attain_upper {C : Set (Measure ℝ)} {σbar : ℝ}
    (h : ∀ a b σp : ℝ, 0 < σbar → C ⊆ subGaussClass a b σbar σp → ∀ ε : ℝ, 0 < ε →
      ∃ (alg : Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
        worstCaseRegret alg (productClass fun _ : α ↦ C) T ≤
          (ENNReal.ofReal σbar * anytimeValue α + ENNReal.ofReal ε) * ENNReal.ofReal √T +
            ENNReal.ofReal B)
    (hC : IsRegular C σbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (alg : Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
      worstCaseRegret alg (productClass fun _ : α ↦ C) T ≤
        (ENNReal.ofReal σbar * anytimeValue α + ENNReal.ofReal ε) * ENNReal.ofReal √T +
          ENNReal.ofReal B := by
  obtain ⟨⟨hσ, a, b, σp, -, -, hsub⟩, -⟩ := hC
  exact h a b σp hσ hsub ε hε

end Incognita.StochasticBandits.Relations
