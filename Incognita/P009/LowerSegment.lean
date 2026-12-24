/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerStages
public import Incognita.P009.LowerThresholds

/-! # P009, `thm:lower`(i): the lower bound on a segment, known horizon

Proof of the frozen statement `lower_segment` [INC-P009, Theorem `thm:lower`(i)], with exactly its
type, by the two stages of `LowerStages.lean` and the conditions on `T` of `LowerThresholds.lean`.

* `half_mul_prob_le`: when the arm `1` is abandoned, the arm `2` and the ghosts get half of the
  rounds.
* `stage_one_cost_ge`: the cost of stage 1 (Step 1 of the paper).
* `mul_prob_abandon_le_one`: the condition (X2) of `lem:explosion` (Step 2).
* `not_class_bound_segment`: the class bound is contradicted (Steps 2 and 3).
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

/-- [INC-P009, proof of Theorem `thm:lower`(i), Step 1c, and (X2)] When the arm `i₁` is pulled at
most `n ≤ t / 2` times, the arm `i₂` and the ghosts get at least `t / 2` rounds:
`(t / 2) P(N₁ ≤ n) ≤ E[N₂ 1{N₁ ≤ n}] + E[∑_{j ≥ 3} N_j]`. -/
lemma half_mul_prob_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {i₁ i₂ : α} (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ)
    (ν : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel ν] {t : ℕ} {n : ℝ} (hn : n ≤ t / 2) :
    t / 2 * (trajMeasure alg (Environment.bandit ν)).real
        {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ n} ≤
      ∫ ω in {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ n}, (pullCount IT.action i₂ t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) +
        ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  set E : Set (ℕ → Round Unit α ℝ) := {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ n}
  have hNi : ∀ j, Integrable (fun ω ↦ (pullCount IT.action j t ω : ℝ)) P :=
    fun j ↦ integrable_pullCount IT.measurable_action j t
  have hG := integrable_finsetSum (Finset.univ.filter fun j ↦ j ≠ i₁ ∧ j ≠ i₂) fun j _ ↦ hNi j
  have hE : MeasurableSet E := measurableSet_le (measurable_from_top.comp
    (measurable_pullCount IT.measurable_action i₁ t)) measurable_const
  have h1 : t / 2 * P.real E ≤ ∫ ω in E, ((pullCount IT.action i₂ t ω : ℝ) +
      ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j t ω : ℝ)) ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on integrableOn_const ((hNi i₂).add hG).integrableOn hE fun ω hω ↦ ?_
    have h2 := pullCount_add_pullCount_add_sum hi IT.action t ω
    have h3 : (pullCount IT.action i₁ t ω : ℝ) ≤ n := hω
    linarith
  rw [integral_add (hNi i₂).integrableOn hG.integrableOn] at h1
  refine h1.trans (add_le_add_right (setIntegral_le_integral hG (.of_forall fun ω ↦ ?_)) _)
  exact Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _

/-- [INC-P009, proof of Theorem `thm:lower`(i), Step 2] The condition (X2) of `lem:explosion`: by
Markov's inequality, `I (⌊n₂⌋ + 1) P(N₁ ≤ n₁) ≤ 1`. -/
lemma mul_prob_abandon_le_one {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {i₁ i₂ : α} (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ)
    (ν : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel ν] {T : ℕ} {I L k n₁ n₂ : ℝ} (hI : 0 ≤ I)
    (hLk : 0 < L + k) (hn₁ : n₁ ≤ T / 2) (hn₂ : 0 ≤ n₂) (hT : 2 * (n₂ + 1) * (L + k) ≤ T)
    (h2 : I * ∫ ω, (pullCount IT.action i₂ T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ L)
    (hG : I * ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ k) :
    I * (⌊n₂⌋₊ + 1) * (trajMeasure alg (Environment.bandit ν)).real
      {ω | (pullCount IT.action i₁ T ω : ℝ) ≤ n₁} ≤ 1 := by
  have h5 := (half_mul_prob_le hi alg ν hn₁).trans (add_le_add_left (setIntegral_le_integral
    (integrable_pullCount IT.measurable_action i₂ T) (.of_forall fun ω ↦ Nat.cast_nonneg _)) _)
  have h6 := mul_le_mul_of_nonneg_left h5 hI
  rw [mul_add] at h6
  set p := (trajMeasure alg (Environment.bandit ν)).real
    {ω | (pullCount IT.action i₁ T ω : ℝ) ≤ n₁}
  have hIp : 0 ≤ I * p := mul_nonneg hI measureReal_nonneg
  have h10 := mul_le_mul_of_nonneg_left hT hIp
  have h11 : I * p * (n₂ + 1) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 2 * (L + k))
    linarith
  calc I * (⌊n₂⌋₊ + 1) * p = I * p * (⌊n₂⌋₊ + 1) := by ring
    _ ≤ I * p * (n₂ + 1) := by gcongr; exact Nat.floor_le hn₂
    _ ≤ 1 := h11

section Segment

variable {𝔪 : Measure ℝ} [SigmaFinite 𝔪] [NeZero 𝔪] {ϑ₀ w₀ vm vp : ℝ}
  {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {i₁ i₂ : α}

variable (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (hw₀ : 0 < w₀)
  (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
  (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)

include h𝔪 hw₀ hvm hvp

/-- [INC-P009, proof of Theorem `thm:lower`(i), Step 1] The cost of stage 1: on `ν_x`, the arm `2`
spends at least `8 log log T` of its budget when the arm `1` is abandoned. `L = log T`, and `k` is
the paper's `K̄`. -/
lemma stage_one_cost_ge (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Fintype α] (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ) {T : ℕ} (hT : 0 < T)
    {r cE L B k : ℝ} (hr : vp / vm = r)
    (hcE : 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) = cE)
    (hcE0 : 0 < cE) (hL96 : 96 ≤ L) (hL : 96 * r ≤ L)
    (hlr : sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤ L / 4)
    (hn₁ : 16 * Real.exp 2 ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))
    (hJn : 2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ≤
      Real.exp (L / (256 * r)))
    (hC1 : 1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r)))) +
      Real.exp (-(L / (256 * r))) * Real.log L ≤ Real.log 2)
    (hB1 : L / 2 ≤ B) (hB2 : B ≤ L)
    (hB : 8 / (cE * vm * w₀ ^ 2 * Real.exp (-(vp * w₀ ^ 2 / 2)) / (64 * √2 * Real.exp 4)) *
      Real.exp (-(vp * w₀ ^ 2 / 2)) * (L * √L) * Real.log L / T ≤ Real.exp (-B))
    (hnT : 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) ≤ T / 2) (hk : k / L ≤ 8 * Real.log L)
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    {x : ℝ} (hx : x ∈ Icc (w₀ / (2 * Real.exp 2 * L)) (w₀ / (2 * Real.exp 1 * L))) :
    let I := (InformationTheory.klDiv (𝔪.expFamily id (ϑ₀ - x)) (𝔪.expFamily id ϑ₀)).toReal
    let ν := expFamilyBandit 𝔪 fun k ↦
      if k = i₁ then ϑ₀ else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν],
      I * ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ k / L →
      8 * Real.log L ≤ I * ∫ ω in {ω | (pullCount IT.action i₁ T ω : ℝ) ≤
        4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2)}, (pullCount IT.action i₂ T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
  intro I ν _ hgh
  have hL0 : 0 < L := by linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hxw : x ≤ w₀ := hx.2.trans (div_le_self hw₀.le (by nlinarith))
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 (hϑ.1.trans hϑ.2)
    hJ hvm hvp
  have hp := stage_one_prob h𝔪 hw₀ hvm hvp hJ (i₁ := i₁) (i₂ := i₂) alg T hr hx hL hlr hn₁ hJn hC1
    (by linarith) hB2 fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      intro ν _
      exact arm_one_cost_le h𝔪 hw₀ hvm hvp hJ hi alg hcl (y := ϑ₀ - x - u) (z := ϑ₀ - x)
        (by linarith [hu.2]) (by linarith) (by linarith [hu.2]) (by linarith)
  rw [hcE] at hp
  have hI : vm * (w₀ / (2 * Real.exp 2 * L)) ^ 2 / 2 ≤ I := by
    refine le_trans ?_ (hquad (ϑ₀ - x) ⟨by linarith, by linarith⟩ ϑ₀ hϑ).1
    rw [sub_sub_cancel]
    gcongr
    exact hx.1
  have h3 := stage_one_arith hT0 (by linarith) hcE0 hvm0 hw₀ hB1 hB hI hp
  have h5 := h3.trans (mul_le_mul_of_nonneg_left (half_mul_prob_le hi alg ν hnT)
    ENNReal.toReal_nonneg)
  rw [mul_add] at h5
  linarith

/-- [INC-P009, proof of Theorem `thm:lower`(i), Steps 2 and 3] No learner satisfies the class bound
with the budget `B` at the horizon `T`, under the conditions of the paper on `L = log T`. -/
lemma not_class_bound_segment {A : Set ℝ} (hA : IsParameterSet 𝔪 A)
    (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ) {T : ℕ} (hT : 3 ≤ T)
    {r cE cX D L B k : ℝ} (hLT : Real.log T = L) (hr : vp / vm = r)
    (hcE : 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) = cE)
    (hcE0 : 0 < cE)
    (hD : 8 / (cE * vm * w₀ ^ 2 * Real.exp (-(vp * w₀ ^ 2 / 2)) / (64 * √2 * Real.exp 4)) = D)
    (hD0 : 0 < D)
    (hcX : vm * w₀ ^ 2 * (3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
      Real.exp (-(5 * r)) / √r) / (64 * √2 * Real.exp 4) = cX) (hcX0 : 0 ≤ cX)
    (hk : ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2)) = k) (hk0 : 0 ≤ k)
    (hL96 : 96 ≤ L) (hl1 : 1 ≤ Real.log L) (hkl : k ≤ Real.log L)
    (hcond : (96 * r ≤ L ∧
        sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤ L / 4 ∧
        16 * Real.exp 2 ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2)) ∧
      (2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ≤
          Real.exp (L / (256 * r)) ∧
        1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r)))) +
          Real.exp (-(L / (256 * r))) * Real.log L ≤ Real.log 2) ∧
      2 * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) * (L + k) ≤ Real.exp (L / 2))
    (hE3 : L + k / L ^ 3 < cX / (16 * Real.exp 4 *
      ((⌊Real.logb 2 (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4) *
        L ^ (-7 / 2 : ℝ) * min (D * Real.exp (-(vp * w₀ ^ 2 / 2)) * Real.exp (-1) * L ^ 9)
          √(Real.exp L))
    (hB1 : L / 2 ≤ B) (hB2 : B ≤ L - 1)
    (hB : D * Real.exp (-(vp * w₀ ^ 2 / 2)) * (L * √L) * Real.log L / T ≤ Real.exp (-B)) :
    ¬ ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2 := by
  intro hcl
  obtain ⟨⟨hC0, hlr, hn₁⟩, ⟨hJn, hC1⟩, hE2⟩ := hcond
  have hL0 : 0 < L := by linarith
  have hT0 : (0 : ℝ) < T := by positivity
  have hTexp : Real.exp L = T := by rw [← hLT, Real.exp_log hT0]
  have hJ := hseg.trans hA.subset_interior
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  obtain ⟨hvm0, -⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 (hϑ.1.trans hϑ.2)
    hJ hvm hvp
  have hι : 0 ≤ vp * w₀ ^ 2 / 2 := by
    have := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp hϑ
    have : 0 ≤ vp := hvm0.le.trans (this.1.trans this.2)
    positivity
  -- the thresholds `n₁ ≤ n₂ ≤ T / 2 - 1`
  have hE2' : 2 * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) * (L + k) ≤ T :=
    hE2.trans ((Real.exp_le_exp.2 (by linarith)).trans_eq hTexp)
  have hn₂0 : 0 ≤ 16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) := by positivity
  have hn₁₂ : 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) ≤ 16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) := by
    have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
    norm_num
  have hn₂ : 16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1 ≤ T / 2 := by nlinarith
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hkL : k / L ≤ k := div_le_self hk0 (by linarith)
  have hgh := (ghosts_cost_le h𝔪 hw₀ hvm hvp hA hseg hi hT le_rfl alg (by linarith) hcl).1
  simp only [hLT, hr, hk] at hgh
  have h2 := stage_two_le h𝔪 hw₀ hvm hvp hA hseg hi hT alg (B := B) (Γ := 8 * Real.log L)
    (by linarith) (by linarith) hcl
    (fun _ ↦ {ω | (pullCount IT.action i₁ T ω : ℝ) ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2)})
  simp only [hLT, hr, hk, hcX] at h2
  have h3 := h2 (hlr.trans (by linarith)) (le_trans (by linarith [Real.one_le_exp zero_le_two]) hn₁)
    hn₂
    (fun x _ ↦ measurableSet_le (measurable_from_top.comp
      (measurable_pullCount IT.measurable_action i₁ T)) measurable_const)
    (fun x hx _ ↦ stage_one_cost_ge h𝔪 hw₀ hvm hvp hJ hi alg (by omega) hr hcE hcE0 hL96 hC0 hlr
      hn₁ hJn hC1 hB1 (by linarith) (hD ▸ hB) (by linarith) (by linarith) hcl hx (hgh x hx))
    (fun x hx _ ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hxw : x ≤ w₀ := hx.2.trans (div_le_self hw₀.le (by nlinarith))
      exact mul_prob_abandon_le_one hi alg _ ENNReal.toReal_nonneg (by linarith) (by linarith)
        hn₂0 hE2' ((arm_two_cost_le h𝔪 hw₀ hvm hvp hJ hi alg hcl (y := ϑ₀) (z := ϑ₀ - x)
          (by linarith) (by linarith) (by linarith) (by linarith)).trans (by linarith))
        ((hgh x hx).trans hkL))
  -- Step 3: contradiction
  refine absurd (h3.trans (add_le_add_left (by linarith : B ≤ L) _)) (not_le.2 (hE3.trans_le ?_))
  rw [hTexp]
  exact mul_le_mul_of_nonneg_left (min_le_min_right _
    (mul_pow_le_mul_exp hT0 (by linarith) hl1 hD0 hB)) (by positivity)

end Segment

end Incognita.P009

/-- [INC-P009, Theorem `thm:lower`(i), the bound] Proof of the frozen statement
`Incognita.Statements.P009.lower_segment`: the third-order lower bound with a known horizon, on a
segment of parameters. -/
theorem Incognita.P009.lower_segment {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (vm vp w₀ : ℝ)
    (hw₀ : 0 < w₀) :
    let r := vp / vm
    let ι₀ := vp * w₀ ^ 2 / 2
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    let c₁ := cE' * vm * w₀ ^ 2 * Real.exp (-ι₀) / (64 * √2 * Real.exp 4)
    ∃ LE : ℝ, ∀ (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪],
      (∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) →
      ∀ A : Set ℝ, Incognita.StochasticBandits.IsParameterSet 𝔪 A →
      ∀ ϑ₀ : ℝ, Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A →
      sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm →
      sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp →
      ∀ T : ℕ, LE ≤ Real.log T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
        ∃ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
          ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
          Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
              Real.log (8 / c₁) - ε ≤
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) := by
  intro r ι₀ cE' c₁
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  -- `v₋ > 0` and `v₋ ≤ v₊`, otherwise there is no segment
  by_cases hv : 0 < vm ∧ vm ≤ vp
  swap
  · refine ⟨0, fun 𝔪 _ _ h𝔪 A hA ϑ₀ hseg hvm hvp ↦ (hv ?_).elim⟩
    have hJ := hseg.trans hA.subset_interior
    have h1 := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp (t := ϑ₀) ⟨by linarith, by linarith⟩
    exact ⟨(sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 (by linarith) hJ hvm hvp).1,
      h1.1.trans h1.2⟩
  obtain ⟨hvm0, hvmp⟩ := hv
  have hvp0 : 0 < vp := hvm0.trans_le hvmp
  have hr0 : 0 < r := div_pos hvp0 hvm0
  have hcE0 : 0 < cE' := by positivity
  have hD0 : 0 < 8 / c₁ := by positivity
  have hK2 : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 2 := by
    have : 2 ≤ Fintype.card α := Finset.card_pair hi ▸ Finset.card_le_univ {i₁, i₂}
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast this
    linarith
  obtain ⟨k, hk⟩ : ∃ k, ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2)) = k := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [← hk]; positivity
  obtain ⟨cX, hcX⟩ : ∃ cX, vm * w₀ ^ 2 * (3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
      Real.exp (-(5 * r)) / √r) / (64 * √2 * Real.exp 4) = cX := ⟨_, rfl⟩
  have hcX0 : 0 < cX := by rw [← hcX]; positivity
  -- the threshold
  obtain ⟨LE, hLE⟩ := eventually_atTop.1 (((eventually_stage_conditions hr0 hvm0 hw₀ hk0
    (sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))})).and
    (eventually_explosion_gt hvm0 hw₀ hcX0 (q := 8 / c₁ * Real.exp (-ι₀) * Real.exp (-1))
      (by positivity) hk0)).and
    ((eventually_budget_conditions (Real.log (8 / c₁)) ι₀ k).and (eventually_ge_atTop 96)))
  refine ⟨LE, fun 𝔪 _ _ h𝔪 A hA ϑ₀ hseg hvm hvp T hT alg ε hε ↦ ?_⟩
  obtain ⟨⟨hcond, hE3⟩, ⟨hl1, hkl, hEs, hEl⟩, hL96⟩ := hLE _ hT
  have hT0 : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp only [h, Nat.cast_zero, Real.log_zero] at hL96; linarith
    · exact_mod_cast h
  have hT3 : 3 ≤ T := by
    have h1 := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT0] at h1
    exact_mod_cast (by linarith : (3 : ℝ) ≤ T)
  by_contra! hne
  have hη0 : 0 < min ε 1 := lt_min hε one_pos
  have hη1 := min_le_right ε 1
  -- the class bound to be contradicted, and the budget `B` it leaves
  obtain ⟨B, hB⟩ : ∃ B, B = Real.log T - 3 / 2 * Real.log (Real.log T) -
      Real.log (Real.log (Real.log T)) - Real.log (8 / c₁) - min ε 1 + ι₀ := ⟨_, rfl⟩
  refine not_class_bound_segment h𝔪 hw₀ hvm hvp hA hseg hi alg hT3 rfl rfl rfl hcE0 rfl hD0 hcX
    hcX0.le hk hk0 hL96 hl1 hkl hcond hE3 (by linarith) (by linarith)
    (exp_neg_budget_ge hT0 rfl (by linarith) hD0 hη0.le hB) fun θ hθ _ a ha ↦ ?_
  obtain ⟨_, h⟩ := hne θ hθ a ha
  refine h.le.trans ?_
  change _ ≤ B - ι₀
  linarith [min_le_left ε 1]
