/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:sc-empty`: the class `𝒮_C` of the Gaussian family is empty on `ℝ^K`

[INC-P009, Proposition `prop:sc-empty`]. The first action of a learner does not depend on the
instance: its law is `alg.policyZero ()` (`hasLaw_action_zero_trajMeasure`), so some arm `k` is
pulled at the first round with a probability `p_k > 0`, whatever the instance, and
`E_θ[N_k(T)] ≥ p_k` for `T ≥ 1` (`measureReal_policyZero_le_integral_pullCount`). On the Gaussian
instance with `θ_k = -x` and `θ_j = 0` for `j ≠ k`, the arm `k` has the gap `x`
(`gap_expFamilyBandit_gaussian`), and `C log T / x² < p_k` for `x` large.

The paper takes `p_k ≥ 1 / K`; any `p_k > 0` will do, and gives the same contradiction.

## Main statements

* `scClass_empty_gaussian`: no horizon-dependent learner has `E_θ[N_k(T)] ≤ C log T / Δ_k²` for
  every `θ ∈ ℝ^K`, every sub-optimal `k` and every `T ≥ T₀`.
* `scClass_empty_gaussian_class`: `𝒮_C(ℝ)` contains neither a horizon-dependent learner nor an
  anytime learner.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

namespace Incognita.P009

open Incognita.StochasticBandits

section Lemmas

variable {α : Type*} [MeasurableSpace α]

/-- The first action of the run of a learner on a bandit has the law `alg.policyZero ()`, which does
not depend on the bandit. -/
lemma hasLaw_action_zero_trajMeasure (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] :
    HasLaw (IT.action 0) (alg.policyZero ()) (trajMeasure alg (Environment.bandit ν)) := by
  have h0 : HasCondDistrib (IT.action 0) (fun _ ↦ ((default : Hist Unit α ℝ 0), ()))
      (alg.policy 0) (trajMeasure alg (Environment.bandit ν)) := by
    have h1 := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).hasCondDistrib_action 0
    rwa [history_zero] at h1
  exact h0.hasLaw_of_const'

/-- `E[N_k(T)] ≥ P(A_0 = k)` for `T ≥ 1`, and `P(A_0 = k)` is the mass of `k` under the first
policy `alg.policyZero ()`, whatever the bandit. -/
lemma measureReal_policyZero_le_integral_pullCount [DecidableEq α] [MeasurableSingletonClass α]
    (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (k : α) {T : ℕ}
    (hT : 1 ≤ T) :
    (alg.policyZero ()).real {k} ≤
      ∫ ω, (pullCount IT.action k T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  have hA := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
  have hlaw := hasLaw_action_zero_trajMeasure alg ν
  have hs := hA 0 (measurableSet_singleton k)
  rw [← hlaw.map_eq, map_measureReal_apply (hA 0) (measurableSet_singleton k),
    ← integral_indicator_one hs]
  refine integral_mono (integrable_const 1 |>.indicator hs)
    (integrable_pullCount hA k T) fun ω ↦ ?_
  have h1 : (pullCount IT.action k 1 ω : ℝ) ≤ pullCount IT.action k T ω := by
    exact_mod_cast pullCount_mono k hT ω
  refine le_trans ?_ h1
  rw [pullCount_one]
  by_cases h : IT.action 0 ω = k <;> simp [Set.indicator, h]

/-- The gap of the arm `k` of a Gaussian instance is `θ⋆ - θ_k`. -/
lemma gap_expFamilyBandit_gaussian [Countable α] [MeasurableSingletonClass α] (θ : α → ℝ)
    (k : α) : gap (expFamilyBandit (gaussianReal 0 1) θ) k = (⨆ j, θ j) - θ k := by
  simp [gap, integral_id_gaussianReal]

/-- A probability measure on a countable type charges some point. -/
lemma exists_measureReal_singleton_pos [Countable α]
    (p : Measure α) [IsProbabilityMeasure p] : ∃ k, 0 < p.real {k} := by
  have : ∃ k, p {k} ≠ 0 := by
    by_contra! h0
    have huniv : p Set.univ = 0 := by
      rw [← Set.iUnion_of_singleton α]
      exact measure_iUnion_null h0
    simp at huniv
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by rw [measureReal_def]; exact ENNReal.toReal_pos hk (measure_ne_top p _)⟩

end Lemmas

/-- [INC-P009, Proposition `prop:sc-empty`, first sentence] For the Gaussian family, `K ≥ 2`,
`C > 0` and `T₀ ≥ 2`, no horizon-dependent learner satisfies `E_θ[N_k(T)] ≤ C log T / Δ_k²` for
every `θ ∈ ℝ^K`, every sub-optimal arm `k` and every `T ≥ T₀`.

The bound already fails at `T = T₀`: for an arm `k` that the first policy of `π T₀` pulls with a
probability `p_k > 0` (the paper takes `p_k ≥ 1 / K`), and the instance `θ_k = -x`, `θ_j = 0`
otherwise, with `x > 0` large. -/
theorem scClass_empty_gaussian :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ T₀ : ℕ, 2 ≤ T₀ →
      ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        ¬ ∀ T : ℕ, T₀ ≤ T → ∀ θ : α → ℝ, ∀ k, θ k < (⨆ j, θ j) →
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
              ∂(Learning.trajMeasure (π T) (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            C * Real.log T / Bandits.gap (Incognita.StochasticBandits.expFamilyBandit
              (ProbabilityTheory.gaussianReal 0 1) θ) k ^ 2 := by
  intro α _ _ _ _ _ C hC T₀ hT₀ π h
  obtain ⟨k, hk⟩ := exists_measureReal_singleton_pos ((π T₀).policyZero ())
  set q := ((π T₀).policyZero ()).real {k}
  set L := C * Real.log T₀
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T₀)))
  -- the instance `θ_k = -x`, `θ_j = 0` for `j ≠ k`, with `x = L / q + 1`
  set x := L / q + 1
  have hx1 : 1 ≤ x := by have := div_nonneg hL hk.le; linarith
  set θ : α → ℝ := fun j ↦ if j = k then -x else 0
  have hsup : (⨆ j, θ j) = 0 := by
    obtain ⟨j, hj⟩ := exists_ne k
    refine le_antisymm (ciSup_le fun i ↦ ?_) (le_ciSup_of_le (Set.finite_range θ).bddAbove j ?_)
    · simp only [θ]; split_ifs <;> linarith
    · simp [θ, hj]
  have hθk : θ k < ⨆ j, θ j := by rw [hsup]; simp only [θ]; simp; linarith
  have hgap : gap (expFamilyBandit (gaussianReal 0 1) θ) k = x := by
    rw [gap_expFamilyBandit_gaussian, hsup]; simp [θ]
  have hup := h T₀ le_rfl θ k hθk
  rw [hgap] at hup
  have hlow := measureReal_policyZero_le_integral_pullCount (π T₀)
    (expFamilyBandit (gaussianReal 0 1) θ) k (by omega : 1 ≤ T₀)
  -- `L / x² < q`, since `q x² ≥ q x > L`
  have hxq : L < q * x ^ 2 := by
    have h1 : q * x ≤ q * x ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hk.le; nlinarith
    have h2 : L < q * x := by
      simp only [x]; rw [mul_add, mul_div_cancel₀ _ hk.ne']; linarith
    linarith
  have hlt : L / x ^ 2 < q := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- [INC-P009, Proposition `prop:sc-empty`, "in particular"] For the Gaussian family, `K ≥ 2` and
`C > 0`, the class `𝒮_C(ℝ)` contains neither a horizon-dependent learner nor an anytime learner:
by `scClass_empty_gaussian` with `T₀ = 2`, an anytime learner being the constant family. -/
theorem scClass_empty_gaussian_class :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C →
      (∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        ¬ Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ) C) ∧
      ∀ alg : Learning.Algorithm Unit α ℝ,
        ¬ Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ) C := by
  intro α _ _ _ _ _ C hC
  have key : ∀ π : ℕ → Algorithm Unit α ℝ,
      ¬ IsUniformlySuperFastConvergentFamily π (expFamilyClass (gaussianReal 0 1) Set.univ) C := by
    intro π hπ
    refine scClass_empty_gaussian α C hC 2 le_rfl π fun T hT θ k hk ↦ ?_
    exact hπ _ ⟨θ, fun _ ↦ trivial, rfl⟩ k
      (by rw [gap_expFamilyBandit_gaussian]; linarith) T hT
  exact ⟨key, fun alg halg ↦ key (fun _ ↦ alg) halg⟩

end Incognita.P009
