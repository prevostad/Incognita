/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB
import LMLExplore.Bandits.BipolarRate.LowerBound
import LMLExplore.Data.EReal.Basic
import LMLExplore.EValues.BipolarRate.CountablyGenerated

/-! # The Lai–Robbins lower bound for uniformly fast convergent learners

[GMS19, Theorem 1], used by [INC-P004, Corollaries `cor:optimal` and `cor:pareto`]
(the node `cite:GMS19-thm1`): on an unstructured class `∏_a M_a`, a learner that is uniformly fast
convergent (`IsUniformlyFastConvergent`, [INC-P007, Definition `def:ufc`]) pulls every suboptimal
arm `a` of an instance `ν` at least `log T / 𝒦_inf(ν_a, m⋆; M_a)` times asymptotically. It is
LMLExplore's Lai–Robbins bound for consistent learners
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent`), whose proof only
uses, at each alternative `ν'` (where the arm `a` is the unique optimal arm), that the other arms
are pulled `o(T^p)` times for every `p > 0`; uniform fast convergence gives that directly.

## Main statements

* `IsUniformlyFastConvergent.eventually_integral_sub_pullCount_le_rpow`: at an instance of the
  class where every arm other than `a` is suboptimal, `E[T - N_a(T)] ≤ T^p` eventually, for every
  `p > 0`.
* `eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent`: the bound on the pulls.
* `eventually_mul_log_le_integral_regret_of_isUniformlyFastConvergent`: the bound on the regret.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Finset Real

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [StandardBorelSpace α]
  {alg : Algorithm Unit α ℝ}

/-- **Uniform fast convergence bounds the pulls of the other arms** (the step of [GMS19, proof of
Theorem 1] that replaces consistency). If `alg` is uniformly fast convergent on a class containing
`ν`, and every arm other than `a` is suboptimal in `ν`, then for every `p > 0`, eventually
`E_ν[T - N_a(T)] ≤ T^p`: the sum of the pulls of the other arms is `o(T^q)` for `q = min p 1`. -/
theorem IsUniformlyFastConvergent.eventually_integral_sub_pullCount_le_rpow
    {E : Set (Kernel α ℝ)} (halg : IsUniformlyFastConvergent alg E) {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ E) {a : α} (hgap : ∀ b ≠ a, 0 < gap ν b) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, ((n : ℝ) - pullCount IT.action a n ω)
      ∂trajMeasure alg (Environment.bandit ν) ≤ (n : ℝ) ^ p := by
  set P := trajMeasure alg (Environment.bandit ν)
  set q := min p 1 with hq
  have hq0 : 0 < q := lt_min hp one_pos
  -- the pulls of the other arms, divided by `n ^ q`, tend to `0`
  have hsum : Tendsto (fun n : ℕ ↦ ∑ b ∈ univ.erase a,
      (∫ ω, (pullCount IT.action b n ω : ℝ) ∂P) / (n : ℝ) ^ q) atTop (nhds 0) := by
    rw [← sum_const_zero (s := univ.erase a)]
    exact tendsto_finsetSum _ fun b hb ↦
      halg ν hν b (hgap b (ne_of_mem_erase hb)) q hq0 (min_le_right _ _)
  filter_upwards [(tendsto_order.1 hsum).2 1 one_pos, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnq : 0 < (n : ℝ) ^ q := rpow_pos_of_pos (by linarith) q
  rw [← sum_div, div_lt_one hnq] at hn
  have hA := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
  have hsplit := LMLExplore.sum_integral_pullCount (P := P) hA n
  rw [← add_sum_erase _ _ (mem_univ a)] at hsplit
  rw [integral_sub (integrable_const _) (integrable_pullCount hA a n)]
  simp only [integral_const, probReal_univ, one_smul]
  calc (n : ℝ) - ∫ ω, (pullCount IT.action a n ω : ℝ) ∂P
      = ∑ b ∈ univ.erase a, ∫ ω, (pullCount IT.action b n ω : ℝ) ∂P := by linarith
    _ ≤ (n : ℝ) ^ q := hn.le
    _ ≤ (n : ℝ) ^ p := rpow_le_rpow_of_exponent_le hn1' (min_le_left _ _)

variable {ν : Kernel α ℝ} [IsMarkovKernel ν] {M : α → Set (Measure ℝ)}

/-- **Lai–Robbins lower bound for uniformly fast convergent learners** [GMS19, Theorem 1;
INC-P004, Theorem `cite:GMS19-thm1`]. Let `M` be a set of laws on `ℝ` for every arm, of which
those of the arm `a` are probability laws, and let `alg` be uniformly fast convergent on the
unstructured class `productClass M`. For an instance `ν` with `ν b ∈ M b` for every arm `b ≠ a`,
`liminf_T E_ν[N_a(T)] / log T ≥ 1 / 𝒦_inf(ν_a, m⋆; M_a)`, with `m⋆` the largest mean of `ν`: for
every real `c < 1 / 𝒦_inf(ν_a, m⋆; M_a)`, eventually `c log T ≤ E_ν[N_a(T)]`. The proof is that of
LMLExplore's `eventually_mul_log_le_integral_pullCount_of_isConsistent`, with
`IsUniformlyFastConvergent.eventually_integral_sub_pullCount_le_rpow` at the alternatives. -/
theorem eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent {a : α}
    (hM : ∀ Q ∈ M a, IsProbabilityMeasure Q)
    (halg : IsUniformlyFastConvergent alg (productClass M))
    (hν : ∀ b ≠ a, ν b ∈ M b) {c : ℝ}
    (hc : ENNReal.ofReal c < (LMLExplore.Bandits.dInf (M a) (ν a) (⨆ b, (ν b)[id]))⁻¹) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, (pullCount IT.action a n ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  set μ := ⨆ b, (ν b)[id]
  -- the alternatives: the instances that agree with `ν` outside `a`, with a law of `M a` of mean
  -- above `m⋆` at `a`
  set Λ : Set (Kernel α ℝ) := {ν' | (∀ b ≠ a, ν b = ν' b) ∧ ν' a ∈ M a ∧ μ < (ν' a)[id]}
  have hΛ : ∀ ν' ∈ Λ, IsMarkovKernel ν' := by
    rintro ν' ⟨hνν', hQM, -⟩
    refine ⟨fun b ↦ ?_⟩
    rcases eq_or_ne b a with rfl | hb
    · exact hM _ hQM
    · rw [← hνν' b hb]
      infer_instance
  have hΛM : ∀ ν' ∈ Λ, ν' ∈ productClass M := by
    rintro ν' ⟨hνν', hQM, -⟩ b
    rcases eq_or_ne b a with rfl | hb
    · exact hQM
    · rw [← hνν' b hb]
      exact hν b hb
  -- their laws at the arm `a` are the laws of `M a` of mean above `m⋆`
  have himage : (fun ν' ↦ ν' a) '' Λ = {Q ∈ M a | μ < Q[id]} := by
    refine Set.Subset.antisymm (by rintro _ ⟨ν', ⟨-, hQM, hQ⟩, rfl⟩; exact ⟨hQM, hQ⟩) ?_
    rintro Q ⟨hQM, hQ⟩
    have := hM Q hQM
    have ha : Kernel.ofFunOfCountable (Function.update (fun b ↦ ν b) a Q) a = Q := by simp
    refine ⟨_, ⟨fun b hb ↦ ?_, by rwa [ha], by rwa [ha]⟩, ha⟩
    simp [Function.update_of_ne hb]
  -- at an alternative, every arm other than `a` is suboptimal
  refine LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate hΛ
    (by rintro ν' ⟨hνν', -⟩ b hb; exact (hνν' b hb).symm)
    (by
      intro ν' hν' _ p hp
      have hν'M := hΛM ν' hν'
      obtain ⟨hνν', -, hQ⟩ := hν'
      exact halg.eventually_integral_sub_pullCount_le_rpow hν'M
        (fun b hb ↦ (sub_pos.2 hQ).trans_le (LMLExplore.Bandits.sub_iSup_le_gap (hνν' b hb) a))
        hp) ?_
  rw [himage, sigmaBipolarRate_eq_klInf _ fun Q (hQ : Q ∈ M a ∧ _) ↦ hM Q hQ.1,
    ← LMLExplore.Bandits.coe_dInf_eq_klInf
      fun Q hQ ↦ (hM Q hQ).measure_univ.trans measure_univ.symm]
  exact EReal.coe_mul_coe_ennreal_lt_one_of_ofReal_lt_inv hc

/-- **Lai–Robbins lower bound on the regret for uniformly fast convergent learners** [GMS19,
Theorem 1]. Let `M a` be a set of probability laws on `ℝ` for every arm `a`, and let `alg` be
uniformly fast convergent on the unstructured class `productClass M`. For an instance `ν` of that
class, with largest mean `m⋆`, `liminf_T E[R_T] / log T ≥ ∑_{a : Δ_a > 0} Δ_a / 𝒦_inf(ν_a, m⋆; M_a)`:
for every real `c` below that sum in `ℝ≥0∞`, eventually `c log T ≤ E[R_T]`. -/
theorem eventually_mul_log_le_integral_regret_of_isUniformlyFastConvergent
    (hM : ∀ a, ∀ Q ∈ M a, IsProbabilityMeasure Q)
    (halg : IsUniformlyFastConvergent alg (productClass M))
    (hν : ∀ a, ν a ∈ M a) {c : ℝ}
    (hc : ENNReal.ofReal c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
      ENNReal.ofReal (gap ν a) / LMLExplore.Bandits.dInf (M a) (ν a) (⨆ b, (ν b)[id])) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  simp_rw [div_eq_mul_inv] at hc
  exact LMLExplore.Bandits.eventually_le_integral_regret_of_forall_eventually_le_integral_pullCount
    (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
    (.of_forall log_natCast_nonneg) _
    (fun a _ c hc ↦ eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent (hM a)
      halg (fun b _ ↦ hν b) hc) hc

end Incognita.StochasticBandits
