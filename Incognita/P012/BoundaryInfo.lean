/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BoundaryRegret

/-! # P012: the information against an alternative at the boundary

Proofs of the frozen statements of [INC-P012, Lemma `lem:twoahead`, Theorem `thm:boundary`(i), first
claim, and Lemma `lem:twolevel`(iv)], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `two_batches_ahead_of_le_log` (`lem:twoahead`): `two_batches_ahead` at the index `ℓ - 1`;
* `boundary_alternative_liminf` (`thm:boundary`(i), first claim): `two_batches_ahead`, and
  `log t_(ℓ+2) / log t_ℓ → x²`;
* `boundaryConstant_pos` (`lem:twolevel`(iv)): `C_∂(θ) > 0` when `∂Λ(θ)` is not empty.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

/-- [INC-P012, Lemma `lem:twoahead`] Let `Θ` satisfy Assumption `ass:class`, let a learner be
batched on a grid with ratio limit `x > 1` and consistent at its batch ends on `Θ`, and let `θ ∈ Θ`
have counts `E_θ[N_b(t_ℓ)] ≤ c' log t_ℓ` for `b ≠ a⋆(θ)` and `ℓ ≥ 1`. For every `λ⁰ ∈ ∂Λ(θ)`,
`liminf_ℓ (∑_b E_θ[N_b(t_(ℓ-1))] KL(θ_b, λ⁰_b)) / log t_(ℓ+1) ≥ 1`. The ratio limit is not used; its
hypotheses are named `_hx` and `_hg`. -/
theorem two_batches_ahead_of_le_log {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (_hx : 1 < x)
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l0 : ProbabilityTheory.Kernel α ℝ}
    (hl0 : l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ) {c' : ℝ}
    (hlog : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ Bandits.bestArm θ →
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)) ≤
        c' * Real.log (g.t ℓ)) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t (ℓ - 1)) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l0 b)) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  refine (two_batches_ahead hΘ g alg hb hc θ hθ (fun b hb ↦ ?_) hl0).trans_eq
    (liminf_nat_add (fun ℓ : ℕ ↦ (∑ b, ENNReal.ofReal
      (∫ ω, (pullCount IT.action b (g.t (ℓ - 1)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) *
        klDiv (θ b) (l0 b)) / ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) 1)
  refine Asymptotics.IsBigO.of_bound c' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  exact hlog ℓ hℓ b hb

/-- [INC-P012, Theorem `thm:boundary`(i), first claim] Let `Θ` satisfy Assumption `ass:class`. On a
grid with ratio limit `x > 1`, a learner batched on it and consistent at its batch ends on `Θ`,
whose counts are logarithmic at `θ ∈ Θ`, satisfies
`liminf_ℓ (∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ⁰_b)) / log t_ℓ ≥ x²` for every `λ⁰ ∈ ∂Λ(θ)`. The hypothesis
`1 < x` is not used; it is named `_hx`. -/
theorem boundary_alternative_liminf {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (_hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ)))
    {l0 : ProbabilityTheory.Kernel α ℝ}
    (hl0 : l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ) :
    ENNReal.ofReal (x ^ 2) ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l0 b)) /
        ENNReal.ofReal (Real.log (g.t ℓ))) Filter.atTop := by
  have hratio := (ENNReal.tendsto_ofReal (g.tendsto_log_t_add_two_div_log_t hg)).liminf_eq
  rw [← hratio, ← mul_one (liminf _ _)]
  refine (mul_le_mul_right (two_batches_ahead hΘ g alg hb hc θ hθ hlog hl0) _).trans
    (ENNReal.le_liminf_mul.trans_eq (liminf_congr ?_))
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have h2 : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  rw [Pi.mul_apply, ENNReal.ofReal_div_of_pos h0, mul_comm, ← mul_div_assoc,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top]

/-- [INC-P012, Lemma `lem:twolevel`(iv)] Let `Θ` satisfy Assumption `ass:class` and `θ ∈ Θ`. If
`∂Λ(θ)` is not empty, then `C_∂(θ) > 0`. With `λ⁰ ∈ ∂Λ(θ)` and
`D = ∑_{b ≠ a⋆(θ)} KL(θ_b, λ⁰_b) / Δ_b(θ) < ∞`, every feasible weight has
`1 ≤ ∑_b η_b KL(θ_b, λ⁰_b) ≤ D ∑_b η_b Δ_b(θ)`, so `C_∂(θ) ≥ 1 / D`. The paper first shows that
some divergence is positive (by Pinsker's inequality); it is not needed, since `C_∂(θ) = ∞` when no
weight is feasible. -/
theorem boundaryConstant_pos {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hne : (Incognita.BatchedBandits.boundaryAlternatives Θ θ).Nonempty) :
    0 < Incognita.BatchedBandits.boundaryConstant Θ θ := by
  classical
  obtain ⟨l0, hl0⟩ := hne
  obtain ⟨a, ha⟩ := hΘ.2 θ hθ
  have hab : bestArm θ = a := bestArm_eq_of_forall_gap_pos ha
  have hgap : ∀ b ≠ a, ENNReal.ofReal (gap θ b) ≠ 0 := fun b hb ↦
    (ENNReal.ofReal_pos.2 (ha b hb)).ne'
  set D : ℝ≥0∞ := ∑ b ∈ Finset.univ.erase a, klDiv (θ b) (l0 b) / ENNReal.ofReal (gap θ b) with hD
  have hDtop : D ≠ ∞ := ENNReal.sum_ne_top.2 fun b hb ↦
    ENNReal.div_ne_top (hl0.2.2.1 b) (hgap b (Finset.ne_of_mem_erase hb))
  refine (ENNReal.inv_pos.2 hDtop).trans_le (le_iInf₂ fun η hη ↦ ?_)
  -- each divergence is at most `D Δ_b`
  have hle : ∀ b, klDiv (θ b) (l0 b) ≤ D * ENNReal.ofReal (gap θ b) := fun b ↦ by
    rcases eq_or_ne b a with rfl | hb
    · have : IsProbabilityMeasure (θ b) := ((hΘ.1 hθ).1 b).1
      have h := hl0.2.1
      rw [hab] at h
      rw [h, klDiv_self]
      exact zero_le
    · rw [← ENNReal.div_le_iff (hgap b hb) ENNReal.ofReal_ne_top]
      exact Finset.single_le_sum (f := fun b ↦ klDiv (θ b) (l0 b) / ENNReal.ofReal (gap θ b))
        (fun _ _ ↦ zero_le) (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  have h1 : 1 ≤ D * ∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) :=
    calc (1 : ℝ≥0∞) ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) := hη l0 hl0
      _ ≤ ∑ b, (η b : ℝ≥0∞) * (D * ENNReal.ofReal (gap θ b)) :=
          Finset.sum_le_sum fun b _ ↦ by gcongr; exact hle b
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [← one_div]
  exact ENNReal.div_le_of_le_mul' h1

end Incognita.P012
