/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Exact
public import Incognita.P005.Main
public import Incognita.StochasticBandits.UCB

/-! # P005, Corollary `cor:exact`(ii) and (iv): consistency and the exact constant of KL-UCB-Kurt

Proofs of the frozen statements `Incognita.Statements.P005.klucbKurt_tendsto_regret` and
`Incognita.Statements.P005.klucbKurt_strict_class` ([INC-P005, Corollary `cor:exact`(ii), (iv)]),
as in the paper:

* `isUniformlyFastConvergent_klucbKurt`: by `thm:main`(ii)
  (`eventually_integral_pullCount_le_mul_log`), `E N_a(T) = O(log T) = o(T^p)` for every
  suboptimal arm, so `KL-UCB-Kurt` is uniformly fast convergent on `𝓗_κ^α`, hence consistent
  (`IsUniformlyFastConvergent.isConsistent`);
* the limit: the lower bound of `cor:exact`(i) (`cstar_lower_bound`, the Lai–Robbins bound for the
  consistent learner) and the upper bound of `thm:main`(ii) (`klucbKurt_limsup`);
* (iv): `(𝓗_κ^<)^α ⊆ 𝓗_κ^α` and the identity `𝒦_inf(·, ·; 𝓗_κ^<) = 𝒦` (`lem:strict`(b)).
-/

@[expose] public section

open MeasureTheory Filter Finset Real Learning Bandits

open scoped ENNReal Topology

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, proof of Corollary `cor:exact`(ii), consistency] `KL-UCB-Kurt` is uniformly fast
convergent on `𝓗_κ^α`: for every instance and suboptimal arm `a`, `E N_a(T) ≤ c log T`
eventually (`thm:main`(ii)), and `log T = o(T^p)` for `p > 0`. -/
lemma isUniformlyFastConvergent_klucbKurt {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {alg : Algorithm Unit α ℝ} (halg : IsKLUCBKurt κ alg) :
    IsUniformlyFastConvergent alg (productClass fun _ : α ↦ kurtosisLaws κ) := by
  intro ν hν _ i hi p hp _
  set c := 1 / (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal + 1
  have hlim := eventually_integral_pullCount_le_mul_log hκ hν hi halg (c := c) (by linarith)
  have hlog : Tendsto (fun T : ℕ ↦ log T / (T : ℝ) ^ p) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun T : ℕ ↦ c * (log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using hlog.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with T
    exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1, hlim] with T hT hle
    have hTp : 0 < (T : ℝ) ^ p := rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < T)) p
    calc (∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
          (T : ℝ) ^ p ≤ c * log T / (T : ℝ) ^ p := div_le_div_of_nonneg_right hle hTp.le
      _ = c * (log T / (T : ℝ) ^ p) := by ring

/-- [INC-P005, Corollary `cor:exact`(ii)] Let `κ > 1` and `ν ∈ 𝓗_κ^α` with at least one suboptimal
arm. Then `KL-UCB-Kurt` is consistent over `𝓗_κ^α`, and
`lim_{T → ∞} R_T / log T = C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦(ν_a, m⋆)`.
As in the paper: consistency from `isUniformlyFastConvergent_klucbKurt`, then
`C⋆(ν) ≤ liminf R_T / log T` (`cstar_lower_bound`) and `limsup R_T / log T ≤ C⋆(ν)`
(`klucbKurt_limsup`). -/
theorem klucbKurt_tendsto_regret {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ)) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))).toReal) := by
  have hcons := (isUniformlyFastConvergent_klucbKurt hκ halg).isConsistent
  refine ⟨hcons, ?_⟩
  obtain ⟨hpos, htop, hlow⟩ := cstar_lower_bound hκ hν hsub
  obtain ⟨a, ha⟩ := hsub
  have hup := (klucbKurt_limsup hκ hν ha halg).2
  set Cs := ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
    ENNReal.ofReal (Bandits.gap ν a) /
      LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b))
  have hCs : Cs = ENNReal.ofReal Cs.toReal := (ENNReal.ofReal_toReal htop.ne).symm
  have hCs0 : 0 < Cs.toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  rw [tendsto_order]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlow' := hlow alg hcons ((x + Cs.toReal) / 2) (by
      conv_rhs => rw [hCs]
      rw [ENNReal.ofReal_lt_ofReal_iff']
      exact ⟨by linarith, hCs0⟩)
    filter_upwards [eventually_ge_atTop 2, hlow'] with T hT hle
    have hlog : 0 < log T := log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [lt_div_iff₀ hlog]
    nlinarith
  · have hup' := hup ((Cs.toReal + x) / 2) (by
      conv_lhs => rw [hCs]
      rw [ENNReal.ofReal_lt_ofReal_iff']
      exact ⟨by linarith, by linarith⟩)
    filter_upwards [eventually_ge_atTop 2, hup'] with T hT hle
    have hlog : 0 < log T := log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [div_lt_iff₀ hlog]
    nlinarith

/-- [INC-P005, Corollary `cor:exact`(iv), item (ii) for `𝓗_κ^<`] Let `κ > 1` and
`ν ∈ (𝓗_κ^<)^α` with at least one suboptimal arm. Then `KL-UCB-Kurt` (the algorithm of `𝓗_κ`) is
consistent over `(𝓗_κ^<)^α`, and `R_T / log T → ∑_{a : Δ_a > 0} Δ_a / 𝒦_inf(ν_a, m⋆; 𝓗_κ^<)`.
As in the paper: `(𝓗_κ^<)^α ⊆ 𝓗_κ^α`, so (ii) applies, and the constant is the same by the
identity `𝒦_inf(·, ·; 𝓗_κ^<) = 𝒦` (`strict_class_lower_bound`, from `lem:strict`(b)). -/
theorem klucbKurt_strict_class {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦
      {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ}))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass (fun _ : α ↦
        {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ})) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
              Incognita.StochasticBandits.kurtosis Q < κ} (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))).toReal) := by
  have hν' : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ := fun a ↦ (hν a).1
  have hufc := isUniformlyFastConvergent_klucbKurt hκ halg
  have hufc' : IsUniformlyFastConvergent alg (productClass fun _ : α ↦
      {Q ∈ kurtosisLaws κ | kurtosis Q < κ}) := by
    intro ν₁ hν₁ _
    exact hufc ν₁ fun a ↦ (hν₁ a).1
  refine ⟨hufc'.isConsistent, ?_⟩
  have hid := (strict_class_lower_bound hκ hν hsub).1
  have heq : (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
      ENNReal.ofReal (Bandits.gap ν a) /
        LMLExplore.Bandits.dInf {Q ∈ kurtosisLaws κ | kurtosis Q < κ} (ν a)
          (⨆ b, ∫ x, id x ∂(ν b))) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) :=
    sum_congr rfl fun a _ ↦ by rw [hid (ν a)]
  rw [heq]
  exact (klucbKurt_tendsto_regret hκ hν' hsub halg).2

end Incognita.P005
