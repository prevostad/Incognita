/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.KinfInftyBounds
public import Incognita.P005.Regularity
public import Incognita.StochasticBandits.GravesLai
public import LMLExplore.Bandits.LaiRobbins

/-! # P005, Corollary `cor:exact`(i), (iii) and the lower bound of (iv)

Proofs of the frozen statements `Incognita.Statements.P005.cstar_lower_bound`
([INC-P005, Corollary `cor:exact`(i)]), `cstar_term_ge` (`cor:exact`(iii)) and
`strict_class_lower_bound` (`cor:exact`(iv), the identity and item (i) for `𝓗_κ^<`).

* Every term `Δ_a / 𝒦(ν_a, m⋆)` of `C⋆(ν)` with `Δ_a > 0` is positive and finite
  (`cstar_term_pos_lt_top`): `𝒦(ν_a, m⋆) ≤ 𝒦_∞(κ) < ∞` (`prop:kinfty`(ii), `kinf_le_kinfInfty`)
  and `𝒦(ν_a, m⋆) > 0` (`prop:regularity`(iii), `kinf_pos`: a law of `𝓗_κ` has a positive
  variance, so it is not a Dirac mass, and `m⋆ > m(ν_a)`).
* The lower bound is LMLExplore's Lai–Robbins bound
  `LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent` on the class.
* `cor:exact`(iii) is `𝒦(ν_a, m⋆) ≤ 𝒦_∞(κ)` with `κ < 1 / 𝒦_∞(κ)` (`prop:kinfty`(iv),
  `kinfInfty_bounds`).
* For `𝓗_κ^<`, the identity is `lem:strict`(b) (`kinf_strict_class`), which makes `C⋆(ν)` the same
  sum as for `𝓗_κ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, Corollary `cor:exact`(i), first step] Let `κ > 1` and `ν ∈ 𝓗_κ^α`. For every arm
`a` with `Δ_a > 0`, `0 < 𝒦(ν_a, m⋆) < ∞`: the upper bound by `𝒦_∞(κ)` (`prop:kinfty`(ii)), the
lower bound by `prop:regularity`(iii) (`ν_a` is not a Dirac mass since its variance is positive,
and `m(ν_a) < m⋆`). -/
lemma kinf_best_mean_pos_lt_top {α : Type*} [MeasurableSpace α] {κ : ℝ} (hκ : 1 < κ)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ∀ a, ν a ∈ kurtosisLaws κ) {a : α}
    (ha : 0 < gap ν a) :
    0 < LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
      LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ := by
  refine ⟨kinf_pos hκ (ν a) (hν a).2.1 (fun x h ↦ dirac_not_mem_kurtosisLaws κ x (h ▸ hν a))
    (by rw [gap] at ha; linarith), ?_⟩
  exact (kinf_le_kinfInfty hκ (ν a) (hν a).2.1 _).trans_lt ENNReal.ofReal_lt_top

/-- [INC-P005, Corollary `cor:exact`(i), finiteness and positivity of `C⋆(ν)`] Let `κ > 1` and
`ν ∈ 𝓗_κ^α` with at least one suboptimal arm. Then `0 < C⋆(ν) < ∞`, where
`C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦(ν_a, m⋆)` in `ℝ≥0∞`: every term is positive and finite
(`kinf_best_mean_pos_lt_top`). -/
lemma cstar_pos_lt_top {α : Type*} [Fintype α] [MeasurableSpace α] {κ : ℝ} (hκ : 1 < κ)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ∀ a, ν a ∈ kurtosisLaws κ)
    (hsub : ∃ a, 0 < gap ν a) :
    0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
        ENNReal.ofReal (gap ν a) /
          LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
        ENNReal.ofReal (gap ν a) /
          LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hsub
  refine ⟨?_, ENNReal.sum_lt_top.2 fun a ha ↦ ?_⟩
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ a₀, ha₀⟩))
    exact ENNReal.div_pos (ENNReal.ofReal_pos.2 ha₀).ne'
      (kinf_best_mean_pos_lt_top hκ hν ha₀).2.ne
  · exact ENNReal.div_lt_top ENNReal.ofReal_ne_top
      (kinf_best_mean_pos_lt_top hκ hν (Finset.mem_filter.1 ha).2).1.ne'

/-- [INC-P005, Corollary `cor:exact`(i)] Let `κ > 1` and `ν ∈ 𝓗_κ^α` with at least one suboptimal
arm. Then `0 < C⋆(ν) < ∞` (`cstar_pos_lt_top`), and every algorithm consistent over `𝓗_κ^α`
satisfies `liminf_{T → ∞} R_T / log T ≥ C⋆(ν)` (LMLExplore's Lai–Robbins bound
`LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent`), where
`C⋆(ν) = ∑_{a : Δ_a > 0} Δ_a / 𝒦(ν_a, m⋆)`. `K ≥ 2` (`Nontrivial α`) is not used. -/
@[nolint unusedArguments]
theorem cstar_lower_bound {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a) :
    0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) ∧
    ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ ∧
    ∀ alg : Learning.Algorithm Unit α ℝ,
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ)) →
      ∀ c : ℝ, ENNReal.ofReal c < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b)) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) :=
  ⟨(cstar_pos_lt_top hκ hν hsub).1, (cstar_pos_lt_top hκ hν hsub).2, fun _ halg _ hc ↦
    LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent
      (M := fun _ ↦ kurtosisLaws κ) (fun _ _ hQ ↦ hQ.1) halg hν hc⟩

/-- [INC-P005, Corollary `cor:exact`(iii)] Let `κ > 1` and `ν ∈ 𝓗_κ^α`. For every suboptimal arm
`a`, `Δ_a / 𝒦(ν_a, m⋆) ≥ Δ_a / 𝒦_∞(κ) > κ Δ_a`: `𝒦(ν_a, m⋆) ≤ 𝒦_∞(κ)` (`prop:kinfty`(ii)) and
`κ < 1 / 𝒦_∞(κ)` (`prop:kinfty`(iv)). The instances on the arms are not used. -/
@[nolint unusedArguments]
theorem cstar_term_ge {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a) :
    ENNReal.ofReal (Bandits.gap ν a / Incognita.StochasticBandits.kurtKinfInfty κ) ≤
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) ∧
      κ * Bandits.gap ν a < Bandits.gap ν a / Incognita.StochasticBandits.kurtKinfInfty κ := by
  have hK := kurtKinfInfty_pos hκ
  refine ⟨?_, ?_⟩
  · rw [ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.div_le_div_left (kinf_le_kinfInfty hκ (ν a) (hν a).2.1 _) _
  · have h := mul_lt_mul_of_pos_right (kinfInfty_bounds.1 κ hκ).1 ha
    rwa [one_div_mul_eq_div] at h

/-- [INC-P005, Corollary `cor:exact`(iv), the identity and item (i) for `𝓗_κ^<`] Let `κ > 1`.
`𝒦_inf(P, μ; 𝓗_κ^<) = 𝒦(P, μ)` for every law `P` and `μ ∈ ℝ` (`lem:strict`(b),
`kinf_strict_class`); and (i) holds for every `ν ∈ (𝓗_κ^<)^α` with at least one suboptimal arm,
with `𝓗_κ^<` in place of `𝓗_κ`: by the identity, `C⋆(ν)` is the constant of `𝓗_κ`
(`cstar_pos_lt_top`, since `𝓗_κ^< ⊆ 𝓗_κ`), and the lower bound is LMLExplore's Lai–Robbins
bound on `(𝓗_κ^<)^α`. `K ≥ 2` (`Nontrivial α`) is not used. -/
@[nolint unusedArguments]
theorem strict_class_lower_bound {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ}
    (hκ : 1 < κ) {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦
      {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
        Incognita.StochasticBandits.kurtosis Q < κ}))
    (hsub : ∃ a, 0 < Bandits.gap ν a) :
    (∀ (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ),
      LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ} P μ =
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ) ∧
    0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
            Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
    ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
            Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) < ⊤ ∧
    ∀ alg : Learning.Algorithm Unit α ℝ,
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass (fun _ : α ↦
        {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
          Incognita.StochasticBandits.kurtosis Q < κ})) →
      ∀ c : ℝ, ENNReal.ofReal c < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < Bandits.gap ν a),
          ENNReal.ofReal (Bandits.gap ν a) /
            LMLExplore.Bandits.dInf {Q ∈ Incognita.StochasticBandits.kurtosisLaws κ |
              Incognita.StochasticBandits.kurtosis Q < κ} (ν a) (⨆ b, ∫ x, id x ∂(ν b)) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  have hid : ∀ (P : Measure ℝ) [IsProbabilityMeasure P] (μ : ℝ),
      LMLExplore.Bandits.dInf {Q ∈ kurtosisLaws κ | kurtosis Q < κ} P μ =
        LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ :=
    fun P _ μ ↦ kinf_strict_class hκ P μ
  have hsum : ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), ENNReal.ofReal (gap ν a) /
        LMLExplore.Bandits.dInf {Q ∈ kurtosisLaws κ | kurtosis Q < κ} (ν a)
          (⨆ b, ∫ x, id x ∂(ν b)) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), ENNReal.ofReal (gap ν a) /
        LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hid]
  have hC := cstar_pos_lt_top hκ (fun a ↦ (hν a).1) hsub
  rw [hsum]
  exact ⟨hid, hC.1, hC.2, fun _ halg _ hc ↦
    LMLExplore.Bandits.eventually_mul_log_le_integral_regret_of_isConsistent
      (M := fun _ ↦ {Q ∈ kurtosisLaws κ | kurtosis Q < κ}) (fun _ _ hQ ↦ hQ.1.1) halg hν
      (hsum ▸ hc)⟩

end Incognita.P005
