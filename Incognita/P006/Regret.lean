/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P006, `lem:counts`(ii) and `lem:consist-regret`: the regret

Proofs of two frozen statements of P006, each with exactly the type of
`Incognita.Statements.P006.<name>`:

* `regret_eq_and_bounds` [INC-P006, Lemma `lem:counts`(ii)]: the three forms of the regret,
  `∑_c Δ_c E[N_c(t)] = E[∑_{s<t} Δ_{A_s}] = t m⋆ - E[∑_{s<t} m_{A_s}]`, and
  `0 ≤ ℛ(t) ≤ t max_c Δ_c ≤ t`. Every expectation of a function of the actions is written through
  the counts (LML's `sum_pullCount_mul`), so the only integrability used is that of the counts.
* `isConsistentAtBatchEnds_iff_regret` [INC-P006, Lemma `lem:consist-regret`]: consistency at the
  batch ends with the counts or with the regret, by `E[R_t] = ∑_c Δ_c E[N_c(t)]` (LML's
  `integral_regret_eq_sum_gap_mul_integral_pullCount`) and `Δ_c E[N_c(t)] ≤ E[R_t]`
  (`gap_mul_integral_pullCount_le_integral_regret`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped Topology

namespace Incognita.P006

open Incognita.BatchedBandits

/-- [INC-P006, Lemma `lem:counts`(ii)] With `ℛ(t) = ∑_c Δ_c E[N_c(t)]`:
`ℛ(t) = E[∑_{s<t} Δ_{A_s}] = t m⋆ - E[∑_{s<t} m_{A_s}]` and `0 ≤ ℛ(t) ≤ t max_c Δ_c ≤ t`. -/
theorem regret_eq_and_bounds {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (alg : Learning.Algorithm Unit α ℝ)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ∀ c, ν c ∈ Incognita.BatchedBandits.unitLaws) (t : ℕ) :
    let P := Learning.trajMeasure alg (Learning.Environment.bandit ν)
    let R := ∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ) ∂P
    R = ∫ ω, ∑ s ∈ Finset.range t, Bandits.gap ν (Learning.IT.action s ω) ∂P ∧
      R = t * (⨆ c, ∫ x, x ∂(ν c)) -
        ∫ ω, ∑ s ∈ Finset.range t, ∫ x, x ∂(ν (Learning.IT.action s ω)) ∂P ∧
      0 ≤ R ∧ R ≤ t * (⨆ c, Bandits.gap ν c) ∧ (t : ℝ) * (⨆ c, Bandits.gap ν c) ≤ t := by
  intro P R
  set N : α → ℝ := fun c ↦ ∫ ω, (pullCount IT.action c t ω : ℝ) ∂P with hN
  have hint : ∀ c, Integrable (fun ω ↦ (pullCount IT.action c t ω : ℝ)) P :=
    fun c ↦ integrable_pullCount (fun n ↦ IT.measurable_action n) c t
  -- the expectation of `∑_{s<t} f(A_s)` is `∑_c f(c) E[N_c(t)]`
  have hsum : ∀ f : α → ℝ,
      ∫ ω, ∑ s ∈ Finset.range t, f (IT.action s ω) ∂P = ∑ c, f c * N c := by
    intro f
    simp_rw [← sum_pullCount_mul (A := IT.action) _ f t]
    rw [integral_finsetSum _ fun c _ ↦ (hint c).mul_const _]
    simp_rw [integral_mul_const, hN, mul_comm]
  -- `∑_c E[N_c(t)] = t`
  have hN_sum : ∑ c, N c = t := by
    rw [hN, ← integral_finsetSum _ fun c _ ↦ hint c]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  have hN_nonneg : ∀ c, 0 ≤ N c := fun c ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hmean : ∀ c, (ν c)[id] ∈ Set.Icc (0 : ℝ) 1 :=
    fun c ↦ integral_id_mem_Icc_of_mem_unitLaws (hν c)
  have hgap_le : ∀ c, gap ν c ≤ ⨆ c, gap ν c :=
    fun c ↦ le_ciSup (Set.finite_range _).bddAbove c
  have hR : R = ∑ c, gap ν c * N c := rfl
  refine ⟨by rw [hR, hsum], ?_, ?_, ?_, ?_⟩
  · rw [hR, hsum (fun c ↦ ∫ x, x ∂(ν c))]
    simp_rw [gap, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hN_sum, mul_comm]
    rfl
  · exact Finset.sum_nonneg fun c _ ↦ mul_nonneg gap_nonneg (hN_nonneg c)
  · calc R = ∑ c, gap ν c * N c := hR
      _ ≤ ∑ c, (⨆ c, gap ν c) * N c :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hgap_le c) (hN_nonneg c)
      _ = t * ⨆ c, gap ν c := by rw [← Finset.mul_sum, hN_sum, mul_comm]
  · have : (⨆ c, gap ν c) ≤ 1 :=
      Real.iSup_le (fun c ↦ by simpa using gap_le_of_mem_Icc (a := c) hmean) zero_le_one
    nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

/-- [INC-P006, Lemma `lem:consist-regret`] Consistency at the batch ends of `g` on `E ⊆ 𝒫` is
equivalent to `E[R_{t ℓ}] / t_ℓ^p → 0` for every Markov `ν ∈ E` and every `p > 0`. The hypothesis
`E ⊆ 𝒫` is not used. -/
@[nolint unusedArguments]
theorem isConsistentAtBatchEnds_iff_regret {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} (_hE : E ⊆ Incognita.BatchedBandits.unitBandits α)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g E ↔
      ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
        Filter.Tendsto (fun ℓ : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action (g.t ℓ) ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / (g.t ℓ : ℝ) ^ p)
          Filter.atTop (nhds 0) := by
  constructor
  · intro h ν hν _ p hp
    -- `E[R_t] / t^p = ∑_c Δ_c (E[N_c(t)] / t^p)`, and each term tends to `0`
    have hc : ∀ c ∈ Finset.univ, Tendsto (fun ℓ : ℕ ↦ gap ν c * ((∫ ω,
        (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
          (g.t ℓ : ℝ) ^ p)) atTop (𝓝 0) := by
      intro c _
      rcases (gap_nonneg (ν := ν) (a := c)).eq_or_lt with h0 | hpos
      · simp only [← h0, zero_mul]
        exact tendsto_const_nhds
      · rw [← mul_zero (gap ν c)]
        exact (h ν hν c hpos p hp).const_mul _
    have hsum := tendsto_finsetSum _ hc
    rw [Finset.sum_const_zero] at hsum
    refine hsum.congr fun ℓ ↦ ?_
    rw [integral_regret_eq_sum_gap_mul_integral_pullCount (fun n ↦ IT.measurable_action n),
      Finset.sum_div]
    simp_rw [mul_div_assoc]
  · -- `Δ_c E[N_c(t)] ≤ E[R_t]`: squeeze
    intro h ν hν _ c hc p hp
    have hreg := (h ν hν p hp).div_const (gap ν c)
    rw [zero_div] at hreg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreg (fun ℓ ↦ ?_)
      (fun ℓ ↦ ?_)
    · exact div_nonneg (integral_nonneg fun ω ↦ Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [div_right_comm]
      gcongr
      rw [le_div_iff₀ hc, mul_comm]
      exact gap_mul_integral_pullCount_le_integral_regret alg ν c (g.t ℓ)

end Incognita.P006
