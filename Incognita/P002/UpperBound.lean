/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferUpper
public import Incognita.TransferBandits.LawDriftCompact

/-! # P002: the upper bound of KL-UCB-`d`-Transfer, first part

Proof of [INC-P002, thm:main (i)] (`upper_bound_klucb`), from the finite-horizon bound
`Incognita.TransferBandits.exists_lintegral_onlineCount_le` (`E[N_a(T)] ≤ C (2 + log log T) +
δ_T / x` for `T ≥ 3`, whenever `0 < x < K_S(ν_a, μ⋆ - ε)`), as in the paper: divide by `log T`,
let `T → ∞` (`δ_T / log T → 1`, `log log T / log T → 0`), then let `x ↑ K_S(ν_a, μ⋆)`. The
paper's limit `ε → 0` is the lower semicontinuity of `ℓ ↦ K_S(ν_a, ℓ)` from the left
(`Incognita.TransferBandits.eventually_lt_vecKs_nhdsLT`): every `x < K_S(ν_a, μ⋆)` is below
`K_S(ν_a, μ⋆ - ε)` for some `ε ∈ (0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

/-- `log log T / log T → 0` along the integers. -/
lemma tendsto_log_log_div_log :
    Tendsto (fun T : ℕ ↦ Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
  have hu : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hu

/-- The ratio `δ_T / log T` tends to `1`: `δ_T = log T + log log T` for `T ≥ 3`. -/
lemma tendsto_explorationRate_div_log :
    Tendsto (fun T : ℕ ↦ explorationRate T / Real.log T) atTop (𝓝 1) := by
  have h := tendsto_log_log_div_log.const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [explorationRate, max_eq_left hT', add_div, div_self hlog]

/-- The finite-horizon bound of thm:main (i), divided by `log T`, gives
`limsup E[N_a(T)] / log T ≤ 1/x` for every `0 < x < K_S(ν_a, μ⋆)`
[INC-P002, proof of thm:main (i)]. -/
lemma limsup_lintegral_onlineCount_div_log_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ}
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α) {i : α}
    (hi : (ν i)[id] = bestMean ν) (hdi : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) (a : α) {x : ℝ} (hx : 0 < x)
    (hxK : ENNReal.ofReal x < vecKs S (lawVec S (ν a)) (bestMean ν)) :
    limsup (fun T : ℕ ↦ (∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
          (klucbLawTransfer 𝓕 L) T)) / ENNReal.ofReal (Real.log T)) atTop ≤
      (ENNReal.ofReal x)⁻¹ := by
  have := hν.1
  -- a level `μ⋆ - ε` with `x < K_S(ν_a, μ⋆ - ε)` and `ε ∈ (0, 1]`
  obtain ⟨ℓ, hxℓ, hℓ⟩ := ((eventually_lt_vecKs_nhdsLT (lawVec_mem_probVecs (hν.2 a)) hxK).and
    (Ioo_mem_nhdsLT (by linarith : bestMean ν - 1 < bestMean ν))).exists
  have hεℓ : bestMean ν - (bestMean ν - ℓ) = ℓ := by ring
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_onlineCount_le hS h𝓕 hν hν' hi hdi a
    (ε := bestMean ν - ℓ) (by linarith [hℓ.2]) (by linarith [hℓ.1]) hx (by rwa [hεℓ])
  -- the bound divided by `log T`, and its limit
  set u : ℕ → ℝ≥0∞ := fun T ↦ C * ENNReal.ofReal ((2 + Real.log (Real.log T)) / Real.log T) +
    ENNReal.ofReal (explorationRate T / Real.log T / x)
  have hu : Tendsto u atTop (𝓝 (C * ENNReal.ofReal 0 + ENNReal.ofReal (1 / x))) := by
    have h2 : Tendsto (fun T : ℕ ↦ (2 + Real.log (Real.log T)) / Real.log T) atTop (𝓝 0) := by
      have hl : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [add_div] using (tendsto_const_nhds.div_atTop hl).add tendsto_log_log_div_log
    refine (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h2) (Or.inr hC)).add
      (ENNReal.tendsto_ofReal (tendsto_explorationRate_div_log.div_const x))
  rw [ENNReal.ofReal_zero, mul_zero, zero_add, one_div,
    ENNReal.ofReal_inv_of_pos hx] at hu
  rw [← hu.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  refine (ENNReal.div_le_div_right (hbound (N' T) hT) _).trans_eq ?_
  simp only [u]
  rw [ENNReal.add_div, mul_div_assoc, ← ENNReal.ofReal_div_of_pos hlog,
    ← ENNReal.ofReal_div_of_pos hlog, div_div, div_div, mul_comm x]

/-- [INC-P002, thm:main (i)] Whatever the source sizes, KL-UCB-`d`-Transfer pulls a suboptimal arm
at most `(1 / K_S(ν_a, μ⋆) + o(1)) log T` times in expectation. `K ≥ 2`, `|S| ≥ 2`, `L > 0` and
`μ_a < μ⋆` are not used (for `μ_a = μ⋆` the bound is `1/0 = ∞`). -/
theorem upper_bound_klucb {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (_hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    (hopt : ∃ i, (ν i)[id] = bestMean ν ∧ ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (_ha : (ν a)[id] < bestMean ν) :
    limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
          (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop ≤
      (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ := by
  obtain ⟨i, hi, hdi⟩ := hopt
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨x, -, hbx, hxK⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.inv_lt_iff_inv_lt.1 hb)
  have hx : 0 < x := ENNReal.ofReal_pos.1 (zero_le.trans_lt hbx)
  refine (limsup_lintegral_onlineCount_div_log_le hS h𝓕 hν hν' hi hdi N' a hx hxK).trans ?_
  exact (ENNReal.inv_lt_iff_inv_lt.2 hbx).le

end Incognita.P002
