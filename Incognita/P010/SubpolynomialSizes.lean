/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.ChangeOfMeasure
public import Incognita.TransferBandits.LawTransferUpper
public import Incognita.TransferBandits.SourceClasses

/-! # P010, `prop:subpoly`: subpolynomial source sizes do not separate the classes

Proof of [INC-P010, Proposition `prop:subpoly`], following the paper: split the expectation under
a source strategy with sizes at most `n̄(T)` according to the value `n` of the sizes; on
`{N'^{(T)} = n}` the source data are those of the constant size `n`, so the expected count is at
most `(n̄(T) + 1)^K` times its maximum over the constant sizes `n ≤ n̄(T)`, and the maximisers
form a deterministic strategy.

## Main statements

* `Incognita.P010.lintegral_onlineCount_le_card_mul`: the bound for one horizon.
* `Incognita.P010.subpolynomial_sizes`: the frozen statement
  `Incognita.Statements.P010.subpolynomial_sizes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology ENNReal

namespace Incognita.P010

section Steps

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P010, proof of Proposition `prop:subpoly`, display] For one horizon `T`: if the size map
`N` is measurable with values at most `m`, the expected number of pulls of `a` under the game with
the sizes `N` is at most `(m + 1)^K` times the expected number of pulls with the constant sizes `n`,
for some `n ≤ m`. -/
lemma lintegral_onlineCount_le_card_mul {N : SourceSpace α → α → ℕ} (hN : Measurable N) {m : ℕ}
    (hm : ∀ ω k, N ω k ≤ m) (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν]
    (π : TransferAlgorithm α) (T : ℕ) (a : α) :
    ∃ n : α → ℕ, ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) ≤
      ((m + 1) ^ Fintype.card α : ℕ) *
        ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν π T) := by
  classical
  set F : Source α → ℝ≥0∞ := fun s ↦ ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T s)
  have hF : Measurable F := (measurable_from_top.comp (measurable_onlineCount a)).lintegral_kernel
  set S : Finset (α → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (m + 1)
  have hS : S.Nonempty := ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp⟩
  have hG : ∀ n : α → ℕ, ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν π T) =
      ∫⁻ ω, F (sourceData (constSize n) ω) ∂(sourceMeasure ν') := fun n ↦
    lintegral_onlineCount_gameMeasure measurable_const ν' ν π T a
  obtain ⟨n, -, hn⟩ := S.exists_max_image (fun n ↦ ∫⁻ ω, F (sourceData (constSize n) ω)
    ∂(sourceMeasure ν')) hS
  refine ⟨n, ?_⟩
  rw [lintegral_onlineCount_gameMeasure hN ν' ν π T a, hG n]
  have hcard : S.card = (m + 1) ^ Fintype.card α := by
    simp [S, Fintype.card_piFinset]
  calc ∫⁻ ω, F (sourceData N ω) ∂(sourceMeasure ν')
      ≤ ∫⁻ ω, ∑ n ∈ S, F (sourceData (constSize n) ω) ∂(sourceMeasure ν') := by
        refine lintegral_mono fun ω ↦ ?_
        have hmem : N ω ∈ S := Fintype.mem_piFinset.mpr fun k ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hm ω k))
        exact Finset.single_le_sum (f := fun n ↦ F (sourceData (constSize n) ω))
          (fun _ _ ↦ bot_le) hmem
    _ = ∑ n ∈ S, ∫⁻ ω, F (sourceData (constSize n) ω) ∂(sourceMeasure ν') :=
        lintegral_finsetSum _ fun n _ ↦ hF.comp (measurable_sourceData measurable_const)
    _ ≤ S.card • ∫⁻ ω, F (sourceData (constSize n) ω) ∂(sourceMeasure ν') :=
        Finset.sum_le_card_nsmul _ _ _ hn
    _ = _ := by rw [nsmul_eq_mul, hcard]

/-- The real form of `lintegral_onlineCount_le_card_mul`. -/
lemma integral_onlineCount_le_card_mul {N : SourceSpace α → α → ℕ} (hN : Measurable N) {m : ℕ}
    (hm : ∀ ω k, N ω k ≤ m) (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν]
    (π : TransferAlgorithm α) (T : ℕ) (a : α) :
    ∃ n : α → ℕ, ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' N ν π T) ≤
      ((m : ℝ) + 1) ^ Fintype.card α *
        ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize n) ν π T) := by
  obtain ⟨n, hn⟩ := lintegral_onlineCount_le_card_mul hN hm ν' ν π T a
  refine ⟨n, ?_⟩
  rw [P008.lintegral_onlineCount_eq_ofReal, P008.lintegral_onlineCount_eq_ofReal] at hn
  have h0 : 0 ≤ ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize n) ν π T) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) h0)] at hn
  exact hn.trans_eq (by push_cast; ring)

/-- Eventually `(n̄(T) + 1)^K ≤ T^{c/2}` when `log (n̄(T) + 1) / log T → 0` [INC-P010, proof of
Proposition `prop:subpoly`, last step]. -/
lemma eventually_pow_le_rpow {nbar : ℕ → ℕ}
    (hlim : Tendsto (fun T : ℕ ↦ Real.log ((nbar T : ℝ) + 1) / Real.log T) atTop (𝓝 0))
    (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ((nbar T : ℝ) + 1) ^ K ≤ (T : ℝ) ^ (c / 2) := by
  have hε : 0 < c / (2 * (K + 1)) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with T hT hT2
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT2
  have hlog : 0 < Real.log T := Real.log_pos hT1
  have hpos : (0 : ℝ) < (nbar T : ℝ) + 1 := by positivity
  have hl0 : 0 ≤ Real.log ((nbar T : ℝ) + 1) := Real.log_nonneg
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [div_lt_iff₀ hlog] at hT
  rw [← Real.log_le_log_iff (pow_pos hpos K) (Real.rpow_pos_of_pos (by linarith) _),
    Real.log_pow, Real.log_rpow (by linarith)]
  have hK : (K : ℝ) * Real.log ((nbar T : ℝ) + 1) ≤ (K + 1) * Real.log ((nbar T : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hl0
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  calc (K : ℝ) * Real.log ((nbar T : ℝ) + 1) ≤ (K + 1) * Real.log ((nbar T : ℝ) + 1) := hK
    _ ≤ (K + 1) * (c / (2 * (K + 1)) * Real.log T) := by gcongr
    _ = c / 2 * Real.log T := by field_simp

end Steps

/-- [INC-P010, Proposition `prop:subpoly`] Let `K ≥ 2`, `L ∈ (0,∞)^K`, `π ∈ 𝒞^det_L`,
`(ν, ν') ∈ 𝒫_L`, and let `(N'^{(T)})_T` be a source strategy such that, for a function
`n̄ : ℕ → ℕ`, `N'^{(T)}_k ≤ n̄(T)` for every `k` and `T`, and `log (n̄(T) + 1) / log T → 0`. Then
for every suboptimal arm `a` and every `α > 0` (here `c`), `E[N_a(T)] / T^α → 0` under this
strategy. The hypotheses `K ≥ 2` and `L > 0` are not used. -/
theorem subpolynomial_sizes {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) {π : TransferAlgorithm α}
    (hπ : IsConsistentAgainst L deterministicStrategies π) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ meanBand L) {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (nbar : ℕ → ℕ) (hbound : ∀ T ω k, ρ T ω k ≤ nbar T)
    (hlim : Tendsto (fun T : ℕ ↦ Real.log ((nbar T : ℝ) + 1) / Real.log T) atTop (𝓝 0)) :
    ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0) := by
  intro a ha c hc
  have := hνν'.1.1
  have := hνν'.2.1.1
  choose n hn using fun T ↦
    integral_onlineCount_le_card_mul (hρ T).measurable (hbound T) ν' ν π T a
  have hdet := hπ ν ν' hνν' (fun T ↦ constSize (n T)) ⟨n, rfl⟩ a ha (c / 2) (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdet
    (Eventually.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  filter_upwards [eventually_pow_le_rpow hlim (Fintype.card α) hc, eventually_ge_atTop 1]
    with T hT hT1
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hg : 0 ≤ ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize (n T)) ν π T) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hc2 : (T : ℝ) ^ c = (T : ℝ) ^ (c / 2) * (T : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add hTpos]
    ring_nf
  have hpos : 0 < (T : ℝ) ^ (c / 2) := Real.rpow_pos_of_pos hTpos _
  rw [hc2, div_le_div_iff₀ (mul_pos hpos hpos) hpos]
  calc (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) * (T : ℝ) ^ (c / 2)
      ≤ ((nbar T : ℝ) + 1) ^ Fintype.card α *
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize (n T)) ν π T)) *
          (T : ℝ) ^ (c / 2) := by gcongr; exact hn T
    _ ≤ (T : ℝ) ^ (c / 2) *
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize (n T)) ν π T)) *
          (T : ℝ) ^ (c / 2) := by gcongr
    _ = _ := by ring

end Incognita.P010
