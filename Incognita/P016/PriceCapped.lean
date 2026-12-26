/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.CappedUpperBound

/-! # P016, prop:price (ii): the price of a rate, for Capped-Transfer

Proof of `Incognita.Statements.P016.price_capped` [INC-P016, Proposition `prop:price`(ii)],
following the paper: after the round `u`, a round with typical samples and without low optimal index
at which a suboptimal arm `k` is pulled satisfies `N_k(t) ≤ 8 log T/(μ⋆ - μ_k)²`, so there are at
most `1 + 8 log T/(μ⋆ - μ_k)²` of them (LML's `Learning.pullCount_le_add`); the other rounds have a
bounded cost (`exists_forall_lintegral_onlineCount_le`), uniform in the instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Bandits.ArrayModel
open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- [INC-P016, Proposition `prop:price`(ii)] Uniformly over the instances of `Θ` whose gaps are at
least `max(3 τ_t, 8 σ_t + 8/M_t)` for every `t ≥ u`, and over the source strategies, Capped-Transfer
pulls a suboptimal arm `k` at most `u + C + 8 log T/(μ⋆ - μ_k)²` times on average, with `C`
depending only on `K` and on the schedule. -/
theorem price_capped {K : ℕ} (hK : 2 ≤ K) (S : CappedSchedule) :
    ∃ (u₀ : ℕ) (C : ℝ), ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], Fintype.card α = K →
      ∀ {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ), (∀ k, 0 < L k) →
      ∀ T u : ℕ, u₀ ≤ u → u ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitClosedDriftClass 𝓕 L →
      (∀ k, (ν k)[id] < bestMean ν → ∀ t, u ≤ t →
        max (3 * S.margin t) (8 * S.width t + 8 / S.grid t) ≤ bestMean ν - (ν k)[id]) →
      ∀ k, (ν k)[id] < bestMean ν →
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤
          ENNReal.ofReal (u + C + 8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2) := by
  classical
  obtain ⟨C, hC, t₂, ht₂, hsched, hmain⟩ := exists_forall_lintegral_onlineCount_le S hK
  refine ⟨t₂, 1 + C, ?_⟩
  intro α _ _ _ _ hcard 𝓕 h𝓕 L hL T u hu _ N hN ν ν' hνν' hgap k hk
  have hB : 0 ≤ 8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2 := by
    have := Real.log_natCast_nonneg T
    positivity
  rw [← setLIntegral_univ]
  refine (hmain hcard h𝓕 L hνν' u hu T N hN k Set.univ .univ
    (ENNReal.ofReal (u + (8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2 + 1))) 1 le_rfl
    (fun _ _ _ ↦ 0) ?_).trans_eq ?_
  swap
  · simp only [lintegral_zero, add_zero, Nat.cast_one, one_mul]
    rw [← ENNReal.ofReal_add (by positivity) hC]
    congr 1
    ring
  intro w ω' hω' _ alg halg
  filter_upwards [ae_forall_pull_consequences h𝓕 hL S hνν' N hω' w halg] with ω hω
  -- a round `t ≥ u` at which `k` is pulled after more than `8 log T/(μ⋆ - μ_k)²` pulls is bad
  have hbad (t : ℕ) (ht : u ≤ t) (htT : t < T) (hA : action alg t ω = k)
      (hNt : ⌊8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2⌋₊ < pullCount (action alg) k t ω) :
      ¬ TypicalSamples S.rate ν ν' t ω.2 ω'.2 ∨
        HasLowOptimalIndex 𝓕 L S ν w t (sourceData N ω', histPairs (hist alg ω t)) := by
    by_contra hgood
    obtain ⟨htyp, hlow⟩ := not_or.1 hgood
    have htm := ht₂.trans (hu.trans ht)
    have ht3 : 3 ≤ t := (le_max_right _ _).trans htm
    have hfew := ((hω t ht3 (hcard.trans_le ((le_max_left _ _).trans htm))
      (hsched t (hu.trans ht)).1 (hsched t (hu.trans ht)).2 (fun j hj ↦ ?_)
      (not_not.1 htyp)).2.1 hlow k hA hk).2
    · simp only [hist_eq_history, onlineCount_histPairs_history] at hfew
      refine hNt.not_ge (Nat.le_floor (hfew.trans ?_))
      gcongr
    -- the conditions on the gaps
    · obtain ⟨h1, h2⟩ := max_le_iff.1 (hgap j hj t ht)
      have hτ := S.margin_pos t (by omega)
      have h3 : (8 : ℝ) / S.grid t = 8 * (1 / S.grid t) := by ring
      constructor <;> linarith
  have h := pullCount_le_add (A := action alg) k T
    ⌊8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2⌋₊ ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← card_filter] at h
  have hsub : {t ∈ range T | action alg t ω = k ∧
      ⌊8 * Real.log T / (bestMean ν - (ν k)[id]) ^ 2⌋₊ < pullCount (action alg) k t ω} ⊆
      range u ∪ {t ∈ range T | ∃ v, u ≤ v ∧ v ≤ t ∧ t ≤ 1 * v ∧
        (¬ TypicalSamples S.rate ν ν' v ω.2 ω'.2 ∨
          HasLowOptimalIndex 𝓕 L S ν w v (sourceData N ω', histPairs (hist alg ω v)))} :=
    fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
      rcases lt_or_ge t u with h4 | h4
      · exact mem_union_left _ (mem_range.2 h4)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, t, h4, le_rfl, (one_mul t).ge,
          hbad t h4 (mem_range.1 h1) h2 h3⟩)
  have h' := h.trans (Nat.add_le_add_left ((card_le_card hsub).trans (card_union_le _ _)) _)
  rw [card_range, ← add_assoc] at h'
  refine ((Nat.cast_le (α := ℝ≥0∞)).2 h').trans ?_
  rw [Nat.cast_add, add_zero]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith [Nat.floor_le hB]

end Incognita.P016
