/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact
public import LMLExplore.Topology.Semicontinuity.Berge

/-! # P002: lower semicontinuity

Proofs of [INC-P002, lem:lsc]: (a) `lsc_vecKL`, from
`Incognita.TransferBandits.lowerSemicontinuousOn_vecKL` (`KL` on `𝒫_S²`) and, for the weighted
`β KL(r, q)`, the continuity of `β ↦ β c` for a finite level `c < KL`; (b) `lsc_inf`, from
LMLExplore's form of Berge's theorem (`UpperHemicontinuousAt.lowerSemicontinuousAt_biInf`, for
the constant correspondence `𝒵`) and Mathlib's `LowerSemicontinuousOn.exists_isMinOn`.

`S ⊆ [0,1]` and `|S| ≥ 2` are not used in (a); in (b), neither `h ≠ -∞` nor the metric
structures (topologies suffice).
-/

@[expose] public section

open Incognita.TransferBandits Filter Topology

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:lsc`(a)] `KL` is lower semicontinuous on `𝒫_S²`, and
`(β, r, q) ↦ β KL(r, q)` is lower semicontinuous on `[0,∞) × 𝒫_S²`. `S ⊆ [0,1]` and `|S| ≥ 2` are
not used. -/
theorem lsc_vecKL
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) :
    LowerSemicontinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ vecKL p.1 p.2)
        (probVecs S ×ˢ probVecs S) ∧
      LowerSemicontinuousOn
        (fun p : ℝ × (S → ℝ) × (S → ℝ) ↦ ENNReal.ofReal p.1 * vecKL p.2.1 p.2.2)
        (Set.Ici 0 ×ˢ (probVecs S ×ˢ probVecs S)) := by
  refine ⟨lowerSemicontinuousOn_vecKL, ?_⟩
  rintro ⟨β₀, r₀, q₀⟩ ⟨hβ₀, hrq₀⟩ y hy
  dsimp only at hy hβ₀
  rw [Set.mem_Ici] at hβ₀
  rcases hβ₀.eq_or_lt with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, zero_mul] at hy
    exact absurd hy (ENNReal.not_lt_zero)
  -- a finite level `c` with `y < β₀ c` and `c < KL(r₀, q₀)`
  have ha0 : ENNReal.ofReal β₀ ≠ 0 := (ENNReal.ofReal_pos.2 h0).ne'
  have hyK : y / ENNReal.ofReal β₀ < vecKL r₀ q₀ := ENNReal.div_lt_of_lt_mul' hy
  obtain ⟨c, hc1, hc2⟩ := exists_between hyK
  have hyc : y < c * ENNReal.ofReal β₀ :=
    (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top)).1 hc1
  have htend : Tendsto (fun p : ℝ × (S → ℝ) × (S → ℝ) ↦ c * ENNReal.ofReal p.1)
      (𝓝 (β₀, r₀, q₀)) (𝓝 (c * ENNReal.ofReal β₀)) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.comp continuous_fst).tendsto _) (Or.inr hc2.ne_top)
  have hK : LowerSemicontinuousOn (fun p : ℝ × (S → ℝ) × (S → ℝ) ↦ vecKL p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ (probVecs S ×ˢ probVecs S)) :=
    lowerSemicontinuousOn_vecKL.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  filter_upwards [hK _ ⟨Set.mem_Ici.2 hβ₀, hrq₀⟩ c hc2,
    nhdsWithin_le_nhds (htend.eventually (lt_mem_nhds hyc))] with p h1 h2
  exact h2.trans_le ((mul_comm _ _).trans_le (by gcongr))

/-- [INC-P002, Lemma `lem:lsc`(b)] For `h : 𝒳 × 𝒵 → (-∞, ∞]` lower semicontinuous with `𝒵`
compact (and nonempty), `g(ϑ) = inf_z h(ϑ, z)` is attained for every `ϑ`, and `g` is lower
semicontinuous. `h ≠ -∞` is not used. -/
theorem lsc_inf
    {X Z : Type*} [MetricSpace X] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    {h : X × Z → EReal} (hh : LowerSemicontinuous h) (_hbot : ∀ p, h p ≠ ⊥) :
    (∀ θ : X, ∃ z : Z, h (θ, z) = ⨅ z' : Z, h (θ, z')) ∧
      LowerSemicontinuous fun θ : X ↦ ⨅ z : Z, h (θ, z) := by
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · obtain ⟨z, -, hz⟩ := LowerSemicontinuousOn.exists_isMinOn (f := fun z ↦ h (θ, z))
      Set.univ_nonempty isCompact_univ
      ((hh.comp (Continuous.prodMk_right θ)).lowerSemicontinuousOn Set.univ)
    exact ⟨z, le_antisymm (le_iInf fun z' ↦ isMinOn_iff.1 hz z' (Set.mem_univ z')) (iInf_le _ z)⟩
  · have := UpperHemicontinuousAt.lowerSemicontinuousAt_biInf (f := fun θ z ↦ h (θ, z))
      (C := fun _ : X ↦ (Set.univ : Set Z)) (x := θ) UpperHemicontinuousAt.const isCompact_univ
      fun z _ ↦ hh (θ, z)
    simpa only [Set.mem_univ, iInf_true] using this

end Incognita.P002
