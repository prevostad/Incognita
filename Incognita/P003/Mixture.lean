/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.OnlineKL

/-! # P003, lem:mixture and lem:online-kl: the game as a mixture over the source

Proofs of [INC-P003, lem:mixture] and [INC-P003, lem:online-kl], following the paper's proofs.

* `mixture_over_source`: the law of the game is `P^D_{ν',N'} ⊗ κ^T_{π,ν}`, so its integrals are
  iterated integrals (`Measure.lintegral_compProd`); for `N'_k`, the inner integral is that of a
  constant against a probability measure, and the outer one is `E_{ν'}[N'_k]` by the change of
  variables `D = sourceData N'`.
* `online_kl`: at each source data `s`, the divergence of the online phase is
  `∑_k E_{κ^T_{π,ν}(s)}[N_k(T)] KL(ν_k, ν₂_k)`
  (`Incognita.TransferBandits.klDiv_onlineKernel_apply`, the divergence decomposition of
  LMLExplore); integrating in `s` gives `E_P[N_k(T)]` by the
  mixture formula.

## Main statements

* `mixture_over_source`: the frozen statement of lem:mixture.
* `online_kl`: the frozen statement of lem:online-kl.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P003

/-- [INC-P003, lem:mixture] Mixture over the source: for a size map `N'`, a transfer learner `π`,
`ν, ν' ∈ 𝒫^K` and `T ∈ ℕ`, the expectation of any measurable `f : 𝒮 × ℋ_T → [0, ∞]` under the
law of the game equals `∫ E_{π(s),ν}[f(s, ·)] dP^D_{ν',N'}(s)`; in particular
`E_P[N'_k] = E_{ν'}[N'_k]` and `E_P[N_k(T)] = ∫ E_{π(s),ν}[N_k(T)] dP^D_{ν',N'}(s)`. -/
theorem mixture_over_source {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (π : TransferAlgorithm α)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (T : ℕ) :
    (∀ f : Source α × (Fin T → α × ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(gameMeasure ν' N ν π T) =
        ∫⁻ s, (∫⁻ h, f (s, h) ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N)) ∧
    (∀ a, ∫⁻ p, (sourceCount a p.1 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) =
      ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) ∧
    (∀ a, ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) =
      ∫⁻ s, (∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N)) := by
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  have hmix : ∀ f : Source α × (Fin T → α × ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(gameMeasure ν' N ν π T) =
        ∫⁻ s, (∫⁻ h, f (s, h) ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N) := fun f hf ↦ by
    rw [gameMeasure, Measure.lintegral_compProd hf]
  refine ⟨hmix, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hc : Measurable fun s : Source α ↦ (sourceCount a s : ℝ≥0∞) :=
      measurable_from_top.comp ((measurable_pi_apply a).comp measurable_fst)
    rw [hmix (fun p ↦ (sourceCount a p.1 : ℝ≥0∞)) (hc.comp measurable_fst)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [sourceLaw, lintegral_map hc (measurable_sourceData hN)]
    rfl
  · exact hmix _ ((measurable_from_top.comp (measurable_onlineCount a)).comp measurable_snd)

/-- [INC-P003, lem:online-kl] For a size map `N'`, a transfer learner `π`, `ν, ν₂, ν' ∈ 𝒫^K` and
`T ∈ ℕ`, `∫ KL(κ^T_{π,ν}(s), κ^T_{π,ν₂}(s)) dP^D_{ν',N'}(s) = ∑_k E_P[N_k(T)] KL(ν_k, ν₂_k)`. -/
theorem online_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (_hN : Measurable N) (π : TransferAlgorithm α)
    {ν ν₂ ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν₂ : ν₂ ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) (T : ℕ) :
    ∫⁻ s, klDiv (onlineKernel π ν T s) (onlineKernel π ν₂ T s) ∂(sourceLaw ν' N) =
      ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) * klDiv (ν a) (ν₂ a) := by
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν₂ := hν₂.1
  simp_rw [klDiv_onlineKernel_apply]
  have hm : ∀ a, Measurable fun s ↦
      ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T s) := fun a ↦
    (measurable_from_top.comp (measurable_onlineCount a)).lintegral_kernel
  rw [lintegral_finsetSum _ fun a _ ↦ (hm a).mul_const _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_mul_const _ (hm a), gameMeasure,
    Measure.lintegral_compProd (f := fun x : Source α × (Fin T → α × ℝ) ↦
      (onlineCount a x.2 : ℝ≥0∞))
      ((measurable_from_top.comp (measurable_onlineCount a)).comp measurable_snd)]

end Incognita.P003
