/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.SourceKL

/-! # P003, lem:wald: Wald's identity for size rules

Proofs of the two frozen statements of [INC-P003, lem:wald]. Both are the library's Wald identity
for size rules (`Incognita.TransferBandits.lintegral_sum_range_sizeRule` and
`Incognita.TransferBandits.integral_sum_range_sizeRule`, which follow the paper's proof: the event
`{j < N'_k}` is independent of `X'_{k,j}`); the real version is stated there for a measurable `φ`,
and the frozen statement only assumes `φ` integrable, so `φ` is replaced by a measurable
`ν'_k`-a.e. modification: since every `X'_{k,j}` has law `ν'_k`, the random sums agree a.s.

## Main statements

* `wald_lintegral`: the nonnegative part of lem:wald.
* `wald_integral`: the integrable real part of lem:wald.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P003

/-- [INC-P003, lem:wald, nonnegative part] Wald's identity for a size rule and a measurable
`φ : ℝ → [0, ∞]`: `E_{ν'}[∑_{j < N'_k} φ(X'_{k,j})] = E_{ν'}[N'_k] ∫ φ dν'_k` in `[0, ∞]`. -/
theorem wald_lintegral {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
      (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')) * ∫⁻ x, φ x ∂(ν' k) := by
  have : IsMarkovKernel ν' := hν'.1
  exact lintegral_sum_range_sizeRule hN ν' k hφ

/-- Replacing `φ` by a `ν'_k`-a.e. equal function does not change the random sum
`∑_{j < N'_k} φ(X'_{k,j})` outside a `P'_{ν'}`-null set, since every `X'_{k,j}` has law `ν'_k`. -/
lemma sum_range_ae_eq_of_ae_eq {α : Type*} [MeasurableSpace α] {N : SourceSpace α → α → ℕ}
    (ν' : Kernel α ℝ) [IsMarkovKernel ν'] (k : α) {φ ψ : ℝ → ℝ} (h : φ =ᵐ[ν' k] ψ) :
    (fun ω ↦ ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j)) =ᵐ[sourceMeasure ν']
      fun ω ↦ ∑ j ∈ Finset.range (N ω k), ψ (ω.2 k j) := by
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂(sourceMeasure ν'), φ (ω.2 k j) = ψ (ω.2 k j) := fun j ↦ by
    have hmap := map_eval_sourceMeasure ν' k j
    rw [← hmap] at h
    exact ae_of_ae_map (by fun_prop) h
  filter_upwards [ae_all_iff.mpr hj] with ω hω
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- [INC-P003, lem:wald, integrable real part] Wald's identity for a size rule with
`E_{ν'}[N'_k] < ∞` and an integrable real function `φ`: the sum `∑_{j < N'_k} φ(X'_{k,j})` is
integrable under `P'_{ν'}` and its expectation equals `E_{ν'}[N'_k] ∫ φ dν'_k`. -/
theorem wald_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α)
    (hfin : ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {φ : ℝ → ℝ} (hφ : Integrable φ (ν' k)) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j)) (sourceMeasure ν') ∧
      ∫ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
        (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * ∫ x, φ x ∂(ν' k) := by
  have : IsMarkovKernel ν' := hν'.1
  -- A measurable modification `ψ` of `φ`.
  set ψ := hφ.1.mk φ
  have hψm : Measurable ψ := hφ.1.stronglyMeasurable_mk.measurable
  have hφψ : φ =ᵐ[ν' k] ψ := hφ.1.ae_eq_mk
  have hψ : Integrable ψ (ν' k) := hφ.congr hφψ
  have hsum := sum_range_ae_eq_of_ae_eq (N := N) ν' k hφψ
  refine ⟨(integrable_sum_range_sizeRule hN ν' k hfin.ne hψm hψ).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_sum_range_sizeRule hN ν' k hfin.ne hψm hψ,
    integral_congr_ae hφψ]

end Incognita.P003
