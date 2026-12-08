/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import LMLExplore.Bandits.LaiRobbins

/-! # P008, `lem:one-horizon`: one alternative, all large horizons

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:one-horizon`] Let `K ≥ 2`, `L ∈ (0, ∞)^K`, let `ℐ` be one of the four
drift sets `𝒫_L`, `𝒫^<_L`, `𝒫^+_L`, `𝒫^{+,<}_L`, let `π ∈ 𝒞(ℐ)` and `(ν, ν') ∈ ℐ` with `μ⋆ < 1`,
let `ρ = (N'^{(T)})_{T ≥ 1}` be a source strategy with `E_{ν'}[N'^{(T)}_k] < ∞` for every arm `k`
and every `T ≥ 1`, and let `a` be a suboptimal arm of `ν`. Write `𝒦_a := 𝒦_inf(ν_a, μ⋆)`,
`𝒦'_a := 𝒦_inf(ν'_a, μ⋆ - L_a)`, `x_a(T) := E_{ν'}[N'^{(T)}_a] / ln T`,
`y(T) := E[N_a(T)] / ln T`, and `p_T := E[N_a(T)] / T`. Then `p_T → 0`, and for every `ε > 0` and
every `c ∈ (0, 1)` there are `κ' ∈ [0, ∞)` and `T₀ ≥ 2` such that `κ' ≤ 𝒦'_a + ε`,
`κ' = 0` if `μ'_a > μ⋆ - L_a`, and, for every `T ≥ T₀`,
`y(T) ≥ ((1 - p_T)(1 - c) - ln 2 / ln T - x_a(T) κ') / (𝒦_a + ε)`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]`
  and `2 ≤ Fintype.card α`; the paper's exponent `α ∈ (0, 1)` is renamed `c`.
* `ρ` is indexed by all `T : ℕ` (with the finite-mean hypothesis stated for `1 ≤ T`), and rounds
  and stacks are 0-based ([INC-P003]).
* Because `bestMean ν < 1` and `L a > 0`, both `𝒦_a` and `𝒦'_a` are finite (`< ∞` in `ℝ≥0∞`, by
  `lem:constants`), and for `T ≥ T₀ ≥ 2`, `∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞` by
  hypothesis and `Real.log T > 0`; hence converting `𝒦_a`, `𝒦'_a`, and `E_{ν'}[N'^{(T)}_a]` to `ℝ`
  via `.toReal` is exact and involves no junk value, and `E[N_a(T)]` is written as the Bochner
  integral of `(onlineCount a x.2 : ℝ)` under `gameMeasure ν' (ρ T) ν π T`. -/
theorem one_horizon_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (h1 : bestMean ν < 1)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦
      (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → c < 1 →
      ∃ κ' : ℝ, ∃ T₀ : ℕ, 0 ≤ κ' ∧ 2 ≤ T₀ ∧
        κ' ≤ (dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a)).toReal + ε ∧
        (bestMean ν - L a < (ν' a)[id] → κ' = 0) ∧
        ∀ T : ℕ, T₀ ≤ T →
          (((1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) * (1 - c) -
            Real.log 2 / Real.log T -
            ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T) * κ') /
              ((dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν)).toReal + ε)) ≤
          (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / Real.log T := by
  sorry

end Incognita.Statements.P008
