/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002, lem:sub-constant: the constant term of the suboptimal arm

[INC-P002, Lemma (lem:sub-constant)]. In the setting of def:proof-notation, assume `μ⋆ < x_max` and
`N'_a(T) / log T → c_a ∈ (0, ∞)`, and let `D := D_a(c_a)` and `γ > 0`. There is `ϱ₀ > 0` such
that, for every admissible `ε` with `ε < ϱ₀`, the quantity
`B_T = ∑_{t=K}^{T-1} 𝟙(A_{t+1} = a, U_a(t) ≥ μ⋆ - ε)` of this `ε` satisfies
`E B_T ≤ (D + γ) log T + o(log T)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.decomposition`
(lem:decomposition) for the setting, the game at horizon `T`, the 0-based rounds and `B_T`, and
those of `Incognita.Statements.P002.upper_bound_transfer` (thm:main (ii)) for the rate and the
constant: `x_max = S.max' hSne`, `c_a` is a real `c > 0` with `N'_a(T) / log T → c` (real limit),
`D_a(c)` is `armConstant 𝓕 L ν ν' a c`. `E B_T` is the lower integral under the law of the game at
horizon `T` with the sizes `N'(T)`, and "`E B_T ≤ (D + γ) log T + o(log T)`" is
`limsup_T E B_T / log T ≤ D + γ`, the ratio and the `limsup` being those of `ℝ≥0∞` (as in
`upper_bound_transfer`; equivalent, since `E B_T ≤ T` is finite).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:sub-constant`] If `μ⋆ < x_max` and `N'_a(T) / log T → c_a > 0`, then for
every `γ > 0` some `ϱ₀ > 0` gives `E B_T ≤ (D_a(c_a) + γ) log T + o(log T)` for every admissible
`ε < ϱ₀`. -/
theorem sub_constant
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) (hSne : S.Nonempty)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {c : ℝ} (hc : 0 < c)
    (hN' : Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε < bestMean ν - (ν a)[id] → ε < ϱ₀ →
      limsup (fun T : ℕ ↦
          (∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
              ((bestMean ν - ε : ℝ) : EReal) ≤
                statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.2.le x.2)) a).card : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
        ENNReal.ofReal (armConstant 𝓕 L ν ν' a c + γ) := by
  sorry

end Incognita.Statements.P002
