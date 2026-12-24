/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, prop:grid-barrier: grids of size `log t` are too fine for total variation

[INC-P013, Proposition (prop:grid-barrier)]. Let `d = TV`, `K = 2`, `L₁ = L₂ = L ∈ (0, 1)`, and let
`ν₁, ν₂` be laws on `[0, 1]` with densities bounded above by `B ≥ 1`, with `μ₂ < μ₁`, and
`ν'_k = ν_k`. Let `(M_t)_{t ≥ 1}` be a nondecreasing sequence of positive integers and
`(δ̄_t)_{t ≥ 1}` a nondecreasing sequence of positive numbers with `limsup_t δ̄_t / log t ≤ α`,
`α ≥ 1`. Consider the learner of def:schedule run with `(M_t)` and with `δ̄_t` in place of `δ_t`.
Let `N'_k(T) = ⌈c log T⌉` with `c > α/(1-L)`, and `η = 1 - L - α/c > 0`. If
`liminf_t M_t / log t > 6 B c / η`, then `(ν, ν') ∈ Θ`, and the learner satisfies
`liminf_T E[N₂(T)] / T ≥ 1/2`; in particular it does not belong to `Cons(N')`.

Form. The arms are the two elements `i` (the paper's arm `1`) and `a` (arm `2`) of a type of
cardinality `2`; `l` is `L`, `A` is `α`, `δ` is `δ̄`, and `ν' = ν`. The densities `f k` are with
respect to the Lebesgue measure of `ℝ`. The learner is `roundedTransfer` for the grids `M` and the
rate `δ`, with no growth condition from above on `M`; `M 0` and `δ 0` play no role. The `limsup` and
the `liminf` are those of ratios in `ℝ≥0∞`, without junk values. `η > 0` follows from `c > α/(1-L)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:grid-barrier`] With the total variation, laws with bounded
densities and source sizes `c log T`, the rounded learner whose grid is larger than a constant times
`log t` pulls the worse of two arms at least half of the time, to first order; it is not
consistent. -/
theorem grid_size_barrier {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) {B : ℝ}
    (hB : 1 ≤ B) {f : α → ℝ → ℝ≥0∞} (hf : ∀ k, Measurable (f k))
    (hfB : ∀ k x, f k x ≤ ENNReal.ofReal B) (hνf : ∀ k, ν k = volume.withDensity (f k))
    (hμ : (ν a)[id] < (ν i)[id]) {M : ℕ → ℕ} (hM : MonotoneOn M (Set.Ici 1))
    (hM1 : ∀ t, 1 ≤ t → 1 ≤ M t) {δ : ℕ → ℝ} (hδ : MonotoneOn δ (Set.Ici 1))
    (hδ0 : ∀ t, 1 ≤ t → 0 < δ t) {A : ℝ} (hA : 1 ≤ A)
    (hδA : limsup (fun t : ℕ ↦ ENNReal.ofReal (δ t) / ENNReal.ofReal (Real.log t)) atTop ≤
      ENNReal.ofReal A)
    {c η : ℝ} (hc : A / (1 - l) < c) (hη : η = 1 - l - A / c)
    (hbar : ENNReal.ofReal (6 * B * c / η) <
      liminf (fun t : ℕ ↦ (M t : ℝ≥0∞) / ENNReal.ofReal (Real.log t)) atTop)
    {N' : ℕ → α → ℕ} (hN' : ∀ T k, N' T k = ⌈c * Real.log T⌉₊) :
    (ν, ν) ∈ unitDriftClass unitTvClass (fun _ : α ↦ l) ∧
    ENNReal.ofReal (1 / 2) ≤ liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν (constSize (N' T)) ν (roundedTransfer unitTvClass (fun _ ↦ l) M δ) T)) /
        (T : ℝ≥0∞)) atTop ∧
    ¬ IsConsistentOnSizes (unitDriftClass unitTvClass (fun _ : α ↦ l)) N'
      (roundedTransfer unitTvClass (fun _ ↦ l) M δ) := by
  sorry

end Incognita.Statements.P013
