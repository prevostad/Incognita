/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, lem:finite: a finite family of alternatives

[INC-P021, Lemma (lem:finite)]. Let `(ν, ν') ∈ Θ`, let `a` be a suboptimal arm, and let `J` be a set
of indices satisfying condition (B) of ass:regular. For all `ζ, B > 0` there is a finite set `𝒜` of
instances `(ν̃, ν̃')` satisfying the two conditions of prop:exchange, with the following property.
For every `c ∈ [0, ∞)^M` with `c_i ≤ B` for `i ∉ J`, there is `(ν̃, ν̃') ∈ 𝒜` such that, with
`κ = KL(ν_a, ν̃_a)`, `κ'_i = KL(ν'_{a,i}, ν̃'_{a,i})` and the drift `δ̃_a` of `a` in `(ν̃, ν̃')`,
`(1/κ) (1 - β_a(δ̃_a) - ∑_i c_i κ'_i) ≥ D_a(c) - ζ`.

Form: that of `Incognita.Statements.P021.constant_truncated` for `J`, and of
`Incognita.Statements.P021.one_alternative` for the conditions on the alternatives: those of its two
items, and the membership of `Θ`, which prop:exchange assumes too. An alternative is a pair `p` of
families of laws. The divergences are finite, and `κ > 0` since the means of `ν_a` and `ν̃_a`
differ, so neither `toReal` nor the inverse has a junk value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:finite`] **A finite family of alternatives**: finitely many alternatives
give the constant `D_a(c)` up to `ζ`, uniformly in the `c` whose coordinates are bounded for the
sources where the profile may jump. -/
theorem finite_alternatives {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ B : ℝ} (hζ : 0 < ζ)
    (hB : 0 < B) :
    ∃ 𝒜 : Set (Kernel α ℝ × Kernel (α × Fin M) ℝ), 𝒜.Finite ∧
      (∀ p ∈ 𝒜, p ∈ unitSourceInstances α (Fin M) ∧ (∀ k, k ≠ a → p.1 k = ν k) ∧
        (∀ k, k ≠ a → ∀ i, p.2 (k, i) = ν' (k, i)) ∧ bestMean ν < (p.1 a)[id] ∧
        klDiv (ν a) (p.1 a) < ∞ ∧ ∀ i, klDiv (ν' (a, i)) (p.2 (a, i)) < ∞) ∧
      ∀ c, 0 ≤ c → (∀ i ∉ J, c i ≤ B) → ∃ p ∈ 𝒜,
        robustConstant β ν ν' a c - ζ ≤ (klDiv (ν a) (p.1 a)).toReal⁻¹ *
          (1 - β a (meanDrift p.1 p.2 a) -
            ∑ i, c i * (klDiv (ν' (a, i)) (p.2 (a, i))).toReal) := by
  sorry

end Incognita.Statements.P021
