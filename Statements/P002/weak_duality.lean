/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift
public import Mathlib.Analysis.Convex.Hull

/-! # P002, lem:weak-duality: weak duality for the programme

[INC-P002, Lemma (lem:weak-duality)]. Let `x, c > 0`, `μ ∈ ℝ`, `λ, σ ≥ 0`, let `g` be a convex
combination of functions `f` and `1 - f` with `f ∈ 𝓕`, and let `ζ, ζ' ∈ ℝ` be such that
`φ = (σ g - λ id)/x + ζ > 0` and `φ' = ζ' - σ g / c > 0` on `S`. Then
`J_a(x, c; μ) ≥ x (E_{ν_a} log φ + 1 - ζ) + c (E_{ν'_a} log φ' + 1 - ζ') + λ μ - σ L_a`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); `d` is `ipm 𝓕` with `IsTestClass 𝓕`. As in
`Incognita.Statements.P002.programme_attained`, the arm enters only through `ν_a`, `ν'_a ∈ 𝒫_S`
and `L_a > 0`: the vectors `r`, `r'` and the real `l > 0`; `J_a(x, c; μ)` is
`programme 𝓕 l r r' μ x c` (in `ℝ≥0∞`). "A convex combination of functions `f` and `1 - f` with
`f ∈ 𝓕`" is membership in the convex hull of `𝓕 ∪ {1 - f : f ∈ 𝓕}` in `S → ℝ`;
`E_ρ h = ∑_y ρ(y) h(y)`. The real lower bound `s` enters as `ENNReal.ofReal s ≤ J_a` (equivalent
to `s ≤ J_a`, since `J_a ≥ 0`).
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:weak-duality`] For `g` a convex combination of `f`, `1 - f` (`f ∈ 𝓕`)
and `φ = (σ g - λ id)/x + ζ > 0`, `φ' = ζ' - σ g / c > 0` on `S`,
`J_a(x, c; μ) ≥ x (E_{ν_a} log φ + 1 - ζ) + c (E_{ν'_a} log φ' + 1 - ζ') + λ μ - σ L_a`. -/
theorem weak_duality
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (μ : ℝ) {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 ≤ σ)
    {g : S → ℝ} (hg : g ∈ convexHull ℝ (𝓕 ∪ (fun f ↦ 1 - f) '' 𝓕)) {ζ ζ' : ℝ}
    (hφ : ∀ y : S, 0 < (σ * g y - lam * y) / x + ζ)
    (hφ' : ∀ y : S, 0 < ζ' - σ * g y / c) :
    ENNReal.ofReal
        (x * (∑ y, r y * Real.log ((σ * g y - lam * y) / x + ζ) + 1 - ζ) +
          c * (∑ y, r' y * Real.log (ζ' - σ * g y / c) + 1 - ζ') + lam * μ - σ * l) ≤
      programme 𝓕 l r r' μ x c := by
  sorry

end Incognita.Statements.P002
