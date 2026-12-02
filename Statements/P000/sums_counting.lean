/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # P000, `lem:sums`(iv), (v): counting and layer cake

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sums`(iv), (v)]
(iv) (counting) Let `i₀ ≤ j`, `0 = λ_(i₀-1) ≤ λ_(i₀) ≤ ⋯ ≤ λ_j` reals, `v_i = ⌈λ_i⌉`, `β > 0`
and `g ≥ 0` non-increasing on `[0, ∞)`. Then
`∑_{i=i₀}^j (v_i - v_(i-1)) g(λ_i^(1/β)) ≤ ∑_{n≥0} g(n^(1/β))`.
(v) (layer cake) Let `0 = v_(i₀-1) ≤ v_(i₀) ≤ ⋯ ≤ v_j` and events `E_(i₀), …, E_j`. Then
`max_{i₀≤i≤j} v_i 1(E_i) ≤ ∑_{i=i₀}^j (v_i - v_(i-1)) 1(⋃_{i'=i}^j E_(i'))`.

Differences of form with the paper:
* The indices are integers (`ℤ`), as in the paper, so that `i₀ - 1` is an index; the sequences
  are `lam v : ℤ → ℝ`, nondecreasing on `[i₀ - 1, j]` (`MonotoneOn … (Set.Icc (i₀ - 1) j)`), and
  the sums are over `Finset.Icc i₀ j`. `v_i = ⌈λ_i⌉` is `Int.ceil`, cast to `ℝ`.
* (iv): `g : ℝ → ℝ` with `g x ≥ 0` for `x ≥ 0` and `AntitoneOn g (Set.Ici 0)`; powers are
  `Real.rpow`. The series `∑_{n≥0} g(n^(1/β))` may diverge: the inequality is written in `ℝ≥0∞`,
  `ENNReal.ofReal` of the (nonnegative) left side against the `tsum` of `ENNReal.ofReal` of the
  terms.
* (v): the events are sets `E : ℤ → Set Ω` of any type `Ω` and the inequality is between
  functions of `ω`, with indicators `Set.indicator … (fun _ ↦ 1)`; `max_{i₀≤i≤j} x_i ≤ y` is
  written `x_i ≤ y` for every `i ∈ [i₀, j]`. -/
theorem Incognita.Statements.P000.sums_counting :
    (∀ (i₀ j : ℤ) (lam : ℤ → ℝ) (β : ℝ) (g : ℝ → ℝ), i₀ ≤ j → lam (i₀ - 1) = 0 →
        MonotoneOn lam (Set.Icc (i₀ - 1) j) → 0 < β → (∀ x, 0 ≤ x → 0 ≤ g x) →
        AntitoneOn g (Set.Ici 0) →
        ENNReal.ofReal (∑ i ∈ Finset.Icc i₀ j,
            ((⌈lam i⌉ : ℝ) - ⌈lam (i - 1)⌉) * g (lam i ^ (1 / β))) ≤
          ∑' n : ℕ, ENNReal.ofReal (g ((n : ℝ) ^ (1 / β)))) ∧
      ∀ {Ω : Type*} (i₀ j : ℤ) (v : ℤ → ℝ) (E : ℤ → Set Ω), i₀ ≤ j → v (i₀ - 1) = 0 →
        MonotoneOn v (Set.Icc (i₀ - 1) j) → ∀ ω : Ω, ∀ i ∈ Finset.Icc i₀ j,
          v i * (E i).indicator (fun _ ↦ (1 : ℝ)) ω ≤
            ∑ k ∈ Finset.Icc i₀ j,
              (v k - v (k - 1)) * (⋃ i' ∈ Finset.Icc k j, E i').indicator (fun _ ↦ (1 : ℝ)) ω := by
  sorry
