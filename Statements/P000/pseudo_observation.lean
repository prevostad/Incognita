/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:pseudo`: the pseudo-observation

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:pseudo`] Let `G` be a distribution on `[0, 1]` of mean `p`, `N ≥ 1` an
integer, `G̃ = (N G + w₀ δ_0) / (N + w₀)` and `p̃ = N p / (N + w₀)` its mean. For every
`μ ∈ [0, 1)`: (i) `𝒦_inf(G̃, μ) ≥ 𝒦_inf(G, μ)`; (ii) `N 𝒦_inf(G̃, μ) ≤ N 𝒦_inf(G, μ) + w₀ κ(μ)`;
(iii) `p - w₀ / (N + w₀) ≤ p̃ ≤ p`. In particular, `N ≥ U / 2` gives `p̃ ≥ p - 2 w₀ / U`.

Differences of form with the paper:
* `G` is a measure on `ℝ` in `Incognita.BatchedBandits.unitLaws`; `p` is `∫ x, x ∂G`. The
  pseudo-count `w₀ ≥ 0` is the parameter of HY (Definition `def:hy`: "a pseudo-count `w₀ ≥ 0`");
  `hw₀` states it. `G̃` is given with its defining equation `hGt`, the masses `N / (N + w₀)` and
  `w₀ / (N + w₀)` as `ENNReal.ofReal`; `p̃` is written `N p / (N + w₀)`.
* `𝒦_inf(·, μ)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws · μ` (the primal
  formula, as in the other frozen statements of P000; equal to the paper's dual definition for a
  law on `[0, 1]` and `μ ∈ [0, 1)`, Lemma `lem:primal`), an `ℝ≥0∞`; (ii) is written in `ℝ≥0∞`
  with `w₀ κ(μ)` as `ENNReal.ofReal (w₀ * log (1/(1-μ)))`.
* The last claim of the paper is about the statistics of HY: for an arm `c` with
  `N_c(t_ℓ) ≥ U_ℓ / 2`, `m̃_c(t_ℓ) ≥ m̂_c(t_ℓ) - 2 w₀ / U_ℓ`; the paper applies the lemma with
  `G = ν̂_c(t_ℓ)`, `N = N_c(t_ℓ)` (so `G̃ = ν̃_c(t_ℓ)`, `p̃ = m̃_c(t_ℓ)`). It is stated here
  in these terms, for every `U > 0` with `U / 2 ≤ N` (the paper's `U_ℓ ≥ 1`). -/
theorem Incognita.Statements.P000.pseudo_observation {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) {N : ℕ} (hN : 1 ≤ N) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    {Gt : MeasureTheory.Measure ℝ}
    (hGt : Gt = ENNReal.ofReal (N / (N + w₀)) • G +
      ENNReal.ofReal (w₀ / (N + w₀)) • MeasureTheory.Measure.dirac 0) :
    (∀ μ ∈ Set.Ico (0 : ℝ) 1,
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws Gt μ ∧
        (N : ENNReal) * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws Gt μ ≤
          N * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ +
            ENNReal.ofReal (w₀ * Real.log (1 / (1 - μ)))) ∧
      (∫ x, x ∂G) - w₀ / (N + w₀) ≤ N * (∫ x, x ∂G) / (N + w₀) ∧
      N * (∫ x, x ∂G) / (N + w₀) ≤ ∫ x, x ∂G ∧
      ∀ U : ℝ, 0 < U → U / 2 ≤ N → (∫ x, x ∂G) - 2 * w₀ / U ≤ N * (∫ x, x ∂G) / (N + w₀) := by
  sorry
