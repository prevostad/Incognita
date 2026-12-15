/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:limits`: limits for the full postponement `Π^(∞)`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:limits`(i)–(ii), the full postponement `Π^(∞)`] Lemma `lem:limits` for
the variant with known batch ends (`g̃ = g`, `T_k = t_(k+1)`, `E' = E_(ν, π^(∞),g)`,
`e_c(t) = E_(ν, π^g)[N_c(t)]`): let `x, ρ ∈ (1, ∞)`, `γ ∈ (0, ∞)`, and assume `g ∈ 𝒢_x`,
`lim_k e_c(t_k) / log t_k = x² γ`, `limsup_t e_c(t) / log t ≤ x² γ` and
`lim_k log t_(k+1) / log t_k = ρ`. Then (i) `E'[N_c(t_k)] / log t_k → x² γ` and
`limsup_t E'[N_c(t)] / log t = x² γ`; (ii) there is `k₁`, depending only on `g` (not on `ν` nor
`c`), such that `t*_k` is defined for `k ≥ k₁`, and `limsup_k E'[N_c(t*_k)] / log t*_k ≤ x² γ / ρ`;
in particular `liminf_t E'[N_c(t)] / log t ≤ x² γ / ρ`.

Differences of form with the paper: those of `Incognita.Statements.P011.limits`, with `π g`, the
grid `g` and the window ends `T_k = t (k + 1)` in place of `π g̃`, `g̃` and `⌈t̃_k ^ y⌉₊` (the full
postponement `Incognita.BatchedBandits.fullPostponement π hdet`). -/
theorem Incognita.Statements.P011.limits_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x ρ : ℝ} (hx : 1 < x) (hρ : 1 < ρ)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (hT : Filter.Tendsto (fun k : ℕ ↦ Real.log (g.t (k + 1)) / Real.log (g.t k))
      Filter.atTop (nhds ρ)) :
    let L : ℕ → ℝ := fun k ↦ 1 + Real.log (g.t k)
    let tstar : ℕ → ℕ := fun k ↦
      g.t k + ⌊((g.t (k + 1) - g.t k : ℕ) : ℝ) / L k ^ (2 * Fintype.card α + 4)⌋₊
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧
      (∀ k : ℕ, k₁ ≤ k → (Fintype.card α : ℝ) + 1 ≤ L k ^ 4 ∧
        L k ^ (2 * Fintype.card α + 4) ≤ ((g.t (k + 1) - g.t k : ℕ) : ℝ)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α),
        let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))
        let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
            (Learning.Environment.bandit ν))
        ∀ γ : ℝ, 0 < γ →
          Filter.Tendsto (fun k ↦ e (g.t k) / Real.log (g.t k)) Filter.atTop
            (nhds (x ^ 2 * γ)) →
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e t / Real.log t < c') →
          Filter.Tendsto (fun k ↦ e' (g.t k) / Real.log (g.t k)) Filter.atTop
            (nhds (x ^ 2 * γ)) ∧
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') ∧
          (∀ c' < x ^ 2 * γ, ∃ᶠ t : ℕ in Filter.atTop, c' < e' t / Real.log t) ∧
          (∀ c' > x ^ 2 * γ / ρ, ∀ᶠ k : ℕ in Filter.atTop,
            e' (tstar k) / Real.log (tstar k) < c') ∧
          (∀ c' > x ^ 2 * γ / ρ, ∃ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') := by
  sorry
