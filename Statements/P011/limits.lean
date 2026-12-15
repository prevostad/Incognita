/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:limits`: limits for the postponement `Π^y`

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:limits`(i)–(ii), the postponement `Π^y`] In the setting of
Proposition `prop:postpone` (`y ∈ (1, ∞)`, `Π` a deterministic learner of `𝓜_0`, a grid `g`, an
instance `ν`, an arm `c`), let `x ∈ (1, ∞)`, `γ ∈ (0, ∞)` and `ρ ∈ (1, ∞)`, and assume that
`g̃ ∈ 𝒢_x`, `lim_k e_c(t̃_k) / log t̃_k = x² γ`, `limsup_t e_c(t) / log t ≤ x² γ` and
`lim_k log T_k / log t̃_k = ρ`. Then
(i) `E'[N_c(t̃_k)] / log t̃_k → x² γ` and `limsup_t E'[N_c(t)] / log t = x² γ`;
(ii) there is `k₁`, depending only on `g̃` and on the windows (not on `ν` nor `c`), such that the
round `t*_k` of Proposition `prop:postpone`(c) is defined for `k ≥ k₁`, and
`limsup_k E'[N_c(t*_k)] / log t*_k ≤ x² γ / ρ`; in particular
`liminf_t E'[N_c(t)] / log t ≤ x² γ / ρ`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.postpone`
(`e_c`, `E'`, `T_k = ⌈t̃_k ^ y⌉₊`, `L_k`, `Δ_k`, `t*_k`), the encodings of the lower and upper
limits of `Incognita.Statements.P011.main_lower` (blueprint, decision 7), and:
* The order of the quantifiers expresses that `k₁` depends neither on `ν` nor on `c`: `x`, `ρ` and
  the hypotheses on `g̃` and on the windows (`hg`, `hT`) come first, then `k₁`, then `ν`, `c`, `γ`
  and the hypotheses on `e_c`. "`t*_k` is defined for `k ≥ k₁`" is: the two hypotheses of
  Proposition `prop:postpone`(c), `L_k⁴ ≥ K + 1` and `Δ_k ≥ L_k^(2K+4)`, hold for every `k ≥ k₁`.
  The statement also says `k₁ ≥ 1`, as the proof chooses it (`t*_k` is defined for `k ≥ 1`).
* `t*_k = t̃_k + ⌊Δ_k / L_k^(2K+4)⌋₊` is written for every `k`; the `limsup` over `k` reads it only
  for large `k`.
* "`g̃ ∈ 𝒢_x`" is `Tendsto (g.thin hy).ratio atTop (nhds x)`.
* The full postponement `Π^(∞)` ("for either variant") is the frozen statement
  `Incognita.Statements.P011.limits_full`.
* The hypothesis `hK` (`K ≥ 2` arms) is the setting of the paper (Definition `def:instance`). -/
theorem Incognita.Statements.P011.limits {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x ρ : ℝ} (hx : 1 < x) (hρ : 1 < ρ)
    (hg : Filter.Tendsto (g.thin hy).ratio Filter.atTop (nhds x))
    (hT : Filter.Tendsto (fun k : ℕ ↦ Real.log (⌈((g.thin hy).t k : ℝ) ^ y⌉₊ : ℕ) /
      Real.log ((g.thin hy).t k)) Filter.atTop (nhds ρ)) :
    let s : ℕ → ℕ := (g.thin hy).t
    let T : ℕ → ℕ := fun k ↦ ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
    let L : ℕ → ℝ := fun k ↦ 1 + Real.log ((g.thin hy).t k)
    let tstar : ℕ → ℕ := fun k ↦
      s k + ⌊((T k - s k : ℕ) : ℝ) / L k ^ (2 * Fintype.card α + 4)⌋₊
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧
      (∀ k : ℕ, k₁ ≤ k → (Fintype.card α : ℝ) + 1 ≤ L k ^ 4 ∧
        L k ^ (2 * Fintype.card α + 4) ≤ ((T k - s k : ℕ) : ℝ)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α),
        let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν))
        let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
            (Learning.Environment.bandit ν))
        ∀ γ : ℝ, 0 < γ →
          Filter.Tendsto (fun k ↦ e (s k) / Real.log (s k)) Filter.atTop (nhds (x ^ 2 * γ)) →
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e t / Real.log t < c') →
          Filter.Tendsto (fun k ↦ e' (s k) / Real.log (s k)) Filter.atTop (nhds (x ^ 2 * γ)) ∧
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') ∧
          (∀ c' < x ^ 2 * γ, ∃ᶠ t : ℕ in Filter.atTop, c' < e' t / Real.log t) ∧
          (∀ c' > x ^ 2 * γ / ρ, ∀ᶠ k : ℕ in Filter.atTop,
            e' (tstar k) / Real.log (tstar k) < c') ∧
          (∀ c' > x ^ 2 * γ / ρ, ∃ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') := by
  sorry
