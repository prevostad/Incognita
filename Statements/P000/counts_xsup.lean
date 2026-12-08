/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents

/-! # P000, `lem:countsA`: the counts of `a` when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:countsA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫`, a sub-optimal arm `a` and the constants `ε̄`, `η_g` of
[INC-P000, Definition `def:constA`]: let `ε ∈ (0, ε̄]` with `D_ε > 0` and
`ℓ ≥ ℓ₁(ε, ε')` for some `ε' ∈ (0, ε̄]`. On `𝒜_(ℓ-1)`, `N_a(t_ℓ) ≥ u_ℓ(ε)`; on `𝒜_(ℓ-2)`,
`N_a(t_(ℓ-1)) ≥ u_ℓ(ε)`. Here `D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `u_ℓ(ε) = log t_(ℓ-2) / κ_ε` with
`κ_ε = κ(m⋆ + ε)` and `κ(μ) = log (1/(1-μ))`, the ranks `ℓ_A`, `ℓ₁(ε, ε')` are those of
[INC-P000, Definition `def:ranksA`], and `𝒜_k` is the event of accurate means of
[INC-P000, Definition `def:evA`] on the reward stacks.

Differences of form with the paper:
* Arms, grid, instance, `m⋆` (`ms`), `Δ`, the tilts `θc`, the constants `ε̄` (`εb`), `η_g` (`ηg`)
  and the rank `ℓ_A` (every `lA ≥ 5` with its property, `hlA`) as in
  `Incognita.Statements.P000.threshold_xsup`; the reward stacks and the run of HY on them as in
  `Incognita.Statements.P000.leader_xsup` (one outcome `X` of the stacks, values in `[0, 1]`, and a
  run whose rewards are read on `X`).
* "`ℓ ≥ ℓ₁(ε, ε')`" is written with the definition of `ℓ₁` unfolded, as in
  `Incognita.Statements.P000.ranks_xsup`: for every `l1 ≥ lA + 3` such that every `ℓ' ≥ l1`
  satisfies (T1)–(T4) at `(ε, ε')` (`hl1`, written out as in `ranks_xsup`), and every `ℓ ≥ l1`.
  This is equivalent: `ℓ₁(ε, ε')` is the least such `l1` for `lA = ℓ_A`, and a larger `lA` or `l1`
  only restricts `ℓ`. `D_ε` uses the `toReal` of the primal `dInf unitLaws (ν a) (m⋆ - 2ε)`
  (finite, as `m⋆ - 2ε < 1`).
* `u_ℓ(ε)` is written out, `Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε)))`; the counts
  `N_a(t_k)` are `Learning.pullCount A a (g.t k) ω` (cast to `ℝ`), and `U_k` is `g.netSize β k`. -/
theorem Incognita.Statements.P000.counts_xsup {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε ε' : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) (hε' : 0 < ε') (hε'b_le : ε' ≤ εb)
    (hD : 0 < (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    {l1 : ℕ} (hl1A : lA + 3 ≤ l1)
    (hl1 : ∀ ℓ' : ℕ, l1 ≤ ℓ' →
      -- (T1)
      1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
      -- (T2)
      2 * (2 * x) ^ 3 ≤ ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
        (ms - 2 * ε)).toReal - ε) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
      -- (T3)
      2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
      w₀ * Real.log (1 / (1 - (ms + εb))) ≤
        ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
      -- (T4)
      (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
        g.netSize β (ℓ' + 1))
    {ℓ : ℕ} (hℓ : l1 ≤ ℓ) :
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) →
      Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))) ≤
        Learning.pullCount A a (g.t ℓ) ω) ∧
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 2)) →
      Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))) ≤
        Learning.pullCount A a (g.t (ℓ - 1)) ω) := by
  sorry
