/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:thrA`: the threshold when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:thrA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫` having a sub-optimal arm and the constants `ε̄`, `η_g` of
[INC-P000, Definition `def:constA`]: for every `ℓ ≥ ℓ_A - 3` and every run of HY,
`Λ̂_ℓ = log t_ℓ` and `h_ℓ = h̄_ℓ = (1 - γ_ℓ) x_(ℓ-1)² log t_ℓ`: the threshold is deterministic.
Here `ℓ_A` is the rank of [INC-P000, Definition `def:ranksA`] (the smallest `ℓ ≥ 5` such that
every `ℓ' ≥ ℓ - 3` satisfies (R1)–(R3), written out as in
`Incognita.Statements.P000.ranks_xsup`), `Λ̂_ℓ` the consistency threshold and
`h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² Λ̂_ℓ` the threshold of the test at `t_ℓ` (Definition `def:hy`, (4)).

Differences of form with the paper:
* Arms, grid, instance, `m⋆` (`ms`), `Δ`, the tilts `θc` of Lemma `lem:theta` for the sub-optimal
  arms and the constants `ε̄` (`εb`), `η_g` (`ηg`) as in `Incognita.Statements.P000.ranks_xsup`
  (every choice of the tilts, modelling decision 15); the instance enters only through the
  constants of (R3). Runs as in `Incognita.Statements.P000.paced_service`: a trajectory
  `(O, A, Y)` at `ω` with rewards in `[0, 1]` and `A n ω = HY.next w₀ β ωs θ γ g n (history …)`
  (the lemma is deterministic: it holds for every sequence of rewards in `[0, 1]`, modelling
  decision 13); `ω_ℓ`, `ϑ_ℓ`, `γ_ℓ` are in their ranges for `ℓ ≥ 1`.
* "`ℓ ≥ ℓ_A - 3`" is written with the definition of `ℓ_A` unfolded: the statement is made for every
  `lA ≥ 5` from which (R1)–(R3) hold at every `ℓ' ≥ lA - 3` (`hlA`, the property of `ℓ_A` in
  `ranks_xsup`) and every `ℓ ≥ lA - 3`. This is equivalent: `ℓ_A` is such an `lA`, and every
  other one is at least `ℓ_A`.
* `Λ̂_ℓ` (`ℓ ≥ 2`, since `ℓ ≥ lA - 3 ≥ 2`) is
  `HY.threshold w₀ L_ℓ x_(ℓ-1)² h t_ℓ t_(ℓ-1) U_ℓ U_(ℓ-1)` on the history `h` of the rounds before
  `t_ℓ`, exactly as `HY.next` uses it; `L_ℓ = log t_ℓ` is `g.logEnd ℓ`. The threshold `h_ℓ` is
  given as `thr` with its defining equation (`hthr`, as in `paced_service`). -/
theorem Incognita.Statements.P000.threshold_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : lA - 3 ≤ ℓ)
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
        (g.netSize β (ℓ - 1)) = g.logEnd ℓ ∧
      thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 * g.logEnd ℓ := by
  sorry
