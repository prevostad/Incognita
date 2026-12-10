/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000, `lem:amb`: a sub-optimal arm passes the consistency test (along a run)

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:amb`, the deterministic part] In the setting of the appendix "Upper bound
when `x = 1`" (`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the
defaults; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the
constants of [INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and `ℓ ≥ ℓ₄(ε)`. Then, on
`E^amb_ℓ(ε)ᶜ`: `a ∉ {ĉ_ℓ, r_ℓ}`, `K̂_ℓ(a) ≥ ε²/8`, and `a` is rejected at `t_ℓ`.
Here, from [INC-P000, Definition `def:amb`], `ζ_ℓ = γ_ℓ d_a (1 - m⋆)/64`, `ζ'_ℓ = γ_ℓ d_a/32`,
`n_ℓ = ⌈(1 - δ) log t_ℓ/(κ(m⋆ + ε) + 1)⌉`,
`Acc_ℓ = {∀ c, ∀ n ≥ U_(ℓ-1)/2 : |m̂_(c,n) - m_c| ≤ ζ_ℓ}`,
`KC_ℓ = {∀ n ≥ n_ℓ : |𝒦_inf(ν̂_(a,n), m⋆) - d_a| ≤ ζ'_ℓ}` and
`E^amb_ℓ(ε) = 𝒟_ℓ ∪ 𝒱⋆_ℓ ∪ 𝒱^a_ℓ ∪ 𝒟_(ℓ+1) ∪ 𝒱⋆_(ℓ+1) ∪ 𝒱^a_(ℓ+1) ∪ Acc_ℓᶜ ∪ KC_ℓᶜ`, with the
events `𝒟_j`, `𝒱⋆_j`, `𝒱^a_j` of [INC-P000, Definition `def:evC`]; `ℓ₄(ε)` is the smallest
`ℓ ≥ ℓ₀(ε) + 1` such that every `ℓ' ≥ ℓ` satisfies the conditions (a)–(f) of Definition `def:amb`
(recalled in `Incognita.Statements.P000.divergence_tail_xone`); `d_a = 𝒦_inf(ν_a, m⋆)`,
`κ(μ) = log(1/(1 - μ))`; `a` is rejected at `t_ℓ` if `K̂_ℓ(a) > 0` and `N_a(t_ℓ) K̂_ℓ(a) ≥ h_ℓ`,
with `h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² Λ̂_ℓ` (Definition `def:hy`).

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), the reward stacks `X`, the run of HY
  on them and the ranks `ℓ_W` (`lW`), `ℓ_(1,0)(ε)` (`l10`, for the runs of HY on the sample space
  `Ω` of the run) as in `Incognita.Statements.P000.pulls_xone`; `C₀`, `ȳ`, `n_ℓ` and the rank
  `ℓ₄(ε)` (unfolded into every `l4` with its property, `hl4₀`, `hl4`) as in
  `Incognita.Statements.P000.divergence_tail_xone`: the statement for every such `l4` and every
  `ℓ ≥ l4` is the paper's for the least one, `ℓ₄(ε)` (modelling decision 22).
* `E^amb_ℓ(ε)` is the function `Eamb` with its defining equation (`hEamb`): `𝒟_j`, `𝒱⋆_j`, `𝒱^a_j`
  are `(EvA.accurate ν ε (2 u_j))ᶜ`, `EvC.optExplored a⋆ (m⋆ - Δ + ε) ((1 - 4δ) log t_j) u_j` and
  `EvC.exploredClimbs a m⋆ ε ((1 - 4δ) log t_j) u_j` with `u_j = (1 + η₀) log t_j/(2ε²)`, as in
  `Incognita.Statements.P000.control_xone`; `Acc_ℓ` is `EvA.accurate ν ζ_ℓ U_(ℓ-1)` (every count
  `n ≥ 1` with `U_(ℓ-1) ≤ 2n`; the paper's `m̂_(c,n)` is defined for `n ≥ 1`); `KC_ℓᶜ` is
  `EvA.lowDiv a m⋆ (d_a - ζ'_ℓ) n_ℓ ∪ EvA.highDiv a m⋆ (ofReal (d_a + ζ'_ℓ)) n_ℓ`, as in
  `divergence_tail_xone`. "On `E^amb_ℓ(ε)ᶜ`" is the implication `X ∉ Eamb ℓ → …`.
* The leader `ĉ_ℓ`, the reference `r_ℓ` and `K̂_ℓ` are `HY.leader`, `HY.reference` (with `U_ℓ`) and
  `HY.testKinf` (with `U_ℓ`) on the history of the rounds before `t_ℓ`, with the cutoff `g.t ℓ`
  (in `ℝ≥0∞`); "rejected" is written as in `Incognita.Statements.P000.good_batch_xsup`, with the
  threshold `h_ℓ` the variable `thr` with its defining equation (`hthr`, as in
  `batch_structure_xsup`); `N_a(t_ℓ)` is `pullCount A a (g.t ℓ) ω`. -/
theorem Incognita.Statements.P000.consistency_test_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ C0 yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    (hC0 : C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)))
    (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (n : ℕ → ℕ) (hn : ∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (g.t ℓ) /
      (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊)
    -- the failure event `E^amb_ℓ(ε)`
    (Eamb : ℕ → Set (α → ℕ → ℝ))
    (hEamb : ∀ ℓ, Eamb ℓ =
      (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν (g.hyGamma ℓ * da * (1 - ms) / 64)
          (g.netSize β (ℓ - 1)))ᶜ ∪
        (Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
          Incognita.BatchedBandits.EvA.highDiv a ms
            (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
    {l4 : ℕ}
    (hl4₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t (l4 - 1)) ∧
      (∀ j' : ℕ, l4 - 1 ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
      lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1)
    -- and (a)–(f) at every `ℓ' ≥ l4`
    (hl4 : ∀ ℓ' : ℕ, l4 ≤ ℓ' →
      -- (a)
      (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
        (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2 ∧
        2 * w₀ ≤ ε * g.netSize β (j - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) ∧
      -- (b)
      yb * Real.log (g.t ℓ') ≤ (g.netSize β ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
      -- (c)
      Real.exp 1 ≤ (n ℓ' : ℝ) ∧
      16 * yb / (g.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
      -- (d)
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ g.hyGamma ℓ' * da / 32 * n ℓ' ∧
      2 * w₀ / g.netSize β ℓ' ≤ g.hyGamma ℓ' * da * (1 - ms) / 64 ∧
      2 * (g.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
      -- (e)
      16 ≤ Real.log (g.t ℓ') ∧ Real.log (g.t ℓ') / 4 ≤ Real.log (g.t (ℓ' - 2)) ∧
      -- (f)
      AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
        (Set.Ici (Real.log (g.t ℓ'))))
    {ℓ : ℕ} (hℓ : l4 ≤ ℓ)
    -- the threshold `h_ℓ`
    (thr : ℝ) (hthr : thr = (1 - g.hyGamma ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    X ∉ Eamb ℓ →
      a ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) ∧
      a ≠ Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (g.netSize β ℓ) ∧
      ENNReal.ofReal (ε ^ 2 / 8) ≤ Incognita.BatchedBandits.HY.testKinf w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a ∧
      -- `a` is rejected at `t_ℓ`
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) a ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) a) := by
  sorry
