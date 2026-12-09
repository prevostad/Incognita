/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000, `lem:optW`: an optimal arm in `W` when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:optW`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)` with
`U_(j-1)/2 ≤ t_j^(1-δ)`, `u_j ≤ U_(j-1)/2`, `2w₀ ≤ ε U_(j-1)` and `t_(j-1) ≥ K U_(j-1)`. Then, on
`𝒟_jᶜ ∩ (𝒱⋆_j)ᶜ`:
* some optimal arm is well sampled at `t_(j-1)` (it lies in `W_(j-1)`), and the reference
  `r_(j-1)` is optimal;
* the test level is accurate: `m⋆ - 2ε ≤ μ̂_(j-1) ≤ m⋆ + ε`;
* every sub-optimal `c ∈ W_(j-1)` has `m̃_c(t_(j-1)) < m⋆ - 2ε`.
Here `U_k` is the net size of HY (Definition `def:hy`), `W_(j-1) = {c : N_c(t_(j-1)) ≥ U_(j-1)/2}`,
`r_(j-1)`, `μ̂_(j-1)` and `m̃_c(t_(j-1))` are the reference, the test level (the pseudo-mean of the
reference) and the pseudo-means of HY at `t_(j-1)`; `u_j = (1 + η₀) log t_j / (2ε²)`
(Definition `def:constC`); `𝒟_j = {∃ c, ∃ n ≥ u_j : |m̂_(c,n) - m_c| > ε}` and
`𝒱⋆_j = {∃ n ∈ [1, u_j] : n 𝒦_inf(ν̂_(a⋆,n), m₂ + ε) ≥ (1 - 4δ) log t_j}` are the events of
[INC-P000, Definition `def:evC`] on the reward stacks; `ℓ₀(ε)` is the rank of
[INC-P000, Definition `def:ranksC`].

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), the reward stacks, the run of HY on
  them and the rank `ℓ₀(ε)` (unfolded into `hj₀`, `hjy`, `lW`, `l10`) as in
  `Incognita.Statements.P000.good_high_batches_xone`; `a⋆` and the events `𝒟_jᶜ`, `𝒱⋆_j` as in
  `Incognita.Statements.P000.few_observations_xone`. The four conditions on `U_(j-1)` are kept,
  the last one included (the paper notes that its proof does not use it).
* As in `Incognita.Statements.P000.leader_xsup`: `U_(j-1)` is `g.netSize β (j - 1)` (cast to `ℝ`),
  `c ∈ W_(j-1)` is `U_(j-1) ≤ 2 N_c(t_(j-1))`, and the reference, the test level and the
  pseudo-means are `HY.reference` (with `U_(j-1)`), its `HY.pseudoMean` and `HY.pseudoMean` on the
  history of the rounds before `t_(j-1)`, with the cutoff `g.t (j - 1)`; "optimal" is
  `Bandits.gap ν c = 0`, "sub-optimal" `0 < Bandits.gap ν c`. -/
theorem Incognita.Statements.P000.opt_well_sampled_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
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
    (hjl10 : l10 ≤ j)
    (hU₁ : (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ))
    (hU₂ : (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2)
    (hU₃ : 2 * w₀ ≤ ε * g.netSize β (j - 1))
    (hU₄ : (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      X ∉ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      -- an optimal arm in `W_(j-1)`, and the reference is optimal
      ((∃ c, Bandits.gap ν c = 0 ∧
          g.netSize β (j - 1) ≤ 2 * Learning.pullCount A c (g.t (j - 1)) ω) ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.reference w₀
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1))) = 0) ∧
      -- the test level is accurate
      (ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
          (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1))) ∧
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (Incognita.BatchedBandits.HY.reference w₀
              (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1))) ≤
          ms + ε) ∧
      -- the sub-optimal arms of `W_(j-1)` look sub-optimal
      ∀ c, 0 < Bandits.gap ν c →
        g.netSize β (j - 1) ≤ 2 * Learning.pullCount A c (g.t (j - 1)) ω →
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) c < ms - 2 * ε := by
  sorry
