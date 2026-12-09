/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000, `lem:fewC`: few observations when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:fewC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)`. Then
`𝒟_jᶜ ∩ 𝒰_j ⊂ 𝒱⋆_j` and `𝒟_jᶜ ∩ {m̂_a(t_(j-1)) ≥ m⋆ - 3ε} ⊂ 𝒱^a_j`.
Here, with `u_j = (1 + η₀) log t_j / (2ε²)` (Definition `def:constC`), the events of
[INC-P000, Definition `def:evC`] on the reward stacks are
`𝒟_j = {∃ c, ∃ n ≥ u_j : |m̂_(c,n) - m_c| > ε}`,
`𝒱⋆_j = {∃ n ∈ [1, u_j] : n 𝒦_inf(ν̂_(a⋆,n), m₂ + ε) ≥ (1 - 4δ) log t_j}` and
`𝒱^a_j = {∃ 1 ≤ n ≤ n' ≤ u_j : n 𝒦_inf(ν̂_(a,n), m⋆ + ε) ≥ (1 - 4δ) log t_j, m̂_(a,n') ≥ m⋆ - 3ε}`;
the class `𝒰_j = {m̃⋆_(j-1) < m⋆ - 2ε}` (the leader is unreliable) reads the pseudo-mean `m̃⋆_(j-1)`
of the leader of HY at `t_(j-1)`; `m̂_a(t_(j-1)) = m̂_(a, N_a(t_(j-1)))` (Definition `def:stacks`);
and `ℓ₀(ε)` is the rank of [INC-P000, Definition `def:ranksC`].

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), the reward stacks, the run of HY on
  them and the rank `ℓ₀(ε)` (unfolded into `hj₀`, `hjy`, `lW`, `l10`) as in
  `Incognita.Statements.P000.good_high_batches_xone`. An optimal arm `a⋆` is `as` with
  `Bandits.gap ν as = 0` (the inclusions hold for every optimal arm).
* `𝒟_jᶜ` is `Incognita.BatchedBandits.EvA.accurate ν ε (2 u_j)` (as in `good_high_batches_xone`),
  `𝒱⋆_j` is `Incognita.BatchedBandits.EvC.optExplored as (m⋆ - Δ + ε) ((1 - 4δ) log t_j) u_j` and
  `𝒱^a_j` is `Incognita.BatchedBandits.EvC.exploredClimbs a m⋆ ε ((1 - 4δ) log t_j) u_j`; the
  inclusions are implications for the outcome `X` of the stacks. The class `𝒰_j` and the mean
  `m̂_a(t_(j-1))` are read on the run: `m̃⋆_(j-1)` is `HY.pseudoMean` of `HY.leader` on the history
  of the rounds before `t_(j-1)`, and `m̂_a(t_(j-1))` is the mean of the first `N_a(t_(j-1))`
  values of the stack of `a` (as in `Incognita.Statements.P000.leader_xsup`; `0` when
  `N_a(t_(j-1)) = 0`, a case the paper does not name, where the hypothesis
  `m̂_a(t_(j-1)) ≥ m⋆ - 3ε` fails since `m⋆ - 3ε > 0`). -/
theorem Incognita.Statements.P000.few_observations_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    (hjl10 : l10 ≤ j) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      -- `𝒟_jᶜ ∩ 𝒰_j ⊂ 𝒱⋆_j`
      (Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) (Incognita.BatchedBandits.HY.leader w₀
            (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))) < ms - 2 * ε →
        X ∈ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) ∧
      -- `𝒟_jᶜ ∩ {m̂_a(t_(j-1)) ≥ m⋆ - 3ε} ⊂ 𝒱^a_j`
      (ms - 3 * ε ≤ (∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω), X a k) /
          Learning.pullCount A a (g.t (j - 1)) ω →
        X ∈ Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) := by
  sorry
