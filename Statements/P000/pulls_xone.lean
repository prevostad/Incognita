/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000, `lem:pullsC`: the pulls of `a` when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:pullsC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and let `j` satisfy the assumptions of
[INC-P000, Lemma `lem:optW`]. Assume that the outcome is in `(𝒢_j ∪ 𝒪_j) ∩ 𝒟_jᶜ ∩ (𝒱⋆_j)ᶜ`, and let
`D = 𝒦_inf(ν̂_a(t_(j-1)), m⋆ - 2ε)`. Then:
(i) `a` is neither the leader `ĉ_(j-1)` nor the reference `r_(j-1)`, and
`K̃_(j-1)(a) ≥ K̂_(j-1)(a) ≥ D ≥ ε²/8`; if moreover the outcome is in `𝒢_j`, then `D > D'_ε`.
(ii) If batch `j` is not activated, or `a` is rejected at `t_(j-1)`, and if `a` is pulled in batch
`j`, then `N_a(t_j) ≤ K + (1 + ω_(j-1)) x_(j-1)² log t_j / D`.
(iii) If batch `j` is activated and `a` is ambiguous at `t_(j-1)`, then
`N_a(t_j) - N_a(t_(j-1)) ≤ c_(j-1)`.
Here `D'_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε` (Definition `def:constC`), the classes
`𝒢_j = {m̃⋆_(j-1) ≥ m⋆ - 2ε, D > D'_ε}` and
`𝒪_j = {m̃⋆_(j-1) ≥ m⋆ - 2ε, D ≤ D'_ε, m̂_a(t_(j-1)) < m⋆ - 3ε}` (Definition `def:evC`),
`c_ℓ = U_(ℓ+1) + K + 16 ȳ log t_ℓ / ε²` with `ȳ = sup_ℓ x_ℓ²` (Definitions `def:amb`,
`def:constC`); batch `j` is activated if `t_j > s_(j-1)`, the end of the IMED phase
(Definition `def:hy-vocab`); `a` is rejected at `t_(j-1)` if `K̂_(j-1)(a) > 0` and
`N_a(t_(j-1)) K̂_(j-1)(a) ≥ h_(j-1)`, ambiguous otherwise (Definition `def:hy`).

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), the reward stacks, the run of HY on
  them, the rank `ℓ₀(ε)` (unfolded into `hj₀`, `hjy`, `lW`, `l10`), the four conditions of
  `lem:optW` on `U_(j-1)` and the events `𝒟_jᶜ`, `𝒱⋆_j` as in
  `Incognita.Statements.P000.opt_well_sampled_xone`.
* `ν̂_a(t_(j-1))` is the empirical law of the first `N_a(t_(j-1))` values of the stack of `a`,
  `N⁻¹ • ∑_(k < N) δ_(X a k)` (Lemma `lem:stacks`(ii)), and `m̂_a(t_(j-1))` their mean, as in
  `Incognita.Statements.P000.few_observations_xone`; `D` is the primal `dInf unitLaws` of that law
  (in `ℝ≥0∞`, finite since the values lie in `[0, 1]` and `m⋆ - 2ε < 1`), and `D'_ε` the variable
  `Dp` with its defining equation (the `toReal` of the primal `dInf`, positive by
  `lem:constC`(b), so `D > D'_ε` and `D ≤ D'_ε` are written `ofReal D'_ε < D`, `D ≤ ofReal D'_ε`).
  The classes read the run as in `few_observations_xone`; "in `𝒢_j ∪ 𝒪_j`" is the condition on
  the leader and the disjunction of the two other conditions. In (ii) the division by `D` is by
  its `toReal` (`D ≥ ε²/8 > 0` and `D < ∞` by (i)). The claim "in `𝒢_j`, `D > D'_ε`" restates the
  definition of `𝒢_j` and is kept.
* The leader, the reference, `K̃_(j-1)`, `K̂_(j-1)` are `HY.leader`, `HY.reference` (with
  `U_(j-1)`), `HY.imedKinf`, `HY.testKinf` (with `U_(j-1)`) on the history of the rounds before
  `t_(j-1)`, with the cutoff `g.t (j - 1)` (in `ℝ≥0∞`); "activated" is
  `g.imedEnd g.hyTheta (j - 1) < g.t j`; "rejected" is written as in
  `Incognita.Statements.P000.good_batch_xsup`, with the threshold `h_(j-1)` the variable `thr` with
  its defining equation (`hthr`, at the index `j - 1`, as in `batch_structure_xsup`); "ambiguous"
  is its negation (`a` is not the leader by (i)). `ȳ` is the variable `yb` with its defining
  equation (a real supremum of a bounded sequence, `x_ℓ → 1`).
* "`a` is pulled in batch `j`" is `N_a(t_(j-1)) < N_a(t_j)`; `N_a(t)` is `pullCount A a t ω`,
  the pulls in the paper's rounds `1, …, t`; the bounds are in `ℝ` with `K = Fintype.card α`. -/
theorem Incognita.Statements.P000.pulls_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {cs ε₀ η₀ δ yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀))) (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Dp : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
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
    -- the assumptions of `lem:optW` on `U_(j-1)`
    (hU₁ : (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ))
    (hU₂ : (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2)
    (hU₃ : 2 * w₀ ≤ ε * g.netSize β (j - 1))
    (hU₄ : (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1))
    -- the threshold `h_(j-1)`
    (thr : ℝ) (hthr : thr = (1 - g.hyGamma (j - 1)) * g.ratio (j - 2) ^ 2 *
      (if j - 1 = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd (j - 1)) (g.ratio (j - 2) ^ 2)
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.t (j - 2))
          (g.netSize β (j - 1)) (g.netSize β (j - 2)))) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      X ∉ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      -- the outcome is in `𝒢_j ∪ 𝒪_j`
      ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀
        (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
        (Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1))) →
      (ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
            ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
              MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ∨
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ≤ ENNReal.ofReal Dp ∧
          (∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω), X a k) /
            Learning.pullCount A a (g.t (j - 1)) ω < ms - 3 * ε)) →
      -- (i)
      (a ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) ∧
        a ≠ Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) (g.netSize β (j - 1)) ∧
        Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1)) a ≤
          Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) a ∧
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ≤
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
        ENNReal.ofReal (ε ^ 2 / 8) ≤ LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ∧
        (ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) →
          ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε))) ∧
      -- (ii)
      ((¬ g.imedEnd g.hyTheta (j - 1) < g.t j ∨
          (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
            ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t (j - 1)) ω : ENNReal) *
              Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                (g.t (j - 1)) (g.netSize β (j - 1)) a)) →
        Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω →
        (Learning.pullCount A a (g.t j) ω : ℝ) ≤ Fintype.card α +
          (1 + ωs (j - 1)) * g.ratio (j - 1) ^ 2 * Real.log (g.t j) /
            (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
              (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
                ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                  MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε)).toReal) ∧
      -- (iii)
      (g.imedEnd g.hyTheta (j - 1) < g.t j →
        ¬ (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
            ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t (j - 1)) ω : ENNReal) *
              Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                (g.t (j - 1)) (g.netSize β (j - 1)) a) →
        (Learning.pullCount A a (g.t j) ω : ℝ) - Learning.pullCount A a (g.t (j - 1)) ω ≤
          g.netSize β j + Fintype.card α + 16 * yb * Real.log (g.t (j - 1)) / ε ^ 2) := by
  sorry
