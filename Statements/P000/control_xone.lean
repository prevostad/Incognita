/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:controlC`: the control lemmas when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:controlC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a`, the constants of
[INC-P000, Definition `def:constC`] and the events of [INC-P000, Definition `def:evC`] on the
reward stacks, which are independent with `X_(c,k) ∼ ν_c` (Definition `def:stacks`): let
`ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)`. Then
(a) `P(𝒟_j) ≤ 2K/(1 - e^(-2ε²)) t_j^(-(1+η₀))`;
(b) `P(𝒱⋆_j) ≤ C₀ u_j³ t_j^(-(1+η₀))`;
(c) `P(𝒱^a_j) ≤ C₀ u_j⁴ t_j^(-(1+η₀))`;
(d) for every `L`, `E[C_ε ∑_(n=1)^(t_L) n 𝟙(𝒦_inf(ν̂_(a,n), m⋆ - 2ε) ≤ D'_ε)] ≤ C_ε / r_ε²`.
Here `u_j = (1 + η₀) log t_j / (2ε²)`, `C₀ = (4 + 2κ(m⋆ + ε₀)) e^(2(1+2η₀))`,
`D'_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `C_ε = K + 16 ȳ (κ(m⋆ + ε) + 1)/((1 - δ) ε²)` with
`ȳ = sup_ℓ x_ℓ²`, `R_ε = κ(m⋆ - 2ε) - log(1 - e^(-ε/4))`, `r_ε = ε²/(2R_ε²)` and
`κ(μ) = log(1/(1 - μ))`; `ℓ₀(ε)` is the rank of [INC-P000, Definition `def:ranksC`].

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), the rank `ℓ₀(ε)` (unfolded into
  `hj₀`, `hjy`, `lW`, `l10`) and the events `𝒟_j = (EvA.accurate ν ε (2 u_j))ᶜ`,
  `𝒱⋆_j = EvC.optExplored a⋆ (m⋆ - Δ + ε) ((1 - 4δ) log t_j) u_j` and
  `𝒱^a_j = EvC.exploredClimbs a m⋆ ε ((1 - 4δ) log t_j) u_j` as in
  `Incognita.Statements.P000.few_observations_xone`. The rank `ℓ_(1,0)(ε)` quantifies over the
  runs of HY (Lemma `lem:levelC`); with no run in this lemma, they are the runs on LML's space of
  trajectories `ℕ → Unit × α × ℝ` (any nonempty sample space gives the same runs: the property
  reads each run at one point).
* The stacks are random variables `X : α → ℕ → Ω → ℝ` on a probability space `(Ω, P)`, indexed
  from `0`, independent with `X c k ∼ ν c`, and an event `E` (a set of outcomes) has the
  probability `P {ω | (fun c k ↦ X c k ω) ∈ E}`, in `ℝ≥0∞`, as in
  `Incognita.Statements.P000.bad_events_xsup`; the bounds are `ENNReal.ofReal` of the paper's.
* `C₀`, `D'_ε`, `C_ε`, `ȳ`, `R_ε`, `r_ε` are the variables `C0`, `Dp`, `Ce`, `yb`, `R`, `r` with
  their defining equations (`ȳ` a real supremum of a bounded sequence, `x_ℓ → 1`). In (d) the
  expectation of the sum is written as the sum `∑_(n=1)^(t_L) n P(𝒦_inf(ν̂_(a,n), m⋆ - 2ε) ≤ D'_ε)`
  (linearity; with the outer measure of the events, so the bound is not weakened), times `C_ε`;
  `𝒦_inf(ν̂_(a,n), ·)` is the primal `dInf unitLaws` of the empirical law of the first `n` values of
  the stack of `a`, and `≤ D'_ε` is `≤ ofReal D'_ε` (`D'_ε > 0` by `lem:constC`(b)). -/
theorem Incognita.Statements.P000.control_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {Dp Ce R r : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hR : R = Real.log (1 / (1 - (ms - 2 * ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hr : r = ε ^ 2 / (2 * R ^ 2))
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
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
    -- `j ≥ ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → (ℕ → Unit × α × ℝ) → Unit) (A' : ℕ → (ℕ → Unit × α × ℝ) → α)
        (Y' : ℕ → (ℕ → Unit × α × ℝ) → ℝ) (ω' : ℕ → Unit × α × ℝ),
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
    -- (a)
    P {ω | (fun c k ↦ X c k ω) ∉ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))} ≤
      ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (b)
    P {ω | (fun c k ↦ X c k ω) ∈ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} ≤
      ENNReal.ofReal (C0 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 3 *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (c)
    P {ω | (fun c k ↦ X c k ω) ∈ Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} ≤
      ENNReal.ofReal (C0 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 4 *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (d)
    ∀ L : ℕ, ENNReal.ofReal Ce * ∑ n ∈ Finset.Icc 1 (g.t L), (n : ENNReal) *
        P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (X a i ω))
          (ms - 2 * ε) ≤ ENNReal.ofReal Dp} ≤
      ENNReal.ofReal (Ce / r ^ 2) := by
  sorry
