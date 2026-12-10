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

/-! # P000, `lem:amb`: the nets paid for an ambiguous arm have a finite total

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:amb`, the series `C₄(ε)`] In the setting of the appendix "Upper bound
when `x = 1`" (`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the
defaults; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a`, the
constants of [INC-P000, Definition `def:constC`] and the reward stacks, independent with
`X_(c,k) ∼ ν_c` (Definition `def:stacks`): let `ε ∈ (0, ε₀]`. Then
`C₄(ε) = ∑_(ℓ ∈ Act, ℓ ≥ ℓ₄(ε)) c_ℓ P(E^amb_ℓ(ε)) < ∞`.
Here, from [INC-P000, Definition `def:amb`], `c_ℓ = U_(ℓ+1) + K + 16 ȳ log t_ℓ/ε²` (the cost of a
net and of the IMED phase in an activated batch, `ȳ = sup_ℓ x_ℓ²`), `E^amb_ℓ(ε)` is the failure
event and `ℓ₄(ε)` the rank of that definition, all as in
`Incognita.Statements.P000.consistency_test_xone`; `Act = {ℓ ≥ 1 : t_(ℓ+1) > s_ℓ}` is the set of
the batches `ℓ` whose next batch is activated [INC-P000, Definition `def:hy-vocab`].

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), `n_ℓ`, the random stacks and the ranks
  `ℓ_W` (`lW`), `ℓ_(1,0)(ε)` (`l10`, for the runs of HY on LML's space of trajectories) and
  `ℓ₄(ε)` (every `l4` with its property, `hl4₀`, `hl4`) as in
  `Incognita.Statements.P000.divergence_tail_xone`; `E^amb_ℓ(ε)` is the function `Eamb` with its
  defining equation, as in `Incognita.Statements.P000.consistency_test_xone`.
* The series is a `tsum` in `ℝ≥0∞` over the subtype of the batches `ℓ ∈ Act` with `ℓ ≥ l4`
  (`ℓ ∈ Act` is `1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)`, as in
  `Incognita.Statements.P000.activated_sparse`), of `ENNReal.ofReal c_ℓ` times the probability of
  the set of outcomes `Eamb ℓ` (as in `Incognita.Statements.P000.bad_events_xsup`); "`< ∞`" is
  `< ⊤`. The statement for every `l4` with the property of `ℓ₄(ε)` is the paper's for the least
  one: the series from `ℓ₄(ε)` and from a larger `l4` differ by finitely many finite terms
  (`c_ℓ < ∞`, probabilities at most `1`). -/
theorem Incognita.Statements.P000.consistency_test_sum_xone {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α]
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
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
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
        (Set.Ici (Real.log (g.t ℓ')))) :
    ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧ l4 ≤ ℓ},
        ENNReal.ofReal ((g.netSize β ((ℓ : ℕ) + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) *
          P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ} < ⊤ := by
  sorry
