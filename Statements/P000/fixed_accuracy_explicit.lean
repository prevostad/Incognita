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

/-! # P000, `prop:fixedC`: the bound for a fixed accuracy with its explicit remainder, `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Proposition `prop:fixedC`, with its explicit remainder `R¹(ε)`] In the setting of the
appendix "Upper bound when `x = 1`" (`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with
`ω_ℓ → 0`; `ϑ` and `γ` the defaults; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a
sub-optimal arm `a` and the constants of [INC-P000, Definition `def:constC`]: for every
`ε ∈ (0, ε₀]` and every `L ≥ 1`,
`E[N_a(t_L)] ≤ log t_L / d_a + C₁ ε log t_L + R¹(ε)`, where
`R¹(ε) = t_(ℓ₅(ε)-1) + K + C_π(ε) + C_ε / r_ε² + C₄(ε) < ∞`.
Here `d_a = 𝒦_inf(ν_a, m⋆)`, `C₁ = 2/d_a + 4c⋆/d_a²` with `c⋆ = (2 - m⋆)/(1 - m⋆)`, and the terms
of the remainder are those of the appendix:
* `ℓ₅(ε) = ℓ₄(ε) + 1` [INC-P000, Lemma `lem:decompC`], `ℓ₄(ε)` the rank of [INC-P000, Definition
  `def:amb`];
* `C_π(ε) = (2K (1 + 1/(2ε²)) + 2C₀)(1 + 2/η₀) + 2C₀ ((1 + η₀)/(2ε²))⁴ (8/(e η₀))⁴ (1 + 2/η₀)`
  [INC-P000, Lemma `lem:sumC`], `C₀ = (4 + 2κ(m⋆ + ε₀)) e^(2(1+2η₀))`, `κ(μ) = log(1/(1 - μ))`;
* `C_ε = K + 16 ȳ (κ(m⋆ + ε) + 1)/((1 - δ) ε²)`, `ȳ = sup_ℓ x_ℓ²`, `r_ε = ε²/(2R_ε²)` (the
  paper's `ρ_ε`), `R_ε = κ(m⋆ - 2ε) - log(1 - e^(-ε/4))` (Definition `def:constC`);
* `C₄(ε) = ∑_(ℓ ∈ Act, ℓ ≥ ℓ₄(ε)) c_ℓ P(E^amb_ℓ(ε)) < ∞` [INC-P000, Lemma `lem:amb`], with
  `c_ℓ = U_(ℓ+1) + K + 16 ȳ log t_ℓ/ε²`, `E^amb_ℓ(ε)` the failure event of Definition `def:amb` on
  the reward stacks and `Act = {ℓ ≥ 1 : t_(ℓ+1) > s_ℓ}`.
`Incognita.Statements.P000.fixed_accuracy_upper` is the same bound with an unspecified `R(ε)`.

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), `n_ℓ`, `E^amb_ℓ(ε)` (`Eamb`) and the
  ranks `ℓ_W` (`lW`), `ℓ_(1,0)(ε)` (`l10`, for the runs of HY on LML's space of trajectories) and
  `ℓ₄(ε)` as in `Incognita.Statements.P000.consistency_test_sum_xone`, with the same hypotheses.
  `C₁`, `C_ε`, `R_ε`, `r_ε`, `C_π(ε)`, `C₄(ε)` are the variables `C1`, `Ce`, `R`, `r`, `Cpi`, `C4`
  with their defining equations (`Ce`, `R`, `r` as in `Incognita.Statements.P000.control_xone`,
  `Cpi` as in `Incognita.Statements.P000.sum_batch_pi_le`).
* The choices the paper leaves open are universally quantified: the bound holds for every tilt `θ`
  with the property of Lemma `lem:theta`(i) for `ν_a`, and for all ranks `lW`, `l10`, `l4` with the
  properties of `ℓ_W`, `ℓ_(1,0)(ε)`, `ℓ₄(ε)` (`l4 ≥ ℓ₀(ε) + 1` and (a)–(f) of Definition `def:amb`
  at every `ℓ' ≥ l4`), in particular for the least `l4`, the paper's `ℓ₄(ε)`. The remainder is the
  one built from these choices: `t_(ℓ₅-1)` is `g.t l4`, and `C₄(ε)` is the series from `l4`.
* `C₄(ε)` is an `ℝ≥0∞`: the `tsum` of `Incognita.Statements.P000.consistency_test_sum_xone`, its
  probabilities taken on any stacks `X : α → ℕ → Ω → ℝ`, independent with `X c k ∼ ν c`, on a
  probability space `(Ω, P)` (Definition `def:stacks`; they only depend on the law of the stacks).
  "`R¹(ε) < ∞`" is `C4 < ⊤`, the other terms being real numbers, and the bound uses `C4.toReal`,
  which is then `C₄(ε)`. All the constants are fixed before `L`: the remainder does not depend
  on `L`.
* `E[N_a(t_L)]` is the integral of `pullCount IT.action a (g.t L)` under LML's
  `trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g) (Environment.bandit ν)`, the run of HY on `ν`
  itself (not on the stacks `X`), as in `Incognita.Statements.P000.fixed_accuracy_upper`;
  `[MeasurableSingletonClass α]` (the discrete σ-algebra on the arms) is needed there. -/
theorem Incognita.Statements.P000.fixed_accuracy_explicit {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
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
    -- the constants of the bound: `C₁`, `C_ε`, `R_ε`, `r_ε`, `C_π(ε)`
    {C1 Ce R r Cpi : ℝ} (hC1 : C1 = 2 / da + 4 * cs / da ^ 2)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hR : R = Real.log (1 / (1 - (ms - 2 * ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hr : r = ε ^ 2 / (2 * R ^ 2))
    (hCpi : Cpi = (2 * Fintype.card α * (1 + 1 / (2 * ε ^ 2)) + 2 * C0) * (1 + 2 / η₀) +
      2 * C0 * ((1 + η₀) / (2 * ε ^ 2)) ^ 4 * (8 / (Real.exp 1 * η₀)) ^ 4 * (1 + 2 / η₀))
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
        (Set.Ici (Real.log (g.t ℓ'))))
    -- the series `C₄(ε)`
    {C4 : ENNReal}
    (hC4 : C4 = ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧ l4 ≤ ℓ},
        ENNReal.ofReal ((g.netSize β ((ℓ : ℕ) + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) *
          P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ}) :
    C4 < ⊤ ∧ ∀ L : ℕ, 1 ≤ L →
      ∫ ω, (Learning.pullCount Learning.IT.action a (g.t L) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hyAlg w₀ β ωs g.hyTheta g.hyGamma g :
              Learning.Algorithm Unit α ℝ) (Learning.Environment.bandit ν)) ≤
        Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) +
          -- the remainder `R¹(ε)`
          ((g.t l4 : ℝ) + Fintype.card α + Cpi + Ce / r ^ 2 + C4.toReal) := by
  sorry
