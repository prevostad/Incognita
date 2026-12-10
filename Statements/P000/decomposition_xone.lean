/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000, `lem:decompC`: the decomposition of the pulls of `a` when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:decompC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and `ℓ₅(ε) = ℓ₄(ε) + 1`. For every
`L ≥ ℓ₅(ε)`,
`N_a(t_L) ≤ log t_L/d_a + C₁ ε log t_L + t_(ℓ₅-1) + K + ∑_(j=ℓ₅)^L B_j [𝟙(𝒟_j) + 𝟙(𝒱⋆_j) + 𝟙(𝒱^a_j)]
  + C_ε ∑_(n=1)^(t_L) n 𝟙(𝒦_inf(ν̂_(a,n), m⋆ - 2ε) ≤ D'_ε)
  + ∑_(ℓ ∈ Act, ℓ₅-1 ≤ ℓ ≤ L-1) c_ℓ 𝟙(E^amb_ℓ(ε))`.
Here `d_a = 𝒦_inf(ν_a, m⋆)`, `C₁ = 2/d_a + 4c⋆/d_a²` with `c⋆ = (2 - m⋆)/(1 - m⋆)`,
`D'_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `C_ε = K + 16 ȳ (κ(m⋆ + ε) + 1)/((1 - δ) ε²)` with
`ȳ = sup_ℓ x_ℓ²` and `κ(μ) = log(1/(1 - μ))` (Definition `def:constC`); `B_j = t_j - t_(j-1)`;
`𝒟_j`, `𝒱⋆_j`, `𝒱^a_j` are the events of [INC-P000, Definition `def:evC`];
`c_ℓ = U_(ℓ+1) + K + 16 ȳ log t_ℓ/ε²`, `E^amb_ℓ(ε)` and `ℓ₄(ε)` are those of
[INC-P000, Definition `def:amb`]; `Act = {ℓ ≥ 1 : t_(ℓ+1) > s_ℓ}` [INC-P000, Definition
`def:hy-vocab`]; `ν̂_(a,n)` is the empirical law of the first `n` rewards of `a` (the first `n`
values of its stack, Definition `def:stacks`).

Differences of form with the paper:
* Arms, grid, parameters, instance, constants, `M_ε` (`Me`), `n_ℓ`, `C₀`, `ȳ`, the reward stacks `X`
  (an outcome), the run of HY on them, `E^amb_ℓ(ε)` (`Eamb`) and the ranks `ℓ_W` (`lW`),
  `ℓ_(1,0)(ε)` (`l10`, for the runs on the sample space `Ω` of the run) and `ℓ₄(ε)` (every `l4`
  with its property, `hl4₀`, `hl4`) as in `Incognita.Statements.P000.consistency_test_xone`; the
  statement for every such `l4` is the paper's for the least one, `ℓ₄(ε)` (modelling decision 22).
  `ℓ₅(ε)` is `l4 + 1`, so `t_(ℓ₅-1)` is `g.t l4`, the sum over `j` is over
  `Finset.Icc (l4 + 1) L` and the last sum over `ℓ ∈ Finset.Ico l4 L` with `ℓ ∈ Act`
  (`1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)`, as in
  `Incognita.Statements.P000.activated_sparse`).
* `D'_ε`, `C_ε`, `C₁` are the variables `Dp`, `Ce`, `C1` with their defining equations (`Dp`, `Ce`
  as in `Incognita.Statements.P000.control_xone`). The events `𝒟_j`, `𝒱⋆_j`, `𝒱^a_j` are those of
  `control_xone`, and their indicators at the outcome `X` are `Set.indicator` with the value `B_j`
  (each term `B_j 𝟙(·)` of the bracket), as in `Incognita.Statements.P000.decomposition_xsup`;
  `c_ℓ 𝟙(E^amb_ℓ(ε))` is the indicator of `Eamb ℓ` with the value `c_ℓ`. In the class `𝒪` sum
  (index `m`), `𝟙(𝒦_inf(ν̂_(a,m), m⋆ - 2ε) ≤ D'_ε)` is an `if` on the primal `dInf unitLaws` of
  the empirical law of `X a 0, …, X a (m - 1)`, compared with `ofReal D'_ε` (`D'_ε > 0` by
  `lem:constC`(b)), as in `control_xone`(d).
* `N_a(t_L)` is `pullCount A a (g.t L) ω`, `K = Fintype.card α`, and the bound is in `ℝ`. -/
theorem Incognita.Statements.P000.decomposition_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {Dp Ce C1 : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hC1 : C1 = 2 / da + 4 * cs / da ^ 2)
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
        (Set.Ici (Real.log (g.t ℓ')))) :
    ∀ L : ℕ, l4 + 1 ≤ L →
      (Learning.pullCount A a (g.t L) ω : ℝ) ≤
        -- the main term
        Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) + g.t l4 + Fintype.card α +
        -- whole batches
        ∑ j ∈ Finset.Icc (l4 + 1) L,
          (Set.indicator (Incognita.BatchedBandits.EvA.accurate ν ε
              (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))))ᶜ
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
            Set.indicator (Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
              ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
            Set.indicator (Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
              ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X) +
        -- class `𝒪`
        Ce * ∑ m ∈ Finset.Icc 1 (g.t L),
          (if LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
              ((m : ENNReal)⁻¹ • ∑ i ∈ Finset.range m, MeasureTheory.Measure.dirac (X a i))
              (ms - 2 * ε) ≤ ENNReal.ofReal Dp then (m : ℝ) else 0) +
        -- nets of an ambiguous `a`
        ∑ ℓ ∈ (Finset.Ico l4 L).filter (fun ℓ ↦ 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)),
          (Eamb ℓ).indicator (fun _ ↦ (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) X := by
  sorry
