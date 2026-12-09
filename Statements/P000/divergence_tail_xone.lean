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

/-! # P000, `lem:KCtail`: the divergence of `a` is accurate at large counts

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:KCtail`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a`, the constants of
[INC-P000, Definition `def:constC`] and the reward stacks, independent with `X_(c,k) ∼ ν_c`
(Definition `def:stacks`): let `ε ∈ (0, ε₀]`, `a_dv = min(d_a/128, 1)`,
`A_dv = 1/4 + (κ(m⋆) + log(2/a_dv))/log 16`, `c_dv = d_a²/(2048 A_dv²)`,
`C_dv = 3 + 512/(d_a a_dv (1 - m⋆))`, `c_u = (1 - δ)/(κ(m⋆ + ε) + 1)` and, for `y ≥ 16`,
`p̄_dv(y) = C_dv (1 + 1/c_dv) y (log y)² exp(-c_dv c_u √y/(log y)²)`. Then, for every
`ℓ ≥ ℓ₄(ε)`, `P(KC_ℓᶜ) ≤ p̄_dv(log t_ℓ)`.
Here `d_a = 𝒦_inf(ν_a, m⋆)`, `κ(μ) = log(1/(1 - μ))`, and, from [INC-P000, Definition `def:amb`],
`KC_ℓ = {∀ n ≥ n_ℓ : |𝒦_inf(ν̂_(a,n), m⋆) - d_a| ≤ ζ'_ℓ}` with `ζ'_ℓ = γ_ℓ d_a/32` and
`n_ℓ = ⌈(1 - δ) log t_ℓ/(κ(m⋆ + ε) + 1)⌉`, and `ℓ₄(ε)` is the smallest `ℓ ≥ ℓ₀(ε) + 1` such
that every `ℓ' ≥ ℓ` satisfies the conditions (a)–(f) of that definition:
(a) the assumptions of [INC-P000, Lemma `lem:optW`] at `j = ℓ'` and `j = ℓ' + 1`;
(b) `(U_ℓ'/2) ε²/8 ≥ ȳ log t_ℓ'`; (c) `n_ℓ' ≥ e` and `n_ℓ'/log n_ℓ' ≥ 16 ȳ/(γ_ℓ' ε²)`;
(d) `w₀ κ(m⋆ + ε) ≤ ζ'_ℓ' n_ℓ'`, `2w₀/U_ℓ' ≤ ζ_ℓ'` and `2ζ_ℓ' ≤ min(ε, m⋆, 1 - m⋆)`;
(e) `log t_ℓ' ≥ 16` and `log t_(ℓ'-2) ≥ log t_ℓ'/4`; (f) `π` is non-increasing on
`[log t_ℓ', ∞)`; where `ζ_ℓ = γ_ℓ d_a (1 - m⋆)/64`, `ȳ = sup_ℓ x_ℓ²`,
`C₀ = (4 + 2κ(m⋆ + ε₀)) e^(2(1+2η₀))` and
`π(y) = (2K/(1 - e^(-2ε²)) + 2C₀(1 + ((1 + η₀) y/(2ε²))⁴)) e^(-(1+η₀) y)`.

Differences of form with the paper:
* Arms, grid, parameters, instance, constants (`d_a` is `da`, the `toReal` of the primal
  `dInf unitLaws (ν a) m⋆`), `M_ε` (`Me`), the stacks and the ranks `ℓ_W` (`lW`), `ℓ_(1,0)(ε)`
  (`l10`, for the runs of HY on LML's space of trajectories) as in
  `Incognita.Statements.P000.control_xone`; `C₀`, `ȳ` are the variables `C0`, `yb` with their
  defining equations, `n_ℓ` the function `n : ℕ → ℕ` with its defining equation (`hn`, `Nat.ceil`),
  `γ_ℓ` is `g.hyGamma ℓ`.
* "`ℓ ≥ ℓ₄(ε)`" is written for every rank `l4` with the property of `ℓ₄(ε)` and every `ℓ ≥ l4`
  (equivalent: `ℓ₄(ε)` is the least such `l4`, modelling decision 21): `l4 - 1 ≥ ℓ₀(ε)` is the
  four conditions of `ℓ₀(ε)` at `l4 - 1` (`hl4₀`, as `hj₀`, `hjy`, `hjW`, `hjl10` of
  `Incognita.Statements.P000.opt_well_sampled_xone`; they hold at every later batch, so the part
  "`j ≥ ℓ₀(ε)`" of (a) is implied), and (a)–(f) at every `ℓ' ≥ l4` are written out (`hl4`); (a)
  for `j ∈ [ℓ', ℓ' + 1]`, with the four conditions on `U_(j-1)` as in `opt_well_sampled_xone`;
  (f) is `AntitoneOn π (Set.Ici (log t_ℓ'))`, with `(1 + η₀) y/(2ε²)` written
  `(1 + η₀)/(2ε²) · y`. The constants `a_dv`, `A_dv`, `c_dv`, `C_dv`, `c_u` are the variables
  `adv`, `Adv`, `cdv`, `Cdv`, `cu` with their defining equations, and `p̄_dv(log t_ℓ)` is written
  out (`log t_ℓ ≥ 16` by (e)).
* `KC_ℓᶜ = {∃ n ≥ n_ℓ : 𝒦_inf(ν̂_(a,n), m⋆) < d_a - ζ'_ℓ or 𝒦_inf(ν̂_(a,n), m⋆) > d_a + ζ'_ℓ}` is
  the union `EvA.lowDiv a m⋆ (d_a - ζ'_ℓ) n_ℓ ∪ EvA.highDiv a m⋆ (ofReal (d_a + ζ'_ℓ)) n_ℓ` of the
  events of `Incognita.BatchedBandits.EvA` (the primal `dInf unitLaws` of the empirical law of
  the first `n` values of the stack of `a`, in `ℝ≥0∞`; `d_a - ζ'_ℓ > 0`, so the comparison with
  `ofReal` is the paper's); the probability is that of the set of outcomes, as in
  `Incognita.Statements.P000.bad_events_xsup`, and the bound is `ENNReal.ofReal` of the paper's. -/
theorem Incognita.Statements.P000.divergence_tail_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {adv Adv cdv Cdv cu : ℝ} (hadv : adv = min (da / 128) 1)
    (hAdv : Adv = 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / adv)) / Real.log 16)
    (hcdv : cdv = da ^ 2 / (2048 * Adv ^ 2))
    (hCdv : Cdv = 3 + 512 / (da * adv * (1 - ms)))
    (hcu : cu = (1 - δ) / (Real.log (1 / (1 - (ms + ε))) + 1))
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
    ∀ ℓ : ℕ, l4 ≤ ℓ →
      P {ω | (fun c k ↦ X c k ω) ∈
          Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
            Incognita.BatchedBandits.EvA.highDiv a ms
              (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)} ≤
        ENNReal.ofReal (Cdv * (1 + 1 / cdv) * Real.log (g.t ℓ) *
          Real.log (Real.log (g.t ℓ)) ^ 2 *
          Real.exp (-(cdv * cu * Real.sqrt (Real.log (g.t ℓ)) /
            Real.log (Real.log (g.t ℓ)) ^ 2))) := by
  sorry
