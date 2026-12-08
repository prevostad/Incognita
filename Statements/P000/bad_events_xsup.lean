/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:probasA`: the bad events when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:probasA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm
`a⋆`, a sub-optimal arm `a`, the constants of [INC-P000, Definition `def:constA`] and the events of
[INC-P000, Definition `def:evA`] on the reward stacks, which are independent with `X_(c,k) ∼ ν_c`
(Definition `def:stacks`): let `ε ∈ (0, ε̄]`.
(a) For `ℓ ≥ 3`, `P(𝒜_ℓᶜ) ≤ c_A(ε) e^(-ε² U_ℓ)`.
(b) For `ℓ ≥ ℓ_A`, `P(𝒱_ℓ) ≤ C_η U_ℓ³ t_(ℓ+1)^(-(1+η_g))` and
`P(Π_ℓ) ≤ K C_η U_ℓ⁴ t_(ℓ+1)^(-(1+η_g))`.
(c) For `ℓ ≥ 3`, `P(ℒ_ℓ) + P(𝒰_ℓ) ≤ C_LU(ε) e^(-ρ_ε u_ℓ(ε))`.
Here `c_A(ε) = 2K/(1 - e^(-2ε²))`, `R_ε = κ(m⋆ + ε) - log(1 - e^(-ε/4))`, `ρ_ε = ε²/(2R_ε²)`,
`n_ε = ⌈8/(ε(1 - e^(-ε/4))(1 - m⋆ - ε))⌉ + 1`, `C_LU(ε) = (1 + n_ε)/(1 - e^(-ρ_ε))`,
`u_ℓ(ε) = log t_(ℓ-2) / κ(m⋆ + ε)`, `κ(μ) = log (1/(1 - μ))`.

Differences of form with the paper:
* Arms, grid, instance, the constants `ε̄`, `η_g` (with the tilts of Lemma `lem:theta`), the rank
  `ℓ_A` and the levels `z_k` as in `Incognita.Statements.P000.good_batch_xsup`. The margins
  `ω_ℓ` are not read by the events nor by `ℓ_A`, so they are not assumed. `C_η` is the variable
  `Cη` with its defining equation, as in `Incognita.Statements.P000.constants_xsup`.
* "For `ℓ ≥ ℓ_A`" is written, inside (b), for every `lA ≥ 5` with the property of `ℓ_A` ((R1)–(R3)
  at every `ℓ' ≥ lA - 3`, written out as in `Incognita.Statements.P000.ranks_xsup`) and every
  `ℓ ≥ lA`: equivalent, `ℓ_A` being the least such `lA` (modelling decision 16). (a) and (c) do not
  read `ℓ_A`.
* The stacks (Definition `def:stacks`, Lemma `lem:stacks`(i)) are random variables
  `X : α → ℕ → Ω → ℝ` on a probability space `(Ω, P)` (a parameter of the statement), indexed
  from `0` (`X c k` is the paper's `X_(c,k+1)`), independent (`iIndepFun` of the family indexed by
  `α × ℕ`) with `X c k ∼ ν c` (`HasLaw`). An event `E` of `def:evA` (a set of outcomes
  `α → ℕ → ℝ`, `Incognita.BatchedBandits.EvA`) has the probability
  `P {ω | (fun c j ↦ X c j ω) ∈ E}`, in `ℝ≥0∞`; the bounds are `ENNReal.ofReal` of the paper's.
* The events: `𝒜_ℓ = EvA.accurate ν ε U_ℓ`, `𝒱_ℓ = EvA.rejectedOpt a⋆ (m₂ + ε) z_ℓ U_ℓ`,
  `Π_ℓ = EvA.climbs ν m⋆ ε z_ℓ U_ℓ`, `ℒ_ℓ = EvA.lowDiv a (m⋆ - 2ε) D_ε u_ℓ(ε)`,
  `𝒰_ℓ = EvA.highDiv a (m⋆ + ε) (𝒦_inf(ν_a, m⋆ + ε) + ε) u_ℓ(ε)`, with `m₂ = m⋆ - Δ`,
  `U_ℓ = g.netSize β ℓ`, `D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε` (the `toReal` of the primal `dInf`, finite
  as `m⋆ - 2ε < 1`) and `u_ℓ(ε)` written out. `R_ε`, `ρ_ε`, `n_ε` are the variables `R`, `ρ`, `nε`
  with their defining equations (`⌈·⌉` is `Nat.ceil`, of a positive number). -/
theorem Incognita.Statements.P000.bad_events_xsup {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg Cη : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    (hCη : Cη = (4 + 2 * Real.log (1 / (1 - (ms + εb)))) * Real.exp (2 * (1 + 2 * ηg)))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {R ρ : ℝ} {nε : ℕ}
    (hR : R = Real.log (1 / (1 - (ms + ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hρ : ρ = ε ^ 2 / (2 * R ^ 2))
    (hnε : nε = ⌈8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - ms - ε))⌉₊ + 1) :
    -- (a)
    (∀ ℓ : ℕ, 3 ≤ ℓ →
      P {ω | (fun c j ↦ X c j ω) ∉
          Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β ℓ)} ≤
        ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) *
          Real.exp (-(ε ^ 2 * g.netSize β ℓ)))) ∧
    -- (b)
    (∀ lA : ℕ, 5 ≤ lA →
      (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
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
            w₀ * Real.log (1 / (1 - (ms + εb))))) →
      ∀ ℓ : ℕ, lA ≤ ℓ →
        P {ω | (fun c j ↦ X c j ω) ∈
            Incognita.BatchedBandits.EvA.rejectedOpt as (ms - Δ + ε) (z ℓ) (g.netSize β ℓ)} ≤
          ENNReal.ofReal (Cη * (g.netSize β ℓ : ℝ) ^ 3 * (g.t (ℓ + 1) : ℝ) ^ (-(1 + ηg))) ∧
        P {ω | (fun c j ↦ X c j ω) ∈
            Incognita.BatchedBandits.EvA.climbs ν ms ε (z ℓ) (g.netSize β ℓ)} ≤
          ENNReal.ofReal (Fintype.card α * Cη * (g.netSize β ℓ : ℝ) ^ 4 *
            (g.t (ℓ + 1) : ℝ) ^ (-(1 + ηg)))) ∧
    -- (c)
    ∀ ℓ : ℕ, 3 ≤ ℓ →
      P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.lowDiv a (ms - 2 * ε)
          ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε)
          (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))} +
        P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.highDiv a (ms + ε)
          (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε) +
            ENNReal.ofReal ε)
          (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))} ≤
        ENNReal.ofReal ((1 + nε) / (1 - Real.exp (-ρ)) *
          Real.exp (-(ρ * (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))))) := by
  sorry
