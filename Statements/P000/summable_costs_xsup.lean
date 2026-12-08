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

/-! # P000, `lem:sumsA`: the two summable costs when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sumsA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm
`a⋆`, a sub-optimal arm `a`, the constants of [INC-P000, Definition `def:constA`], the rank `ℓ_A`
of [INC-P000, Definition `def:ranksA`] and the events of [INC-P000, Definition `def:evA`] on the
reward stacks, which are independent with `X_(c,k) ∼ ν_c` (Definition `def:stacks`): let
`ε ∈ (0, ε̄]` and `S_ε = sup_(y ≥ 0) (2(2x)³ y - ε² y^β)`. Then `S_ε < ∞`, and, with
`σ_p(θ) = (2/θ) e^(θ/2) (2p/(eθ))^p`:
(a) (nets lost on `𝒱`, `Π`) `∑_(k ≥ ℓ_A) U_(k+2) (P(𝒱_k) + P(Π_k)) ≤ (1 + K) C_η σ_(5β)(η_g)`, the
events `𝒱_k`, `Π_k` being taken at accuracies `ε_k ∈ (0, ε̄]` that may depend on `k`;
(b) (whole batches) `∑_(i ≥ ℓ_A) B_(i+1) P(ℱ_i(ε)) ≤ c_A(ε) e^(S_ε) + (1 + K) C_η σ_(4β)(η_g)`,
where `B_(i+1) = t_(i+1) - t_i` and `c_A(ε) = 2K/(1 - e^(-2ε²))`.

Differences of form with the paper:
* Arms, grid, instance, the constants `ε̄`, `η_g`, `C_η` (with the tilts of Lemma `lem:theta`), the
  levels `z_k`, the stacks and the probabilities of their events as in
  `Incognita.Statements.P000.bad_events_xsup`; the rank `ℓ_A` as in
  `Incognita.Statements.P000.good_batch_xsup` (every `lA ≥ 5` with its property, modelling
  decision 16).
* The series have nonnegative terms (in `ℝ≥0∞`), so they are bounded through their partial sums:
  `∑_(k ≥ ℓ_A)` is the sum over `Finset.Ico lA L`, for every `L`. The bounds are
  `ENNReal.ofReal` of the paper's.
* (a): the accuracies are a sequence `εs` with `εs k ∈ (0, ε̄]` (the paper's parenthesis, which
  contains the constant accuracy); `𝒱_k(ε_k) = EvA.rejectedOpt a⋆ (m₂ + ε_k) z_k U_k` and
  `Π_k(ε_k) = EvA.climbs ν m⋆ ε_k z_k U_k`, with `m₂ = m⋆ - Δ`, `U_k = g.netSize β k`.
* (b): `ℱ_i(ε) = EvA.fail ν a⋆ m⋆ m₂ ε U z i`; `B_(i+1)` is the natural number
  `g.t (i + 1) - g.t i` (the ends increase). `S_ε` is the variable `SE`, the real supremum over
  `y ∈ [0, ∞)` (`y ^ β` is `Real.rpow`); "`S_ε < ∞`" is `BddAbove` of the values, which is what
  makes this supremum the paper's (a real supremum of an unbounded family is a junk value). -/
theorem Incognita.Statements.P000.summable_costs_xsup {α : Type*} [Fintype α] [Nonempty α]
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
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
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
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {SE : ℝ} (hSE : SE = ⨆ y : Set.Ici (0 : ℝ), (2 * (2 * x) ^ 3 * (y : ℝ) - ε ^ 2 * (y : ℝ) ^ β)) :
    -- `S_ε < ∞`
    BddAbove (Set.range fun y : Set.Ici (0 : ℝ) ↦ 2 * (2 * x) ^ 3 * (y : ℝ) - ε ^ 2 * (y : ℝ) ^ β) ∧
    -- (a)
    (∀ εs : ℕ → ℝ, (∀ k, 0 < εs k ∧ εs k ≤ εb) → ∀ L : ℕ,
      ∑ k ∈ Finset.Ico lA L, (g.netSize β (k + 2) : ENNReal) *
          (P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.rejectedOpt as
              (ms - Δ + εs k) (z k) (g.netSize β k)} +
            P {ω | (fun c j ↦ X c j ω) ∈
              Incognita.BatchedBandits.EvA.climbs ν ms (εs k) (z k) (g.netSize β k)}) ≤
        ENNReal.ofReal ((1 + Fintype.card α) * Cη *
          (2 / ηg * Real.exp (ηg / 2) * (2 * (5 * β) / (Real.exp 1 * ηg)) ^ (5 * β)))) ∧
    -- (b)
    ∀ L : ℕ,
      ∑ i ∈ Finset.Ico lA L, ((g.t (i + 1) - g.t i : ℕ) : ENNReal) *
          P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε
            (fun k ↦ (g.netSize β k : ℝ)) z i} ≤
        ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) * Real.exp SE +
          (1 + Fintype.card α) * Cη *
            (2 / ηg * Real.exp (ηg / 2) * (2 * (4 * β) / (Real.exp 1 * ηg)) ^ (4 * β))) := by
  sorry
