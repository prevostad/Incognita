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

/-! # P000, `lem:tailA`: an explicit envelope of the accuracy events when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:tailA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, an optimal arm
`a⋆`, a sub-optimal arm `a`, the constants of [INC-P000, Definition `def:constA`], the rank `ℓ_A`
of [INC-P000, Definition `def:ranksA`] and the events of [INC-P000, Definition `def:evA`] on the
reward stacks, which are independent with `X_(c,k) ∼ ν_c` (Definition `def:stacks`): let
`ε₋ ∈ (0, ε̄]`, `κ̄ = κ(m⋆ + ε̄)`, and
`w = 1 - m⋆ - ε̄`, `C_AM = 2K(1 + 1/(2ε₋²))`, `C_g = 3 + 64/(ε₋² w)`, `C_R = κ̄ + |log(8/ε₋)| + 1`,
`C_ρ = 1 + 2C_R²/ε₋²`, `a_T = ε₋²/(2x)⁶`, `b_T = ε₋²/(2C_R² κ̄ (2x)²)`; for `y ≥ 1`,
`T_A(y) = C_AM y^(1/2) e^(-a_T y^(3/2)) + C_g C_ρ y^(5/4) e^(-b_T y^(1/4))`, and for `y ≥ 0`,
`T̄_A(y) = C_T e^(-(b_T/2) max(y, 1)^(1/4))` with `C_T = sup_(y ≥ 1) T_A(y) e^(b_T y^(1/4)/2)`.
Then `C_T < ∞`, `T̄_A` is non-increasing on `[0, ∞)`, and `T_A ≤ T̄_A` on `[1, ∞)`. Moreover, for
every `i` with `i - 3 ≥ ℓ_A` and every accuracy `ε` with `ε₋ (log t_i)^(-1/4) ≤ ε ≤ ε̄`,
`log t_i ≥ 1` and `P(𝒜_(i-2)(ε)ᶜ) + P(ℒ_i(ε)) + P(𝒰_i(ε)) ≤ T_A(log t_i) ≤ T̄_A(log t_i)`.

Differences of form with the paper:
* Arms, grid, instance, the constants `ε̄`, `η_g` (with the tilts of Lemma `lem:theta`), the rank
  `ℓ_A`, the stacks and the probabilities of their events as in
  `Incognita.Statements.P000.summable_costs_xsup` (`C_η` and the levels `z_k` are not read here,
  so they are not introduced). The events are `𝒜_(i-2)(ε) = EvA.accurate ν ε U_(i-2)`,
  `ℒ_i(ε) = EvA.lowDiv a (m⋆ - 2ε) D_ε u_i(ε)` and
  `𝒰_i(ε) = EvA.highDiv a (m⋆ + ε) (𝒦_inf(ν_a, m⋆ + ε) + ε) u_i(ε)`, as in
  `Incognita.Statements.P000.bad_events_xsup`, with `u_i(ε) = log t_(i-2) / κ(m⋆ + ε)`.
* `ε₋` (`εm`), the constants `w`, `C_AM`, `C_g`, `C_R`, `C_ρ`, `a_T`, `b_T`, `C_T` and the
  functions `T_A`, `T̄_A` (`TA`, `TAb`, functions on `ℝ`) are quantified in the conclusion, each
  with its defining equation; `C_T` is the real supremum over `y ∈ [1, ∞)`, and "`C_T < ∞`" is
  `BddAbove` of these values (which makes this supremum the paper's). Real powers are
  `Real.rpow`.
* "`i - 3 ≥ ℓ_A`" is `lA + 3 ≤ i`; `(log t_i)^(-1/4)` is `Real.rpow`. The bound on the
  probabilities (in `ℝ≥0∞`) is `ENNReal.ofReal (T_A(log t_i))`. -/
theorem Incognita.Statements.P000.tail_envelope_xsup {α : Type*} [Fintype α] [Nonempty α]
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
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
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
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P) :
    ∀ εm : ℝ, 0 < εm → εm ≤ εb →
    ∀ (w CAM Cg CR Cρ aT bT CT : ℝ) (TA TAb : ℝ → ℝ),
      w = 1 - ms - εb →
      CAM = 2 * Fintype.card α * (1 + 1 / (2 * εm ^ 2)) →
      Cg = 3 + 64 / (εm ^ 2 * w) →
      CR = Real.log (1 / (1 - (ms + εb))) + |Real.log (8 / εm)| + 1 →
      Cρ = 1 + 2 * CR ^ 2 / εm ^ 2 →
      aT = εm ^ 2 / (2 * x) ^ 6 →
      bT = εm ^ 2 / (2 * CR ^ 2 * Real.log (1 / (1 - (ms + εb))) * (2 * x) ^ 2) →
      (∀ y, TA y = CAM * y ^ (1 / 2 : ℝ) * Real.exp (-(aT * y ^ (3 / 2 : ℝ))) +
        Cg * Cρ * y ^ (5 / 4 : ℝ) * Real.exp (-(bT * y ^ (1 / 4 : ℝ)))) →
      CT = ⨆ y : Set.Ici (1 : ℝ), TA y * Real.exp (bT * (y : ℝ) ^ (1 / 4 : ℝ) / 2) →
      (∀ y, TAb y = CT * Real.exp (-(bT / 2 * max y 1 ^ (1 / 4 : ℝ)))) →
      -- `C_T < ∞`, `T̄_A` non-increasing on `[0, ∞)`, `T_A ≤ T̄_A` on `[1, ∞)`
      BddAbove (Set.range fun y : Set.Ici (1 : ℝ) ↦
        TA y * Real.exp (bT * (y : ℝ) ^ (1 / 4 : ℝ) / 2)) ∧
      AntitoneOn TAb (Set.Ici 0) ∧ (∀ y : ℝ, 1 ≤ y → TA y ≤ TAb y) ∧
      -- the envelope of the accuracy events
      ∀ i : ℕ, lA + 3 ≤ i → ∀ ε : ℝ, εm * Real.log (g.t i) ^ (-(1 / 4 : ℝ)) ≤ ε → ε ≤ εb →
        1 ≤ Real.log (g.t i) ∧
        P {ω | (fun c j ↦ X c j ω) ∉
              Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (i - 2))} +
            P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.lowDiv a (ms - 2 * ε)
              ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                (ms - 2 * ε)).toReal - ε)
              (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + ε))))} +
            P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.highDiv a (ms + ε)
              (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε) +
                ENNReal.ofReal ε)
              (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + ε))))} ≤
          ENNReal.ofReal (TA (Real.log (g.t i))) ∧
        TA (Real.log (g.t i)) ≤ TAb (Real.log (g.t i)) := by
  sorry
