/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `thm:lowEF`: transfer of the regret to the limit game for an exponential family

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:lowEF`, (i), (ii) and (iii)] Let `K ≥ 2`; let `ϱ` be a σ-finite Borel
measure on `ℝ`, not concentrated on one point, `Θ := {θ | ∫ e^{θ x} ϱ(dx) < ∞}`,
`ψ(θ) := log ∫ e^{θ x} ϱ(dx)` and `ν_θ(dx) := e^{θ x - ψ(θ)} ϱ(dx)`; let `θ₀ ∈ int Θ`,
`μ₀ := ψ'(θ₀)`, `σ := ψ''(θ₀)^{1/2}`; let `β > 0` with `J := [θ₀ - β, θ₀ + β] ⊆ int Θ` and
`C₃ := max_J |ψ'''|`; let `ν̄` be the law of `(X - μ₀)/σ` for `X ∼ ν_{θ₀}`, `m₄ := ∫ y⁴ ν̄(dy)` and
`v̄ := (5/3 + 2 √(2/3)) m₄`; let `S ⊆ ℝ^K` be compact with `H := max_{h ∈ S} |h|_∞ > 0`, and
`T₁ := max {(2H/(σβ))², (2 C₃ H/σ³)²}`, `η_T := C₃ H/(σ³ √T)`, and
`ε_T := 4 K H² e^{K H²} (v̄/T)^{1/4} + (2/3) K C₃ H⁴ e^{K H²}/(σ³ √T)
  + 4 K H e^{K H²/2} (v̄/T)^{1/2}`.
For `h ∈ ℝ^K` let `ν^{T,h} := (ν_{θ₀ + h_k/(σ √T)})_k`. Then for every integer `T ≥ T₁` and every
`T`-round policy `π`, the instances `ν^{T,h}`, `h ∈ S`, are defined, and there is a limit policy
`Q̃`, which does not depend on `h`, such that:
(i) for every `h ∈ S`, `|R_T(π, ν^{T,h})/(σ √T) - r(Q̃, h)| ≤ 2 H η_T + (3/2) ε_T` and
`R_T(π, ν^{T,h}) ≥ σ √T (1 - η_T)(r(Q̃, h) - ε_T)`;
(ii) `inf_π sup_{h ∈ S} R_T(π, ν^{T,h})/(σ √T) ≥ (1 - η_T)(V_K(S) - ε_T)`;
(iii) for every Borel probability `Π` on `S`,
`inf_π ∫ R_T(π, ν^{T,h})/(σ √T) Π(dh) ≥ (1 - η_T)(B_K(Π) - ε_T)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, `K` is `Fintype.card α`),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an
  instance is a `Kernel α ℝ`); `ℝ^K` is `α → ℝ`, and `|h|_∞` is the sup norm `‖h‖` of `α → ℝ`.
* The family: `ϱ` is `ρ`; "not concentrated on one point" is `∀ c, ¬ (∀ᵐ x ∂ρ, x = c)` (which also
  excludes `ρ = 0`); `Θ` is Mathlib's `integrableExpSet id ρ`, `ψ` is Mathlib's `cgf id ρ`
  (`log ∫ e^{θ x} ρ(dx)`), `ν_θ` is LMLExplore's `ρ.expFamily id θ` (the tilt of `ρ` by `θ x`, of
  density `e^{θ x - ψ(θ)}`), and `ψ'`, `ψ''`, `ψ'''` are `deriv`, `iteratedDeriv 2`,
  `iteratedDeriv 3` of `cgf id ρ`, which are the derivatives of `ψ` on `int Θ` (where it is
  smooth). "`int Θ` is nonempty" follows from `θ₀ ∈ int Θ`.
* The constants `μ₀`, `σ`, `C₃`, `m₄`, `v̄`, `H`, `T₁` and the sequences `η_T`, `ε_T` are arguments
  given with their defining equations (each is determined by them). The maxima `C₃` and `H` are
  `sSup` of the images of the compact sets `J` and `S` by continuous functions (`ψ'''` is
  continuous on `J ⊆ int Θ`), which are attained. `(v̄/T)^{1/2}` is `√(v̄/T)`.
* The instance `ν^{T,h}` is `ν T h := Kernel.ofFunOfCountable (k ↦ ν_{θ₀ + h_k/(σ √T)})`, given with
  its defining equation. "The instances are defined" is the first conjunct:
  `θ₀ + h_k/(σ √T) ∈ int Θ` for every `h ∈ S` and every arm `k` (then each `ν_θ` is a probability
  measure and `ν T h` a Markov kernel). The bandit interaction needs the Markov instance: the claims
  on `ν T h` are stated for every proof of `IsMarkovKernel (ν T h)` (one exists, by the first
  conjunct).
* A `T`-round policy is an LML learner `Algorithm Unit α ℝ` (Definition `def:regret` and its
  modelling in `minimaxRegret`; only its first `T` rounds matter). `R_T(π, ν)` is the expectation
  of LML's `regret ν IT.action T` (rounds `0, …, T - 1`, the paper's `1, …, T`) under
  `trajMeasure alg (Environment.bandit ν)`, a real number, embedded in `[0, ∞]` by
  `ENNReal.ofReal`.
* `r(Q, h)`, `V_K(S)`, `B_K(Π)` are `LimitGame.risk α Q h`, `LimitGame.valueOn α S`,
  `LimitGame.bayesValue α Π` (Definitions `def:risk`, `def:batched`), in `[0, ∞]`; a limit policy
  is `LimitGame.IsLimitPolicy α Q`. The bound `|a - r| ≤ e` of (i), with `r ∈ [0, ∞]`, is the two
  inequalities `a ≤ r + e` and `r ≤ a + e` in `[0, ∞]` (they say in particular that `r` is finite,
  as the paper's `|·|` presupposes). The lower bounds `x (r - ε)` of (i), (ii), (iii) use the
  truncated subtraction of `[0, ∞]`: when `r < ε` the paper's right-hand side is negative (for
  `T ≥ T₁`, `η_T ≤ 1/2`) and the bound holds trivially, as `0 ≤ R` does.
* (ii) is multiplied by `σ √T > 0`: its left-hand side is then the minimax regret
  `minimaxRegret (ν T '' S) T = inf_π sup_{h ∈ S} R_T(π, ν^{T,h})` (Definition `def:regret`).
* (iii): a Borel probability on `S` is a probability measure `Π` on `α → ℝ` with `Π(Sᶜ) = 0`;
  the integral is a lower Lebesgue integral of the regrets in `[0, ∞]`, taken for `h` with
  `ν T h` a Markov kernel (every `h ∈ S`, so `Π`-almost every `h`). -/
theorem Incognita.Statements.P001.transfer_expFamily
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite ρ]
    (hρ : ∀ c : ℝ, ¬ ∀ᵐ x ∂ρ, x = c)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet id ρ))
    (μ₀ σ : ℝ) (hμ₀ : μ₀ = deriv (ProbabilityTheory.cgf id ρ) θ₀)
    (hσ : σ = Real.sqrt (iteratedDeriv 2 (ProbabilityTheory.cgf id ρ) θ₀))
    (β : ℝ) (hβ : 0 < β)
    (hJ : Set.Icc (θ₀ - β) (θ₀ + β) ⊆ interior (ProbabilityTheory.integrableExpSet id ρ))
    (C₃ : ℝ) (hC₃ : C₃ = sSup ((fun θ ↦ |iteratedDeriv 3 (ProbabilityTheory.cgf id ρ) θ|) ''
      Set.Icc (θ₀ - β) (θ₀ + β)))
    (m₄ vbar : ℝ)
    (hm₄ : m₄ = ∫ y, y ^ 4 ∂((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ))
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (T₁ : ℝ) (hT₁ : T₁ = max ((2 * H / (σ * β)) ^ 2) ((2 * C₃ * H / σ ^ 3) ^ 2))
    (η ε : ℕ → ℝ) (hη : ∀ T : ℕ, η T = C₃ * H / (σ ^ 3 * Real.sqrt T))
    (hε : ∀ T : ℕ, ε T =
      4 * Fintype.card α * H ^ 2 * Real.exp (Fintype.card α * H ^ 2) * (vbar / T) ^ (1 / 4 : ℝ) +
      2 / 3 * (Fintype.card α * C₃ * H ^ 4 * Real.exp (Fintype.card α * H ^ 2)) /
        (σ ^ 3 * Real.sqrt T) +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T))
    (ν : ℕ → (α → ℝ) → ProbabilityTheory.Kernel α ℝ)
    (hν : ∀ (T : ℕ) (h : α → ℝ), ν T h = ProbabilityTheory.Kernel.ofFunOfCountable
      fun k ↦ ρ.expFamily id (θ₀ + h k / (σ * Real.sqrt T))) :
    ∀ T : ℕ, T₁ ≤ T →
      (∀ h ∈ S, ∀ k : α,
        θ₀ + h k / (σ * Real.sqrt T) ∈ interior (ProbabilityTheory.integrableExpSet id ρ)) ∧
      (∀ alg : Learning.Algorithm Unit α ℝ,
        ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
          Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
          ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ≤
              Incognita.StochasticBandits.LimitGame.risk α Q h +
                ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            Incognita.StochasticBandits.LimitGame.risk α Q h ≤
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) + ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
                (Incognita.StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal (ε T)) ≤
              ENNReal.ofReal (∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h))))) ∧
      ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
          (Incognita.StochasticBandits.LimitGame.valueOn α S - ENNReal.ofReal (ε T)) ≤
        Incognita.StochasticBandits.minimaxRegret (ν T '' S) T ∧
      ∀ prior : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure prior →
        prior Sᶜ = 0 →
        ENNReal.ofReal (1 - η T) *
            (Incognita.StochasticBandits.LimitGame.bayesValue α prior - ENNReal.ofReal (ε T)) ≤
          ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
            ⨆ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ∂prior := by
  sorry
