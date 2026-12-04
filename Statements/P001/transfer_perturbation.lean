/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:lowtilt`: transfer of the regret to the limit game for bounded perturbations

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:lowtilt`] Let `K ≥ 2`; let `ν₀` be a law with finite mean `μ₀`;
let `g` be a bounded Borel function with `∫ g dν₀ = 0`, `I := ∫ g² dν₀ > 0`, `G := sup |g|`,
`ṁ := ∫ (x - μ₀) g(x) ν₀(dx) > 0` and `c_g := ṁ/√I`. For `|t| ≤ 1/G`, `ν^g_t := (1 + t g) ν₀` (a
probability measure), and `ν^{g,T,h} := (ν^g_{h_k/√(I T)})_k`. Let `S ⊆ ℝ^K` be compact with
`H := max_{h ∈ S} |h|_∞ > 0`, `Ḡ := G/√I`, let `ν̄` be the law of `g(X)/√I` for `X ∼ ν₀`,
`m₄ := ∫ y⁴ ν̄(dy)`, `v̄ := (5/3 + 2 √(2/3)) m₄`, and
`λ'_T := K H (v̄/T)^{1/4} + (K H²/2)(m₄/T)^{1/2} + (2/3) K H³ Ḡ³/√T`,
`ε'_T := 4 H e^{K H²/2} λ'_T + 4 K H e^{K H²/2} (v̄/T)^{1/2}`. Then for every integer
`T ≥ 4 H² Ḡ²` and every `T`-round policy `π` there is a limit policy `Q̃`, which does not depend on
`h`, such that `|R_T(π, ν^{g,T,h})/(c_g √T) - r(Q̃, h)| ≤ ε'_T` for every `h ∈ S`. Moreover
`c_g ≤ (∫ (x - μ₀)² ν₀(dx))^{1/2}`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, `K` is `Fintype.card α`),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an
  instance is a `Kernel α ℝ`); `ℝ^K` is `α → ℝ`, and `|h|_∞` is the sup norm `‖h‖` of `α → ℝ`.
* A law with finite mean: a probability measure `ν₀` on `ℝ` with `Integrable id ν₀`; "bounded
  Borel" is `Measurable g` and `∃ B, ∀ x, |g x| ≤ B`, and `G := sup |g|` is `⨆ x, |g x|` (the
  supremum of a bounded set of reals).
* The constants `μ₀`, `I`, `G`, `ṁ`, `c_g`, `H`, `Ḡ`, `m₄`, `v̄` and the sequences `λ'_T`, `ε'_T`
  are arguments given with their defining equations (each is determined by them). `H` is the
  `sSup` of the image of the compact `S` by the norm (a maximum). `(x/T)^{1/2}` is `√(x/T)`.
* `(1 + t g) ν₀` is `ν₀.withDensity (x ↦ ofReal (1 + t g(x)))`, as in `ContainsPerturbations`
  (P001's (R2)(b)); the paper's parenthetical claim that it is a probability measure for
  `|t| ≤ 1/G` is the first conjunct. The instance `ν^{g,T,h}` is
  `ν T h := Kernel.ofFunOfCountable (k ↦ (1 + (h_k/√(I T)) g) ν₀)`, given with its defining
  equation. The bandit interaction needs the Markov instance: the claim on `ν T h` is stated for
  every proof of `IsMarkovKernel (ν T h)` (one exists for `h ∈ S` and `T ≥ 4 H² Ḡ²`, since then
  `|h_k|/√(I T) ≤ 1/(2G)`, by the first conjunct).
* A `T`-round policy is an LML learner `Algorithm Unit α ℝ` (Definition `def:regret` and its
  modelling in `minimaxRegret`; only its first `T` rounds matter). `R_T(π, ν)` is the expectation
  of LML's `regret ν IT.action T` (rounds `0, …, T - 1`, the paper's `1, …, T`) under
  `trajMeasure alg (Environment.bandit ν)`, a real number, embedded in `[0, ∞]` by
  `ENNReal.ofReal`.
* `r(Q, h)` is `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`; a limit policy is
  `LimitGame.IsLimitPolicy α Q`. The bound `|a - r| ≤ e`, with `r ∈ [0, ∞]`, is the two
  inequalities `a ≤ r + e` and `r ≤ a + e` in `[0, ∞]` (they say in particular that `r` is finite,
  as the paper's `|·|` presupposes).
* The last claim is in `[0, ∞]`: `ofReal c_g ≤ (∫⁻ ofReal ((x - μ₀)²) dν₀)^{1/2}`, since the
  second moment of `ν₀` may be infinite (the paper only assumes a finite mean). -/
theorem Incognita.Statements.P001.transfer_perturbation
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ν₀ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν₀]
    (hν₀ : MeasureTheory.Integrable id ν₀) (μ₀ : ℝ) (hμ₀ : μ₀ = ∫ x, x ∂ν₀)
    (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0)
    (I : ℝ) (hI : I = ∫ x, g x ^ 2 ∂ν₀) (hI0 : 0 < I)
    (G : ℝ) (hG : G = ⨆ x, |g x|)
    (mdot : ℝ) (hmdot : mdot = ∫ x, (x - μ₀) * g x ∂ν₀) (hmdot0 : 0 < mdot)
    (cg : ℝ) (hcg : cg = mdot / Real.sqrt I)
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (Gbar : ℝ) (hGbar : Gbar = G / Real.sqrt I)
    (m₄ vbar : ℝ) (hm₄ : m₄ = ∫ y, y ^ 4 ∂(ν₀.map fun x ↦ g x / Real.sqrt I))
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (lam ε : ℕ → ℝ)
    (hlam : ∀ T : ℕ, lam T =
      Fintype.card α * H * (vbar / T) ^ (1 / 4 : ℝ) +
      Fintype.card α * H ^ 2 / 2 * Real.sqrt (m₄ / T) +
      2 / 3 * (Fintype.card α * H ^ 3 * Gbar ^ 3) / Real.sqrt T)
    (hε : ∀ T : ℕ, ε T =
      4 * H * Real.exp (Fintype.card α * H ^ 2 / 2) * lam T +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T))
    (ν : ℕ → (α → ℝ) → ProbabilityTheory.Kernel α ℝ)
    (hν : ∀ (T : ℕ) (h : α → ℝ), ν T h = ProbabilityTheory.Kernel.ofFunOfCountable
      fun k ↦ ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + h k / Real.sqrt (I * T) * g x)) :
    (∀ t : ℝ, |t| ≤ 1 / G → MeasureTheory.IsProbabilityMeasure
      (ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x))) ∧
    (∀ T : ℕ, 4 * H ^ 2 * Gbar ^ 2 ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
          ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (cg * Real.sqrt T)) ≤
            Incognita.StochasticBandits.LimitGame.risk α Q h + ENNReal.ofReal (ε T) ∧
          Incognita.StochasticBandits.LimitGame.risk α Q h ≤
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (cg * Real.sqrt T)) + ENNReal.ofReal (ε T)) ∧
    ENNReal.ofReal cg ≤ (∫⁻ x, ENNReal.ofReal ((x - μ₀) ^ 2) ∂ν₀) ^ (1 / 2 : ℝ) := by
  sorry
