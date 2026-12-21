/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `prop:ucba`(i): `UCB-A` with a non-decreasing level

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:ucba`(i)] Let `ℓ : ℕ_{≥1} → (0, ∞)` be non-decreasing and run
`UCB-A` with this level. Then, for every `θ ∈ ℝ^K`, every sub-optimal arm `a` and every `T ≥ 2`,
`𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + Γ(T)`, where, with `b_t = √(2 ℓ(t))`,
`h(b) = 1 + √(2/π)/b + 1/(2b²)`, `Ψ₂(-b) = E[(Z - b)₊²]` and `p*` of `lem:crossing`(ii),
`Γ(T) = ∑_{s < T} min {h(b_T) Ψ₂(-b_s) / (2 (1 - b_s/b_T)²),
8 Ψ₂(-b_s) + (2 b_T² + 1.34) p*(b_s, s) / s} + 2T Ψ₂(-b_T) + 2 (b_T² + 1) p*(b_T, T - 1)`
(`eq:3-Gamma`), the first entry of the minimum being `+∞` if `b_s = b_T`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 2, 4, 8, 21):
* The level is `ℓ : ℕ → ℝ`, positive and non-decreasing on the rounds `t ≥ 1` (its value at `0` is
  never used); `UCB-A` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun t _ ↦ ℓ t)` (Algorithm `alg:ucba`, the level of LML's round
  `n = t`). The arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); nothing depends on `K`.
* The Gaussian instance is `expFamilyBandit (gaussianReal 0 1) θ`; `E N_a(T)` is the integral of
  LML's `pullCount IT.action a T` under the run; "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is
  `(expFamilyKinf (gaussianReal 0 1) θ a).toReal` (`= Δ_a² / 2`).
* `Γ(T)` is written out (`let`): `Ψ₂(-x)` is `∫ z, max (z - x) 0 ^ 2 ∂gaussianReal 0 1`, `p*(x, m)`
  the indexed infimum over `η ∈ Ioi 0` of `2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(x / √(1 + η))`, as in
  `crossing_sqrt`, `Φ̄(x) = cdf (gaussianReal 0 1) (-x)`; the sum over `s < T` is over
  `1 ≤ s ≤ T - 1`. The `+∞` entry is read as: the minimum is its second entry when `b_s = b_T`
  (`b_s ≤ b_T`, the level being non-decreasing), written `if b_s < b_T then min … else …`. -/
theorem Incognita.Statements.P009.ucba_upper {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ℓ : ℕ → ℝ) (hℓ : ∀ t, 1 ≤ t → 0 < ℓ t) (hmono : ∀ t t', 1 ≤ t → t ≤ t' → ℓ t ≤ ℓ t')
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {T : ℕ} (hT : 2 ≤ T) :
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    let second : ℕ → ℝ := fun s ↦
      8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s
    let Γ : ℝ := ∑ s ∈ Finset.Ico 1 T,
        (if b s < b T then min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2)) (second s)
          else second s) +
      2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ T + 1 / 2 + Γ := by
  sorry
