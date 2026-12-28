/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.Minimax

/-! # P017, `lem:local`: local instances of a rich class -/

@[expose] public section

/-- [INC-P017, Lemma `lem:local`] (version 2 of the paper) Let `𝒞` be rich at variance `σ̄²` and
let `ε' > 0`. There are a law `ν₀ ∈ 𝒞` with mean `μ₀`, a set `D ∈ {ℝ, [0, ∞), (-∞, 0]}`, a function
`s` with `∫ s dν₀ = 0`, `∫ s² dν₀ = 1` and `∫ s⁴ dν₀ < ∞`, a constant `c > 0` with `c ≥ σ̄ - ε'`,
and, for each `y ∈ D` and `T` large, a law `ν^{(T,y)} ∈ 𝒞` with density `p_{T,y}` with respect to
`ν₀`, such that:
(a) the mean of `ν^{(T,y)}` is `μ₀ + c y / √T + o(1/√T)`;
(b) `∫ p_{T,y}² dν₀ ≤ 1 + C_y / T` for a constant `C_y`;
(c) if `ζ_1, ζ_2, …` are independent of law `ν₀`, then, in probability as `T → ∞`,
`max_{m ≤ T} |∑_{i ≤ m} log p_{T,y}(ζ_i) - (y/√T) ∑_{i ≤ m} s(ζ_i) + y² m / (2T)| → 0`.

Differences of form with the paper:

* "Rich at variance `σ̄²`" is `RegularR2 C σbar` with `σ̄ > 0` (Definition `def:regular`).
* The properties of `(ν₀, D, s, c, p)`, except `c ≥ σ̄ - ε'`, are the structure `IsLocalFamily`,
  which is the hypothesis of Lemma `lem:transfer`. It says that `ν₀`, and `ν^{(T,y)}` for `T` large
  (how large depends on `y`), are probabilities of `𝒞` with a finite mean, and that `s` and the
  densities are measurable: the paper's "law", "mean", "function" and "density".
* `ν^{(T,y)}` is `localLaw ν₀ p T y`, the measure of density `p T y ≥ 0` with respect to `ν₀`.
* (a) is `√T (∫ x dν^{(T,y)} - μ₀) → c y`. (b) is for `T` large, with a lower Lebesgue integral.
* (c): the variables are the coordinates of `ℝ^ℕ` under the product of the laws `ν₀`, from the
  index `0`. The convergence in probability is that of the probability of a deviation of at least
  `δ`, for every `δ > 0`; the maximum is written `∃ m ≤ T`. Where the density vanishes the paper's
  logarithm is `-∞` and Lean's is `0`: the event also contains the sequences that meet a zero of
  the density. -/
theorem Incognita.Statements.P017.local_family
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ} (hσ : 0 < σbar)
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (ν₀ : MeasureTheory.Measure ℝ) (D : Set ℝ) (s : ℝ → ℝ) (c : ℝ) (p : ℕ → ℝ → ℝ → ℝ),
      Incognita.StochasticBandits.IsLocalFamily C ν₀ D s c p ∧ σbar - ε' ≤ c := by
  sorry
