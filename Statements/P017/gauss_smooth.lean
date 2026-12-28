/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # P017, `lem:gauss`, second claim: the posterior means and dispersions are smooth -/

@[expose] public section

/-- [INC-P017, Lemma `lem:gauss`, second claim] The functions `m_k` and `q_k` are `C^∞` in
`(t, s)`, for `t ∈ (0, 1]` and `s` a state, and can be differentiated under the integral.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention).
* The paper's `ρ` is the measure of Lemma `lem:prior`, under Assumption `ass:good`, which Theorem
  `thm:strict` refutes. Here `ρ` is any finite exchangeable measure on `S`; the measure of
  `lem:prior` is one, and the paper's proof uses only that it is finite and carried by `S`.
* `m_k(t, s)` and `q_k(t, s)` are `LimitGame.postMean ρ t s k` and
  `LimitGame.postDispersion ρ t s k` (Definition `def:state`), defined for all real `t` and all
  pairs `s = (y, a)`. The set of the `(t, s)` of the paper is not open (`t ≤ 1`, `|a| ≤ 1`,
  `∑_k y_k = 0`): "`C^∞`" is `ContDiffAt ℝ ∞`, at each point of this set, of these functions of
  `(t, y, a) ∈ ℝ × ℝ^K × ℝ^K`.
* "Can be differentiated under the integral" is said of the integrals with respect to `ρ` of the
  paper's proof, `m_k(t, s) = ∫ (g_k/√t) Λ_{g/√t}(s) ρ(dg)` and the same for `q_k`, since `ρ_t`
  depends on `t`: for every order `n`, the `n`-th derivative of the integrand is integrable, and
  its integral is the `n`-th derivative of `m_k` or `q_k`. For `n = 0` this is the
  formula itself. -/
theorem Incognita.Statements.P017.gauss_smooth
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) (k : α) :
    (ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.postMean ρ x.1 x.2 k) (t, s) ∧
      ∀ n : ℕ,
        MeasureTheory.Integrable (fun g : α → ℝ ↦
          iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            ((Real.sqrt x.1)⁻¹ • g) k *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s)) ρ ∧
        iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            Incognita.StochasticBandits.LimitGame.postMean ρ x.1 x.2 k) (t, s) =
          ∫ g, iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            ((Real.sqrt x.1)⁻¹ • g) k *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s) ∂ρ) ∧
    (ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.postDispersion ρ x.1 x.2 k) (t, s) ∧
      ∀ n : ℕ,
        MeasureTheory.Integrable (fun g : α → ℝ ↦
          iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            (((Real.sqrt x.1)⁻¹ • g) k -
                Incognita.StochasticBandits.LimitGame.clockMean ((Real.sqrt x.1)⁻¹ • g) x.2) ^ 2 *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s)) ρ ∧
        iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            Incognita.StochasticBandits.LimitGame.postDispersion ρ x.1 x.2 k) (t, s) =
          ∫ g, iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            (((Real.sqrt x.1)⁻¹ • g) k -
                Incognita.StochasticBandits.LimitGame.clockMean ((Real.sqrt x.1)⁻¹ • g) x.2) ^ 2 *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s) ∂ρ) := by
  sorry
