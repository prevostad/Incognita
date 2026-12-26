/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:unroll`: unrolling the batches

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:unroll`] Under Assumption `ass:schedule`, let `ℓ₀` be a rank such that
the first claim of Lemma `lem:onestep` holds at every rank `ℓ ≥ ℓ₀`. For `ℓ > ℓ₀` let `(β, ω)` be
the pair used at `t_{ℓ-1}`, with its `γ`, and let `Π_ℓ = ∏_{i=ℓ₀}^{ℓ-1} 3 (log(2 t_{i+1}))²`. There
is a constant `C`, which depends only on the grid, `K` and `ℓ₀`, such that for every `ℓ > ℓ₀` and
every sub-optimal arm `c`:
(i) for every outcome, `N_c(t_ℓ) ≤ Π_ℓ (t_{ℓ₀} + Δ_c^{-2β} ∑_{i=ℓ₀}^{ℓ-1} exp(min(Z_i, R_i))
t_i^{-γ})`;
(ii) `Π_ℓ ≤ exp(C (log log (16 t_ℓ))²)`;
(iii) `E_μ[N_c(t_ℓ)] ≤ Δ_c^{-2β} exp(C (log log (16 t_ℓ))²)`;
(iv) if moreover the second claim of Lemma `lem:onestep` holds at every rank `ℓ ≥ ℓ₀`, then, for
every outcome, `Δ_c N_c(t_ℓ) ≤ Π_ℓ (t_{ℓ₀} + ∑_{i=ℓ₀}^{ℓ-1} exp(min(Z_i, R_i)) t_i^{x - ½ +
ω_{i-1}/8 + (ω_{i-1} - ω_i)/4 + δ_i})`, with `ω_0 = ω_1`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The claims of Lemma `lem:onestep` are written with the pair `(β i, ω i)` used at the rank `i`,
  and assumed only for the instance and the arm of the conclusion. `R_i` is computed with `ω i`.
* The convention `ω_0 = ω_1` is the index `max (i - 1) 1`.
* In (iv), `δ` is the sequence for which the second claim is assumed. Its limit is not used, so it
  is not a hypothesis. -/
theorem Incognita.Statements.P015.unroll_batches {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ i, μ i →
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) →
      ∀ ℓ, ℓ₀ < ℓ →
        (∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
          (pullCount IT.action c (g.t ℓ) ω' : ℝ) ≤
            (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
              (g.t ℓ₀ + ((⨆ i, μ i) - μ c) ^ (-2 * β (ℓ - 1)) * ∑ i ∈ Finset.Ico ℓ₀ ℓ,
                Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                    (NAP.ceiling g (ω i) i)) *
                  (g.t i : ℝ) ^ (-NAP.driftRate x (β (ℓ - 1)) (ω (ℓ - 1))))) ∧
        (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) ≤
          Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ∧
        ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          ((⨆ i, μ i) - μ c) ^ (-2 * β (ℓ - 1)) *
            Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ∧
        ∀ δ : ℕ → ℝ,
          (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
            ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (i + 1)) ω' ≤
              3 * Real.log (2 * g.t (i + 1)) ^ 2 *
                  (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t i) ω') +
                Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                    (NAP.ceiling g (ω i) i)) *
                  (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                  (ω (max (i - 1) 1) - ω i) / 4 + δ i)) →
          ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
            ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t ℓ) ω' ≤
              (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
                (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ,
                  Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                      (NAP.ceiling g (ω i) i)) *
                    (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                  (ω (max (i - 1) 1) - ω i) / 4 + δ i)) := by
  sorry
