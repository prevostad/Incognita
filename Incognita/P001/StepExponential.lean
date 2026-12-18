/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Martingale.Basic
public import Incognita.ForTauCeti.Probability.BrownianMotion.ExponentialPi
public import Incognita.P001.Likelihood

/-! # P001, `lem:g-step`, Step 1: the exponential martingales of the enlarged space

Step 1 of the paper's proof of `lem:g-step` (the frozen statement
`Incognita.Statements.P001.discrete_dense`, proved in `DiscreteDense.lean`)
enlarges the space `(Ω, Q)` of a
limit policy by a `K`-dimensional Brownian motion `β` independent of `(X, τ)`, and reads the arms
on the clocks `C_k(t) = τ_k(t ∧ 1) + δ t`, with the paths `Z_k(t) = X_k(t ∧ 1) + √δ β_k(t)`. To
apply `lem:g-time` (`clock_brownian`) it checks that, for every `h ∈ ℝ^K`,
`exp(∑_k h_k Z_k(t) - ½ ∑_k h_k² C_k(t))` is a martingale for the filtration
`𝓗_t = 𝓕_{t ∧ 1} ∨ σ(β(r) : r ≤ t)`. This file proves that bullet
(`martingale_exp_enlarged`), as in the paper:

* the process is `ℓ_h(t ∧ 1) · exp(√δ ⟨h, β(t)⟩ - (δ/2) |h|² t)`;
* the first factor is a `Q`-martingale for `(𝓕_{t ∧ 1})`: `lem:g-like`(a)
  (`likelihood_martingale`, already for the raw filtration of the canonical space, so the usual
  augmentation of the paper is not needed) read through `t ↦ t ∧ 1`
  (`Incognita.Martingale.comp_monotone`);
* the second factor is a martingale for the filtration of `β`
  (`TauCeti.Probability.martingale_exp_sum_pi`);
* their product is a martingale for the joined filtration on the product space
  (`MeasureTheory.Martingale.mul_prod`, the paper's π-λ argument).

The enlarged space is `Ω × Ω'^α` with the measure `Q ⊗ μ^{⊗α}`, where `B` is a Brownian motion
for a filtration `𝓕'` of `(Ω', μ)` (for example Tau Ceti's Wiener measure and its coordinate
process); `β_k(t)(ω) = B_t(ω'_k)`.

## Main statements

* `Incognita.P001.martingale_exp_enlarged`: the exponential martingale of Step 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits

/-- [INC-P001, Lemma `lem:g-step`, Step 1, the exponential martingales] Let `Q` be a limit policy
and `B` a Brownian motion for a filtration `𝓕'` of `(Ω', μ)`. On `Ω × Ω'^α` with the measure
`Q ⊗ μ^{⊗α}`, let `Z_k(t) = X_k(t ∧ 1) + √δ B_t(ω'_k)` and `C_k(t) = τ_k(t ∧ 1) + δ t`. For every
`h ∈ ℝ^α`, `exp(∑_k h_k Z_k(t) - ½ ∑_k h_k² C_k(t))` is a martingale for the filtration
`𝓗_t = 𝓕_{t ∧ 1} ⊗ σ(∏_k 𝓕'_t)` (`t ∧ 1` is `Set.projIcc 0 1`). -/
theorem martingale_exp_enlarged {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : Measure (LimitGame.Omega α)} (hQ : LimitGame.IsLimitPolicy α Q)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ : Measure Ω'} {F : Filtration ℝ≥0 m'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsFilteredPreBrownianReal F B μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace (LimitGame.Omega α × (α → Ω'))))
    (hH : ∀ t, H t =
      MeasurableSpace.comap Prod.fst
          (LimitGame.filtration α (Set.projIcc 0 1 zero_le_one (t : ℝ))) ⊔
        MeasurableSpace.comap Prod.snd
          (⨆ k, MeasurableSpace.comap (fun y : α → Ω' ↦ y k) (F t)))
    (h : α → ℝ) :
    Martingale (fun t ω ↦ Real.exp
      (∑ k, h k * (ω.1.1 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k + √δ * B t (ω.2 k)) -
        1 / 2 * ∑ k, h k ^ 2 * (ω.1.2 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k + δ * t)))
      H (Q.prod (Measure.pi fun _ : α ↦ μ)) := by
  have := hQ.isProbabilityMeasure
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hp : Monotone fun t : ℝ≥0 ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) :=
    (Set.monotone_projIcc zero_le_one).comp NNReal.coe_mono
  -- the filtration `𝓕_{t ∧ 1}` of the canonical space, and that of the Brownian motions
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (LimitGame.Omega α)) :=
    ⟨fun t ↦ LimitGame.filtration α (Set.projIcc 0 1 zero_le_one (t : ℝ)),
      fun _ _ hst ↦ (LimitGame.filtration α).mono (hp hst),
      fun _ ↦ (LimitGame.filtration α).le _⟩
  let G' : Filtration ℝ≥0 (MeasurableSpace.pi : MeasurableSpace (α → Ω')) :=
    ⟨fun t ↦ ⨆ k, MeasurableSpace.comap (fun y : α → Ω' ↦ y k) (F t),
      fun _ _ hst ↦ iSup_mono fun _ ↦ MeasurableSpace.comap_mono (F.mono hst),
      fun t ↦ iSup_le fun k ↦ (MeasurableSpace.comap_mono (F.le t)).trans
        (measurable_pi_apply k).comap_le⟩
  have h1 := Incognita.Martingale.comp_monotone (likelihood_martingale hQ h).1 hp G fun _ ↦ rfl
  have h2 := martingale_exp_sum_pi (fun _ : α ↦ hB) (fun k ↦ √δ * h k) G' fun _ ↦ rfl
  have h3 := h1.mul_prod h2 H hH
  convert h3 using 1
  funext t ω
  rw [← Real.exp_add]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt hδ]
  ring

end Incognita.P001
