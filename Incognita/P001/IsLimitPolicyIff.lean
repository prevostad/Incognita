/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Martingale.Basic
public import Incognita.StochasticBandits.LimitGameChecks

/-! # P001, `lem:g-compact`(i): the limit policies by their martingale conditions

The proof of the frozen statement `Incognita.Statements.P001.isLimitPolicy_iff` [INC-P001, Lemma
`lem:g-compact`(i)]: a probability `Q` on the canonical space, carried by
`C₀([0,1], ℝ^K) × 𝒜`, is a limit policy if and only if, for every process `M` of
`𝓜 = {X_k, X_k X_j - 1{k = j} τ_k}`, every `u ≤ t` and every bounded `𝓕_u`-measurable `Z`,
`M_t` is integrable and `E_Q[(M_t - M_u) Z] = 0`.

The processes of `𝓜` are continuous functions of the coordinate `(X(t), τ(t))`, hence adapted to
the coordinate filtration; the equivalence is then the characterization of the martingales by
their integrals against bounded measurable variables
(`Incognita.Martingale.integral_sub_mul_eq_zero` for one direction,
`Incognita.StochasticBandits.LimitGame.martingale_map` with the identity map for the other),
applied to each process of `𝓜`.

## Main statements

* `martingale_iff_forall_integral`: an adapted real process on the canonical space is a
  martingale under a probability `Q` iff it satisfies the conditions of the lemma.
* `Incognita.P001.isLimitPolicy_iff` [INC-P001, Lemma `lem:g-compact`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Martingale

variable {α : Type*} [Fintype α]

/-- A process of the canonical space adapted to the coordinate filtration is a martingale under
a probability `Q` if and only if, for every `u ≤ t` and every bounded `𝓕_u`-measurable `Z`, `f t`
is integrable and `E_Q[(f t - f u) Z] = 0`. -/
lemma martingale_iff_forall_integral {Q : Measure (Omega α)} [IsProbabilityMeasure Q]
    {f : I → Omega α → ℝ} (hf : StronglyAdapted (filtration α) f) :
    Martingale f (filtration α) Q ↔
      ∀ u t : I, u ≤ t → ∀ Z : Omega α → ℝ, Measurable[filtration α u] Z →
        (∃ C, ∀ ω, |Z ω| ≤ C) →
        Integrable (f t) Q ∧ ∫ ω, (f t ω - f u ω) * Z ω ∂Q = 0 := by
  constructor
  · rintro hM u t hut Z hZ ⟨C, hC⟩
    exact ⟨hM.integrable t, Incognita.Martingale.integral_sub_mul_eq_zero hM hut
      hZ.stronglyMeasurable hC⟩
  · intro h
    have hint : ∀ t, Integrable (f t) Q := fun t ↦
      (h t t le_rfl 0 measurable_const ⟨0, fun _ ↦ by simp⟩).1
    have hM := martingale_map (P := Q) measurable_id hf hint fun u t hut A hA ↦ ?_
    · rwa [Measure.map_id] at hM
    have hZ : Measurable[filtration α u] (A.indicator (1 : Omega α → ℝ)) :=
      measurable_const.indicator hA
    have h₀ := (h u t hut _ hZ ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩).2
    have e : (fun ω ↦ (f t ω - f u ω) * A.indicator 1 ω) = A.indicator fun ω ↦ f t ω - f u ω := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [e, integral_indicator ((filtration α).le u A hA),
      integral_sub (hint t).integrableOn (hint u).integrableOn, sub_eq_zero] at h₀
    exact h₀

end Martingale

/-- [INC-P001, Lemma `lem:g-compact`(i)] A probability `Q` on `Ω`, carried by
`C₀([0,1], ℝ^K) × 𝒜`, is a limit policy if and only if, for every
`M ∈ 𝓜 = {X_k, X_k X_j - 1{k = j} τ_k}`, every `u ≤ t` and every bounded `𝓕_u`-measurable `Z`,
`M_t` is integrable and `E_Q[(M_t - M_u) Z] = 0`. Each process of `𝓜` is a continuous function of
the coordinate `(X(t), τ(t))`, hence adapted, and `martingale_iff_forall_integral` applies to it.
The hypothesis `[Nontrivial α]` of the frozen statement (`K ≥ 2`) is not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem isLimitPolicy_iff
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : MeasureTheory.IsProbabilityMeasure Q)
    (hΩ : ∀ᵐ ω ∂Q, ω.1 0 = 0 ∧ ω.2 ∈ Incognita.StochasticBandits.LimitGame.allocations α) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ↔
      (∀ k, ∀ u t : unitInterval, u ≤ t →
        ∀ Z : Incognita.StochasticBandits.LimitGame.Omega α → ℝ,
          @Measurable _ ℝ (Incognita.StochasticBandits.LimitGame.filtration α u) _ Z →
          (∃ C, ∀ ω, |Z ω| ≤ C) →
          MeasureTheory.Integrable (fun ω ↦ ω.1 t k) Q ∧
            ∫ ω, (ω.1 t k - ω.1 u k) * Z ω ∂Q = 0) ∧
      (∀ k j, ∀ u t : unitInterval, u ≤ t →
        ∀ Z : Incognita.StochasticBandits.LimitGame.Omega α → ℝ,
          @Measurable _ ℝ (Incognita.StochasticBandits.LimitGame.filtration α u) _ Z →
          (∃ C, ∀ ω, |Z ω| ≤ C) →
          MeasureTheory.Integrable
              (fun ω ↦ ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) Q ∧
            ∫ ω, ((ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) -
              (ω.1 u k * ω.1 u j - if k = j then ω.2 u k else 0)) * Z ω ∂Q = 0) := by
  have hX : ∀ k, StronglyAdapted (filtration α) fun t (ω : Omega α) ↦ ω.1 t k := fun k t ↦
    stronglyMeasurable_comp_coord (g := fun p : (α → ℝ) × (α → ℝ) ↦ p.1 k) (by fun_prop) t
  have hXX : ∀ k j, StronglyAdapted (filtration α)
      fun t (ω : Omega α) ↦ ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0 := fun k j t ↦
    stronglyMeasurable_comp_coord
      (g := fun p : (α → ℝ) × (α → ℝ) ↦ p.1 k * p.1 j - if k = j then p.2 k else 0)
      (by split_ifs <;> fun_prop) t
  constructor
  · intro hL
    exact ⟨fun k ↦ (martingale_iff_forall_integral (hX k)).1 (hL.martingale k),
      fun k j ↦ (martingale_iff_forall_integral (hXX k j)).1 (hL.martingale_mul k j)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hQ, hΩ, fun k ↦ (martingale_iff_forall_integral (hX k)).2 (h₁ k),
      fun k j ↦ (martingale_iff_forall_integral (hXX k j)).2 (h₂ k j)⟩

end Incognita.P001
