/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindowsChecks

/-! # P017, `lem:affine`: the vectors at a state are affinely independent

The proof of the frozen statement `Incognita.Statements.P017.affine` [INC-P017, Lemma `lem:affine`],
as in the paper: a relation `∑_l c_l g_l = 0`, true for almost every `g`, stays true when `g_i` and
`g_k` are exchanged, so `(c_i - c_k) (g_i - g_k) = 0` almost everywhere, and all the `c_l` are
equal.

## Main statements

* `Incognita.P017.affine` [INC-P017, Lemma `lem:affine`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- [INC-P017, Lemma `lem:affine`] For every state `s₀`, the vectors `v_1, …, v_K` of Definition
`def:vectors` are affinely independent. -/
theorem affine
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    (hnd : ∀ j l : α, j ≠ l → 0 < ρ {g | g j ≠ g l})
    {s₀ : (α → ℝ) × (α → ℝ)}
    (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) :
    AffineIndependent ℝ (Incognita.StochasticBandits.LimitGame.stateVector ρ s₀) := by
  classical
  have hmem := memLp_sub_clockMean_stateMeasure hρ hs₀
  have ht : (√(∑ k, s₀.2 k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2
    (Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty)).ne'
  rw [affineIndependent_iff_of_fintype]
  intro c hc h0
  rw [Finset.weightedVSub_eq_linear_combination _ hc] at h0
  -- the relation holds for almost every `g`
  have h1 : ∀ᵐ g ∂stateMeasure ρ s₀, ∑ l, c l * g l = 0 := by
    have hv : ∀ l, stateVector ρ s₀ l = (hmem l).toLp _ := fun l ↦ dite_eq_left (hmem l)
    have hsum := Lp.coeFn_finsetSum Finset.univ fun l ↦ c l • stateVector ρ s₀ l
    rw [h0] at hsum
    have hsmul : ∀ᵐ g ∂stateMeasure ρ s₀, ∀ l,
        (c l • stateVector ρ s₀ l : Lp ℝ 2 (stateMeasure ρ s₀)) g =
          c l * (g l - clockMean g s₀) := ae_all_iff.2 fun l ↦ by
      filter_upwards [Lp.coeFn_smul (c l) (stateVector ρ s₀ l), (hmem l).coeFn_toLp] with g h2 h3
      rw [h2, Pi.smul_apply, hv, h3, smul_eq_mul]
    filter_upwards [hsum, hsmul, Lp.coeFn_zero ℝ 2 (stateMeasure ρ s₀)] with g h2 h3 h4
    rw [h4, Pi.zero_apply, Finset.sum_apply] at h2
    simp only [h3, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, zero_mul, sub_zero] at h2
    exact h2.symm
  have h2 : ∀ᵐ g ∂ρ, ∑ l, c l * g l = 0 := by
    rw [stateMeasure, ae_withDensity_iff (measurable_ofReal_stateLikelihood s₀), scaledPrior,
      ae_map_iff (by fun_prop) (by
        refine MeasurableSet.imp ?_ (measurableSet_eq_fun (by fun_prop) measurable_const)
        exact (measurableSet_eq_fun (measurable_ofReal_stateLikelihood s₀) measurable_const).compl)]
      at h1
    filter_upwards [h1] with g hg
    have h := hg (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left ht
  have hperm : ∀ e : Equiv.Perm α, Measurable fun (g : α → ℝ) k ↦ g (e k) := fun e ↦ by fun_prop
  -- the coefficients are equal
  have h3 : ∀ i k, i ≠ k → c i = c k := fun i k hik ↦ by
    by_contra hne
    have h5 : ∀ᵐ g ∂ρ, ∑ l, c l * g (Equiv.swap i k l) = 0 := by
      have h := h2
      rw [← hρ.map_perm (Equiv.swap i k)] at h
      exact ae_of_ae_map (hperm _).aemeasurable h
    refine (hnd i k hik).ne' (measure_mono_null ?_ (ae_iff.1 (h2.and h5)))
    intro g hg hgood
    refine hg (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne)))
    have h4 : ∑ l, c l * (g l - g (Equiv.swap i k l)) = (c i - c k) * (g i - g k) := by
      rw [← Finset.sum_subset (Finset.subset_univ {i, k}) fun l _ hl ↦ ?_, Finset.sum_pair hik,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      · ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rw [Equiv.swap_apply_of_ne_of_ne hl.1 hl.2, sub_self, mul_zero]
    rw [← h4]
    simp [mul_sub, Finset.sum_sub_distrib, hgood.1, hgood.2]
  -- so they vanish, since their sum does
  intro i
  have h4 : ∀ k, c k = c i := fun k ↦ by
    rcases eq_or_ne k i with rfl | h
    exacts [rfl, h3 k i h]
  simpa [h4] using hc

end Incognita.P017
