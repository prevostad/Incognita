/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RealizeDiscrete
public import Incognita.P001.StepBrownian

/-! # P001, `lem:g-step`, Step 4: realization of the copy

Step 4 of the proof of [INC-P001, Lemma `lem:g-step`]: on each cell `[t_j, t_{j+1}]` of a grid,
the copy plays the proportions `p_j` and its observed path is
`X(t) = X(t_j) + Ŷ^{(j)}((t - t_j) p_j)`, where `Ŷ^{(j)}` is a `K`-dimensional standard Brownian
motion independent of a σ-algebra `ℐ_j` (Step 3), the `ℐ_j` increase, `p_j` is
`ℐ_j`-measurable with positive coordinates, and `X` on `[0, t_j]` is `ℐ_j`-measurable. Then
`(X, τ)` has the law of a discrete policy on the grid.

As in the paper, `B(t) - B(t_j) := (X(t) - X(t_j)) / √p_j` on the cell `j`; by
`lem:g-restart`(b) (`restart_scaling`), `r ↦ Ŷ^{(j)}(p_j r) / √p_j` is a Brownian motion
independent of `ℐ_j`, so `B` is a Brownian motion for a filtration `𝒢̃` with `ℐ_j ≤ 𝒢̃_{t_j}`
(`exists_filtration_brownian_of_cells`), and `lem:g-real` (`realize_discrete`) applies. Here `B`
is written in closed form, `B(t) = ∑_i (X(t_i ∨ (t ∧ t_{i+1})) - X(t_i)) / √p_i`.

## Main statements

* `Incognita.P001.exists_discretePolicy_of_cells`: the copy has the law of a discrete policy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- [INC-P001, Lemma `lem:g-step`, Step 4] **Realization of the copy.** Let `g` be a grid,
`ℐ_0 ≤ ⋯ ≤ ℐ_{m-1}` sub-σ-algebras of a probability space, `Ŷ^{(j)} = W j` `K`-dimensional
standard Brownian motions (measurable values, continuous paths, every arm `IsPreBrownianReal`,
the arm paths independent), each independent of `ℐ_j`, and proportions `p_j` in the simplex,
`ℐ_j`-measurable, with positive coordinates. Let `X, τ` be continuous paths with
`X(0) = τ(0) = 0`, `τ(t) = τ(t_j) + (t - t_j) p_j` and `X(t) = X(t_j) + Ŷ^{(j)}((t - t_j) p_j)` on
the cell `[t_j, t_{j+1}]`, `X(t)` measurable, and `ℐ_j`-measurable for `t ≤ t_j`. Then there is a
discrete policy `π` on the grid `g` with `Q^π = Law(X, τ)`. -/
theorem exists_discretePolicy_of_cells {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : Measure Ω') [IsProbabilityMeasure P']
    (g : TimeGrid) (ℐ : Fin g.m → MeasurableSpace Ω') (hℐ : ∀ j, ℐ j ≤ mΩ')
    (hℐm : Monotone ℐ)
    (W : Fin g.m → ℝ≥0 → Ω' → α → ℝ) (hWm : ∀ j r, Measurable (W j r))
    (hWc : ∀ j ω, Continuous fun r ↦ W j r ω)
    (hW : ∀ j k, IsPreBrownianReal (fun r ω ↦ W j r ω k) P')
    (hWi : ∀ j, iIndepFun (fun k ω (r : ℝ≥0) ↦ W j r ω k) P')
    (hWℐ : ∀ j, Indep (MeasurableSpace.comap (fun ω (r : ℝ≥0) (k : α) ↦ W j r ω k)
      inferInstance) (ℐ j) P')
    (p : Fin g.m → Ω' → α → ℝ) (hpm : ∀ j, Measurable[ℐ j] (p j))
    (hp : ∀ j ω, p j ω ∈ LMLExplore.simplex α) (hppos : ∀ j ω k, 0 < p j ω k)
    (X τ : Ω' → C(I, α → ℝ)) (hXm : ∀ t, Measurable fun ω ↦ X ω t)
    (hXpast : ∀ (j : Fin g.m) (t : I), t ≤ g.t j.castSucc → Measurable[ℐ j] fun ω ↦ X ω t)
    (hX0 : ∀ ω, X ω 0 = 0) (hτ0 : ∀ ω, τ ω 0 = 0)
    (hτ : ∀ ω (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ →
      ∀ k, τ ω t k = τ ω (g.t j.castSucc) k + ((t : ℝ) - g.t j.castSucc) * p j ω k)
    (hX : ∀ ω (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ →
      ∀ k, X ω t k = X ω (g.t j.castSucc) k +
        W j (Real.toNNReal (((t : ℝ) - g.t j.castSucc) * p j ω k)) ω k) :
    ∃ π : DiscretePolicy α, π.grid = g ∧ π.law P U Y = P'.map fun ω ↦ (X ω, τ ω) := by
  -- the grid
  have hgm : ∀ a b : Fin (g.m + 1), (a : ℕ) ≤ b → g.t a ≤ g.t b := fun a b h ↦
    g.strictMono.monotone (Fin.le_iff_val_le_val.2 h)
  -- the scaled Brownian motions `V_j(r) = Ŷ^{(j)}(p_j r) / √p_j`
  set c : Fin g.m → Ω' → α → ℝ≥0 := fun j ω k ↦ Real.toNNReal (p j ω k) with hc
  have hcm : ∀ j, Measurable[ℐ j] (c j) := fun j ↦
    (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply k).real_toNNReal).comp (hpm j)
  have hcpos : ∀ j ω k, 0 < c j ω k := fun j ω k ↦ Real.toNNReal_pos.2 (hppos j ω k)
  have hcp : ∀ j ω k, (c j ω k : ℝ) = p j ω k := fun j ω k ↦
    Real.coe_toNNReal _ (hppos j ω k).le
  have hscale := fun j ↦ restart_scaling P' (ℐ j) (hℐ j) (W j) (hWm j) (hWc j) (hW j) (hWi j)
    (hWℐ j) (c j) (hcm j) (hcpos j)
  have hVm : ∀ j r, Measurable fun ω k ↦ W j (c j ω k * r) ω k / Real.sqrt (c j ω k) := by
    intro j r
    have hu : Measurable (Function.uncurry fun (r : ℝ≥0) ω ↦ W j r ω) :=
      measurable_uncurry_of_continuous_of_measurable (hWc j) (hWm j)
    refine measurable_pi_iff.2 fun k ↦ ?_
    have hck : Measurable fun ω ↦ c j ω k :=
      (measurable_pi_apply k).comp ((hcm j).mono (hℐ j) le_rfl)
    have h1 : Measurable fun ω ↦ W j (c j ω k * r) ω k :=
      (measurable_pi_apply k).comp (hu.comp ((hck.mul_const r).prodMk measurable_id))
    exact h1.div hck.coe_nnreal_real.sqrt
  -- the Brownian motion `B`
  set cl : Fin g.m → I → I := fun i t ↦ max (g.t i.castSucc) (min t (g.t i.succ)) with hcl
  have hcl_self : ∀ i, cl i (g.t i.castSucc) = g.t i.castSucc := fun i ↦
    max_eq_left (min_le_left _ _)
  have hcl_lt : ∀ (i j : Fin g.m) (t : I), i < j → g.t j.castSucc ≤ t →
      cl i t = g.t i.succ := by
    intro i j t hij ht
    have h1 : g.t i.succ ≤ g.t j.castSucc := hgm _ _ (by simp; omega)
    simp only [hcl, min_eq_right (h1.trans ht)]
    exact max_eq_right (hgm _ _ (by simp))
  have hcl_ge : ∀ (i j : Fin g.m) (t : I), j ≤ i → t ≤ g.t j.succ → j < i ∨ t ≤ g.t j.castSucc →
      cl i t = g.t i.castSucc := by
    intro i j t hij ht h
    have h1 : t ≤ g.t i.castSucc := by
      rcases h with h | h
      · exact ht.trans (hgm _ _ (by simp; omega))
      · exact h.trans (hgm _ _ (by simp; omega))
    exact max_eq_left ((min_le_left _ _).trans h1)
  set B : I → Ω' → α → ℝ := fun t ω k ↦
    ∑ i, (X ω (cl i t) k - X ω (g.t i.castSucc) k) / Real.sqrt (p i ω k) with hB
  have hBm : ∀ t, Measurable (B t) := fun t ↦ measurable_pi_iff.2 fun k ↦
    Finset.measurable_sum _ fun i _ ↦
      ((((measurable_pi_apply k).comp (hXm _)).sub ((measurable_pi_apply k).comp (hXm _))).div
        ((measurable_pi_apply k).comp ((hpm i).mono (hℐ i) le_rfl)).sqrt)
  have hBpast : ∀ (j : Fin g.m) (t : I), t ≤ g.t j.castSucc → Measurable[ℐ j] (B t) := by
    intro j t ht
    refine @Measurable.of_eval Ω' α (fun _ ↦ ℝ) (ℐ j) _ _ fun k ↦
      Finset.measurable_sum _ fun i _ ↦ ?_
    rcases lt_or_ge i j with hij | hij
    · have h1 : cl i t ≤ g.t j.castSucc :=
        (max_le (hgm _ _ (by simp; omega)) ((min_le_right _ _).trans (hgm _ _ (by simp; omega))))
      exact (((measurable_pi_apply k).comp (hXpast j _ h1)).sub
        ((measurable_pi_apply k).comp (hXpast j _ (hgm _ _ (by simp; omega))))).div
        ((measurable_pi_apply k).comp ((hpm i).mono (hℐm hij.le) le_rfl)).sqrt
    · have h0 : (fun ω ↦ (X ω (cl i t) k - X ω (g.t i.castSucc) k) / Real.sqrt (p i ω k)) =
          fun _ ↦ 0 := by
        funext ω
        rw [hcl_ge i j t hij (ht.trans (hgm _ _ (by simp))) (Or.inr ht), sub_self, zero_div]
      rw [h0]
      exact measurable_const
  have hBc : ∀ ω, Continuous fun t ↦ B t ω := fun ω ↦ continuous_pi fun k ↦
    continuous_finsetSum _ fun i _ ↦
      ((((continuous_apply k).comp ((X ω).continuous.comp
        (continuous_const.max (continuous_id.min continuous_const)))).sub
        continuous_const).div_const _)
  have hB0 : ∀ ω, B 0 ω = 0 := by
    intro ω
    funext k
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h : cl i 0 = g.t i.castSucc :=
      max_eq_left ((min_le_left _ _).trans unitInterval.nonneg')
    rw [h, sub_self, zero_div]
  -- on a cell, the increment of `B` is that of `X` divided by `√p_j`
  have hdiff : ∀ ω (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ → ∀ k,
      B t ω k - B (g.t j.castSucc) ω k =
        (X ω t k - X ω (g.t j.castSucc) k) / Real.sqrt (p j ω k) := by
    intro ω j t hjt htj k
    simp only [hB]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · rw [hcl_self, sub_self, zero_div, sub_zero]
      simp only [hcl, min_eq_left htj, max_eq_right hjt]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hcl_lt i j t h hjt, hcl_lt i j _ h le_rfl, sub_self]
      · rw [hcl_ge i j t h.le htj (Or.inl h),
          hcl_ge i j _ h.le (hgm _ _ (by simp)) (Or.inl h), sub_self]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hBV : ∀ (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ →
      B t = B (g.t j.castSucc) +
        (fun ω k ↦ W j (c j ω k * Real.toNNReal ((t : ℝ) - g.t j.castSucc)) ω k /
          Real.sqrt (c j ω k)) := by
    intro j t hjt htj
    funext ω k
    rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add', hdiff ω j t hjt htj k,
      hX ω j t hjt htj k, add_sub_cancel_left, hcp, hc, ← Real.toNNReal_mul (hppos j ω k).le,
      mul_comm]
  obtain ⟨G, hℐG, hBa, hBi, hBl⟩ := exists_filtration_brownian_of_cells g ℐ hℐ hℐm B hBm hBpast
    (fun j r ω k ↦ W j (c j ω k * r) ω k / Real.sqrt (c j ω k)) hVm
    (fun j ω ↦ continuous_pi fun k ↦ (hscale j).2.2.1 ω k)
    (fun j ↦ (hscale j).1) (fun j ↦ (hscale j).2.1) (fun j ↦ (hscale j).2.2.2) hBV
  refine realize_discrete P U Y hM P' G B hBa hBc hB0 hBi hBl g p
    (fun i ↦ (hpm i).mono (hℐG i) le_rfl) (hp) X τ hX0 hτ0 hτ fun ω j t hjt htj k ↦ ?_
  have hs : Real.sqrt (p j ω k) ≠ 0 := (Real.sqrt_pos.2 (hppos j ω k)).ne'
  rw [hdiff ω j t hjt htj k, mul_div_cancel₀ _ hs, add_sub_cancel]

end Incognita.P001
