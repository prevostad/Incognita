/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Counterexample

/-! # P004, Lemmas `lem:pairs`, `lem:jump` and Proposition `prop:key` (finiteness)

Proofs of three frozen statements whose content is already proved, in another form, in the
proofs of Theorems `thm:main` and `thm:counter`:

* `max_ge_sum_sub_pairs` ([INC-P004, Lemma `lem:pairs`]), for `u : Fin n → ℝ`, from the form
  with `u : ℕ → ℝ` and `fold max 0` (`sum_sub_sum_min_le_fold_max`);
* `jump_index_ge` ([INC-P004, Lemma `lem:jump`]), for `y ≥ 0` in `EReal`, from the case `y > 0`
  in `ℝ` (`jump_index_le`);
* `gamma_lt_top` ([INC-P004, Proposition `prop:key`, finiteness]), which is
  `devFunctional_lt_top`.
-/

@[expose] public section

open MeasureTheory Finset LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal

namespace Incognita.P004

/-- The sum over the pairs `k < k'` of `Fin n` written over `range n`, the larger index outside,
for the extension of `u` by `0`. -/
private lemma sum_Ioi_min_eq_sum_range {n : ℕ} (u : Fin n → ℝ) :
    ∑ k, ∑ k' ∈ Ioi k, min (u k) (u k') =
      ∑ k ∈ range n, ∑ j ∈ range k,
        min (if h : j < n then u ⟨j, h⟩ else 0) (if h : k < n then u ⟨k, h⟩ else 0) := by
  set v : ℕ → ℝ := fun j ↦ if h : j < n then u ⟨j, h⟩ else 0 with hv
  have hvu : ∀ k : Fin n, v k = u k := fun k ↦ by simp [hv, k.isLt]
  have hr : ∀ k ∈ range n, ∑ j ∈ range k, min (v j) (v k) =
      ∑ j ∈ range n, if j < k then min (v j) (v k) else 0 := fun k hk ↦ by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_range, mem_filter] at hk ⊢
    omega
  rw [sum_congr rfl hr, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if j < _ then min (v j) (v _) else 0), hvu,
    Fin.val_fin_lt]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_filter]
  congr 1
  ext k'
  simp

/-- [INC-P004, Lemma `lem:pairs`] For `n ≥ 1` and nonnegative reals `u_1, …, u_n`,
`max_k u_k ≥ ∑_k u_k - ∑_{k < k'} min {u_k, u_{k'}}`. From the form over `range n` with
`fold max 0` (`sum_sub_sum_min_le_fold_max`), for the extension of `u` by `0`. -/
theorem max_ge_sum_sub_pairs {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ)
    (hu : ∀ k, 0 ≤ u k) :
    ∑ k, u k - ∑ k, ∑ k' ∈ Finset.Ioi k, min (u k) (u k') ≤ ⨆ k, u k := by
  set v : ℕ → ℝ := fun j ↦ if h : j < n then u ⟨j, h⟩ else 0 with hv
  have hvu : ∀ k : Fin n, v k = u k := fun k ↦ by simp [hv, k.isLt]
  have hsum : ∑ k, u k = ∑ k ∈ range n, v k := by
    rw [← Fin.sum_univ_eq_sum_range]; simp_rw [hvu]
  have hbdd : BddAbove (Set.range u) := (Set.finite_range u).bddAbove
  have hfold : (range n).fold max 0 v ≤ ⨆ k, u k := by
    refine (Finset.fold_max_le _).2 ⟨(hu ⟨0, hn⟩).trans (le_ciSup hbdd _), fun k hk ↦ ?_⟩
    have hk' : k < n := mem_range.1 hk
    simpa [hv, hk'] using le_ciSup hbdd ⟨k, hk'⟩
  rw [hsum, sum_Ioi_min_eq_sum_range]
  exact (sum_sub_sum_min_le_fold_max v n fun k hk ↦ by simp [hv, hk, hu]).trans hfold

/-- [INC-P004, Lemma `lem:jump`] Let `s ≥ 1`, let `x_1, …, x_{s-1} ≤ 1` and `y ≥ 0`, and let `Q̂`
be the empirical law of `(x_1, …, x_{s-1}, -y)`. Then `s 𝒦_inf(Q̂, 0) + log s ≥ log y - 1`, with
`log 0 = -∞`. For `y = 0` the left side is `-∞`; for `y > 0` this is `jump_index_le` (in `ℝ`, with
`𝒦_inf` through `toReal`) when `𝒦_inf(Q̂, 0) < ∞`, and the right side is `∞` otherwise. -/
theorem jump_index_ge {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ}
    (hx : ∀ l < s - 1, x l ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.log (ENNReal.ofReal y) - 1 ≤
      ((s : ℝ) : EReal) * ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • (∑ l ∈ Finset.range (s - 1), MeasureTheory.Measure.dirac (x l) +
            MeasureTheory.Measure.dirac (-y))) 0 : ENNReal) : EReal) +
        ((Real.log s : ℝ) : EReal) := by
  rcases hy.eq_or_lt with rfl | hy0
  · simp
  set x' : ℕ → ℝ := fun l ↦ if l < s - 1 then x l else -y with hx'
  have hsum : ∑ l ∈ range (s - 1), Measure.dirac (x l) + Measure.dirac (-y) =
      ∑ l ∈ range s, Measure.dirac (x' l) := by
    rw [show range s = range (s - 1 + 1) by congr 1; omega, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun l hl ↦ by simp [x', mem_range.1 hl]
    · simp [x']
  have h := jump_index_le hs (x := x') hy0 (fun l hl ↦ by simpa [x', hl] using hx l hl)
    (by simp [x'])
  rw [hsum, ENNReal.log_ofReal_of_pos hy0]
  set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x' l)) 0
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  by_cases hD : D = ⊤
  · rw [hD, EReal.coe_ennreal_top, EReal.mul_top_of_pos (by exact_mod_cast hs0),
      EReal.top_add_coe]
    exact le_top
  · rw [← ENNReal.ofReal_toReal hD, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_one, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 h

/-- [INC-P004, Proposition `prop:key`, finiteness] Let `P ∈ 𝒮_2` and `μ < m(P)`. Then
`Γ(P, μ) < ∞`: this is `devFunctional_lt_top`. -/
theorem gamma_lt_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) :
    Incognita.StochasticBandits.devFunctional P μ < ⊤ :=
  devFunctional_lt_top hP hμ

end Incognita.P004
