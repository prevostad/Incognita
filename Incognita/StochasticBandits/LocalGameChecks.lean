/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LocalGame
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Checks of the local game

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.LocalGame`
[INC-P017, Definitions `def:local` and `def:spider`]. The witness of the spiders, and the payoff of
this witness, are in `Incognita.P017.TwoArmSpider`.

## Main statements

* `clockMeasure_Icc`, `clockMeasure_Ioc`, `sum_clockMeasure` (known cases: the mass of an interval
  is the increment of the clock, and the measures of the clocks add up to the Lebesgue measure).
* `exists_isLocalWeights` (witness: the weights always exist), `IsLocalWeights.unique` (known case:
  they are unique for affinely independent vectors), `IsLocalWeights.inner_eq` (known case:
  `⟨v̂, v_j⟩ = ‖v̂‖²` for every `j`).
* `smul_mem_spiderLeg` (known case: the line `ℝ w` is in every leg).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval RealInnerProductSpace

namespace Incognita.StochasticBandits.LimitGame

/-! ### The measure of a clock -/

section Clock

variable {α : Type*} {τ : C(I, α → ℝ)} {j : α}

/-- The Stieltjes function of a continuous clock is the clock. -/
lemma stieltjesFunction_clock (h : Monotone fun t ↦ τ t j) :
    ⇑h.stieltjesFunction = fun t ↦ τ t j := funext fun x ↦ by
  rw [Monotone.stieltjesFunction_eq]
  exact ContinuousWithinAt.rightLim_eq
    (((continuous_apply j).comp τ.continuous).continuousWithinAt)

/-- **Known case**: `dτ_j` gives the mass `τ_j(b) - τ_j(a)` to `(a, b]`. -/
lemma clockMeasure_Ioc (h : Monotone fun t ↦ τ t j) (a b : I) :
    clockMeasure τ j (Set.Ioc a b) = ENNReal.ofReal (τ b j - τ a j) := by
  rw [clockMeasure, dite_eq_left h, StieltjesFunction.measure_Ioc, stieltjesFunction_clock h]

/-- **Known case**: `dτ_j` gives the mass `τ_j(b) - τ_j(a)` to `[a, b]`: it has no atom. -/
lemma clockMeasure_Icc (h : Monotone fun t ↦ τ t j) (a b : I) :
    clockMeasure τ j (Set.Icc a b) = ENNReal.ofReal (τ b j - τ a j) := by
  rw [clockMeasure, dite_eq_left h, StieltjesFunction.measure_Icc, stieltjesFunction_clock h,
    ContinuousWithinAt.leftLim_eq (f := fun t ↦ τ t j)
      (((continuous_apply j).comp τ.continuous).continuousWithinAt)]

/-- **Known case**: the measures of the clocks add up to the Lebesgue measure on `[0, 1]`. -/
lemma sum_clockMeasure [Fintype α] (hτ : τ ∈ allocations α) :
    ∑ j, clockMeasure τ j = volume := by
  refine (Measure.ext_of_Icc _ _ fun a b hab ↦ ?_).symm
  rw [sum_apply, unitInterval.volume_Icc]
  simp only [clockMeasure_Icc (hτ.1 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.2 (hτ.1 j hab),
    Finset.sum_sub_distrib, hτ.2.2, hτ.2.2]

end Clock

/-! ### The weights and the legs -/

section Weights

variable {α : Type*} [Fintype α] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : α → E} {w : α → ℝ}

/-- **Witness**: the weights of the local game exist, for every family of vectors. -/
lemma exists_isLocalWeights [Nonempty α] (v : α → E) : ∃ w, IsLocalWeights v w := by
  classical
  obtain ⟨i⟩ := ‹Nonempty α›
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range fun j ↦ v j - v i)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (U.starProjection_apply_mem (v i))
  have hexp : ∀ a : α → ℝ, ∑ j, a j • (v j - v i) = ∑ j, a j • v j - (∑ j, a j) • v i := fun a ↦ by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  let w : α → ℝ := fun j ↦ (Pi.single i 1 : α → ℝ) j - c j + (∑ l, c l) * (Pi.single i 1 : α → ℝ) j
  have hsingle : ∑ j, (Pi.single i 1 : α → ℝ) j = 1 := by simp
  have hw : ∑ j, w j = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsingle]
    ring
  have hhull : ∀ a : α → ℝ, ∑ j, a j = 1 → ∑ j, a j • v j = v i + ∑ j, a j • (v j - v i) :=
    fun a ha ↦ by rw [hexp, ha, one_smul]; abel
  have hmin : ∑ j, w j • v j = v i - U.starProjection (v i) := by
    rw [hhull w hw, ← hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [w, Pi.single_eq_of_ne hj]
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  have hu : ∑ j, w' j • (v j - v i) ∈ U :=
    Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth := U.starProjection_inner_eq_zero (v i) _
    (U.add_mem (U.starProjection_apply_mem (v i)) hu)
  rw [hmin, hhull w' hw', ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    show v i + ∑ j, w' j • (v j - v i) = (v i - U.starProjection (v i)) +
      (U.starProjection (v i) + ∑ j, w' j • (v j - v i)) by abel, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖U.starProjection (v i) + ∑ j, w' j • (v j - v i)‖]

/-- **Known case**: `v̂` is orthogonal to the differences of the vectors, `⟨v̂, v_j⟩ = ‖v̂‖²`. -/
lemma IsLocalWeights.inner_eq (hw : IsLocalWeights v w) (j : α) :
    ⟪∑ l, w l • v l, v j⟫ = ‖∑ l, w l • v l‖ ^ 2 := by
  classical
  set u := ∑ l, w l • v l
  -- the points `(1 - t) v̂ + t v_j` of the affine hull are not closer to `0` than `v̂`
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ⟪u, v j - u⟫ + t ^ 2 * ‖v j - u‖ ^ 2 := fun t ↦ by
    have h := hw.norm_le (fun l ↦ (1 - t) * w l + t * (Pi.single j 1 : α → ℝ) l) (by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.sum_eq_one])
    have heq : ∑ l, ((1 - t) * w l + t * (Pi.single j 1 : α → ℝ) l) • v l = u + t • (v j - u) := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      have : ∑ l, (Pi.single j 1 : α → ℝ) l • v l = v j := by
        rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (by simp)]
        simp
      rw [this, sub_smul, one_smul, smul_sub]
      abel
    rw [heq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    linarith
  have hzero : ⟪u, v j - u⟫ = 0 := by
    set A := ⟪u, v j - u⟫
    set B := ‖v j - u‖ ^ 2
    have hB : 0 ≤ B := sq_nonneg _
    have h := key (-A / (B + 1))
    have hB1 : 0 < B + 1 := by linarith
    have h2 : 2 * (-A / (B + 1)) * A + (-A / (B + 1)) ^ 2 * B =
        -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by field_simp; ring
    rw [h2, le_div_iff₀ (by positivity), zero_mul] at h
    nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hB]
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hzero
  linarith

/-- **Known case**: the weights are unique when the vectors are affinely independent. -/
lemma IsLocalWeights.unique (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w) {w' : α → ℝ}
    (hw' : IsLocalWeights v w') : w = w' := by
  set u := ∑ l, w l • v l
  set u' := ∑ l, w' l • v l
  have hinner : ∀ a : α → ℝ, ∑ l, a l = 1 → ⟪u, ∑ l, a l • v l⟫ = ‖u‖ ^ 2 := fun a ha ↦ by
    simp only [inner_sum, inner_smul_right, u, hw.inner_eq]
    rw [← Finset.sum_mul, ha, one_mul]
  have h1 : ‖u‖ = ‖u'‖ := le_antisymm (hw.norm_le w' hw'.sum_eq_one) (hw'.norm_le w hw.sum_eq_one)
  have h2 : u - u' = 0 := by
    have := norm_sub_sq_real u u'
    rw [hinner w' hw'.sum_eq_one, ← h1] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  refine funext fun j ↦ sub_eq_zero.1 (affineIndependent_iff.1 hv Finset.univ (fun l ↦ w l - w' l)
    ?_ ?_ j (Finset.mem_univ j))
  · rw [Finset.sum_sub_distrib, hw.sum_eq_one, hw'.sum_eq_one, sub_self]
  · simpa only [sub_smul, Finset.sum_sub_distrib] using h2

omit [Fintype α] in
/-- **Known case**: the line `ℝ w` is in the leg of every arm. -/
lemma smul_mem_spiderLeg [DecidableEq α] (v : α → E) (w : α → ℝ) (c : ℝ) (j : α) :
    c • w ∈ spiderLeg v w j :=
  ⟨-c, 0, by simp, fun k ↦ by simp⟩

end Weights

end Incognita.StochasticBandits.LimitGame
