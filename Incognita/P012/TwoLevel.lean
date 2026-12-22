/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.GravesLai
public import Incognita.P012.Boundary
public import Incognita.P012.Lower

/-! # P012, Lemma `lem:twolevel`(i)–(iii): the two-level constant

Proofs of the frozen statements of [INC-P012, Lemma `lem:twolevel`(i)–(iii)], each with exactly the
type of `Incognita.Statements.P012.<name>`:

* `twoLevelConstant_bounds` (i): `max(x C(θ), x² C_∂(θ)) ≤ C_x(θ) ≤ x² C(θ)`;
* `twoLevelConstant_eq_of_boundary_empty` (ii): `C_x(θ) = x C(θ)` when `∂Λ(θ)` is empty, in
  particular when `Θ` is finite;
* `twoLevelConstant_eq_of_boundary_eq` (iii): `C_x(θ) = x² C(θ)` when `C_∂(θ) = C(θ)`, and
  `C_1(θ) = C(θ)`.

As in the paper, everything follows by scaling the weights, and from the fact that a finite weight
that satisfies the constraints of the confusing instances satisfies those of the alternatives at the
boundary (`le_sum_mul_klDiv_of_mem_boundaryAlternatives`). The weights of `C(θ)` are in `[0, ∞]` and
those of `C_x(θ)` are finite: `Incognita.P007.gravesLai_reduction` is the finite-weight formula of
`C(θ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

section Lemmas

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] {Θ : Set (Kernel α ℝ)}
  {θ : Kernel α ℝ}

/-- **From the confusing instances to the boundary** [INC-P012, proof of Lemma `lem:twolevel`(i)]:
if a finite weight `η` has `∑_b η_b KL(θ_b, λ_b) ≥ c` for every confusing instance `λ`, then
`∑_b η_b KL(θ_b, λ⁰_b) ≥ c` for every alternative at the boundary `λ⁰`, through the confusing
instance `λ⁺` of Definition `def:boundary`(b) and `δ → 0`. -/
lemma le_sum_mul_klDiv_of_mem_boundaryAlternatives (hΘ : IsStructuredClass Θ)
    (hθ : θ ∈ Θ) {η : α → ℝ≥0} {c : ℝ≥0∞}
    (h : ∀ l ∈ confusing Θ θ, c ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l b)) {l0 : Kernel α ℝ}
    (hl0 : l0 ∈ boundaryAlternatives Θ θ) :
    c ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) := by
  obtain ⟨-, -, -, hδ⟩ := hl0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set T : ℝ≥0 := ∑ b, η b with hT
  have hδpos : 0 < ε / (T + 1) := by positivity
  obtain ⟨_, -, lp, hlp, -, hlpa, -, hlpne, hρ⟩ := hδ (ε / (T + 1) : ℝ≥0) hδpos
  calc c ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (lp b) :=
        h lp (mem_confusing_of hΘ hθ hlp hlpa hlpne)
    _ ≤ ∑ b, (η b : ℝ≥0∞) * (klDiv (θ b) (l0 b) + (ε / (T + 1) : ℝ≥0)) :=
        Finset.sum_le_sum fun b _ ↦ by
          gcongr
          simpa only [ENNReal.ofReal_coe_nnreal] using (hρ lp (by simp) b).2
    _ = ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) + (T * (ε / (T + 1)) : ℝ≥0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [ENNReal.coe_mul, hT, ENNReal.ofNNReal_finsetSum]
    _ ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) + ε := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
        gcongr
        exact le_self_add

/-- **The upper bounds of `C_x(θ)`** [INC-P012, Lemma `lem:twolevel`(i), (ii)]: `C_x(θ) ≤ y C(θ)`
for every `y > 0` with `y ≥ x`, and with `y ≥ x²` if `∂Λ(θ)` is not empty, by the weight `y η` for
a finite weight `η` of `C(θ)` (`Incognita.P007.gravesLai_reduction`). -/
lemma twoLevelConstant_le_mul {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α]
    {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ} (hΘ : IsStructuredClass Θ) (hθ : θ ∈ Θ) {x y : ℝ}
    (hy : 0 < y) (hxy : x ≤ y) (hxy2 : (boundaryAlternatives Θ θ).Nonempty → x ^ 2 ≤ y) :
    twoLevelConstant Θ x θ ≤ ENNReal.ofReal y * structuredConstant Θ θ := by
  classical
  have hy0 : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.2 hy).ne'
  obtain ⟨a, ha⟩ := hΘ.2 θ hθ
  have hab : bestArm θ = a := bestArm_eq_of_forall_gap_pos ha
  rw [structuredConstant, Incognita.P007.gravesLai_reduction (E := sameOptLaw Θ θ) (ν := θ)
    (fun l hl b ↦ ⟨((hΘ.1 hl.1).1 b).1, integrable_id_of_mem_unitLaws ((hΘ.1 hl.1).1 b)⟩)
    (fun b ↦ ⟨((hΘ.1 hθ).1 b).1, integrable_id_of_mem_unitLaws ((hΘ.1 hθ).1 b)⟩) ha,
    ← ENNReal.div_le_iff' hy0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun η hη' ↦ ?_
  have hη : ∀ l ∈ confusing Θ θ, 1 ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l b) := fun l hl ↦
    (hη' l hl (hab ▸ hl.1.2)).trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  rw [Finset.sum_erase _ (by simp [Incognita.StochasticBandits.gap_eq_zero_of_unique ha]),
    ENNReal.div_le_iff' hy0 ENNReal.ofReal_ne_top]
  have hscale : ∀ f : α → ℝ≥0∞, ∑ b, ((y.toNNReal * η b : ℝ≥0) : ℝ≥0∞) * f b =
      ENNReal.ofReal y * ∑ b, (η b : ℝ≥0∞) * f b := fun f ↦ by
    simp_rw [ENNReal.coe_mul, mul_assoc, ← Finset.mul_sum]
    rfl
  refine (iInf₂_le (fun b ↦ y.toNNReal * η b) ⟨fun l hl ↦ ?_, fun l0 hl0 ↦ ?_⟩).trans_eq (hscale _)
  · rw [hscale]
    exact (ENNReal.ofReal_le_ofReal hxy).trans (le_mul_of_one_le_right' (hη l hl))
  · rw [hscale]
    exact (ENNReal.ofReal_le_ofReal (hxy2 ⟨l0, hl0⟩)).trans (le_mul_of_one_le_right'
      (le_sum_mul_klDiv_of_mem_boundaryAlternatives hΘ hθ hη hl0))

/-- **The first lower bound of `C_x(θ)`** [INC-P012, Lemma `lem:twolevel`(i)]: `x C(θ) ≤ C_x(θ)`, by
the weight `η / x`. -/
lemma mul_structuredConstant_le_twoLevelConstant (x : ℝ) :
    ENNReal.ofReal x * structuredConstant Θ θ ≤ twoLevelConstant Θ x θ :=
  le_iInf₂ fun _ hη ↦ mul_structuredConstant_le_sum ENNReal.ofReal_ne_top hη.1

/-- **The second lower bound of `C_x(θ)`** [INC-P012, Lemma `lem:twolevel`(i)]:
`x² C_∂(θ) ≤ C_x(θ)`, by the weight `η / x²`. -/
lemma mul_boundaryConstant_le_twoLevelConstant {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (x ^ 2) * boundaryConstant Θ θ ≤ twoLevelConstant Θ x θ := by
  refine le_iInf₂ fun η hη ↦ ?_
  have hc : (x ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hc' : ENNReal.ofReal (x ^ 2) ≠ 0 := ENNReal.coe_ne_zero.2 hc
  have hscale : ∀ f : α → ℝ≥0∞, ∑ b, (((x ^ 2).toNNReal⁻¹ * η b : ℝ≥0) : ℝ≥0∞) * f b =
      (∑ b, (η b : ℝ≥0∞) * f b) / ENNReal.ofReal (x ^ 2) := fun f ↦ by
    simp_rw [ENNReal.coe_mul, mul_assoc, ← Finset.mul_sum]
    rw [ENNReal.coe_inv hc, mul_comm, div_eq_mul_inv]
    rfl
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc') (.inl ENNReal.ofReal_ne_top), ← hscale]
  refine iInf₂_le (fun b ↦ (x ^ 2).toNNReal⁻¹ * η b) fun l0 hl0 ↦ ?_
  rw [hscale, ENNReal.le_div_iff_mul_le (.inl hc') (.inl ENNReal.ofReal_ne_top), one_mul]
  exact hη.2 l0 hl0

end Lemmas

/-- [INC-P012, Lemma `lem:twolevel`(i)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. Then `max(x C(θ), x² C_∂(θ)) ≤ C_x(θ) ≤ x² C(θ)`. -/
theorem twoLevelConstant_bounds {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x) :
    max (ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ)
        (ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ) ≤
        Incognita.BatchedBandits.twoLevelConstant Θ x θ ∧
      Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ :=
  ⟨max_le (mul_structuredConstant_le_twoLevelConstant x)
      (mul_boundaryConstant_le_twoLevelConstant (by linarith)),
    twoLevelConstant_le_mul hΘ hθ (by positivity) (by nlinarith) fun _ ↦ le_rfl⟩

/-- [INC-P012, Lemma `lem:twolevel`(ii)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. If `∂Λ(θ)` is empty, in particular if `Θ` is finite, then `C_x(θ) = x C(θ)`. -/
theorem twoLevelConstant_eq_of_boundary_empty {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x)
    (hempty : Incognita.BatchedBandits.boundaryAlternatives Θ θ = ∅ ∨ Θ.Finite) :
    Incognita.BatchedBandits.twoLevelConstant Θ x θ =
      ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ := by
  have hBd : boundaryAlternatives Θ θ = ∅ :=
    hempty.elim id fun hfin ↦ (boundary_of_finite hΘ hfin hθ).1
  refine le_antisymm (twoLevelConstant_le_mul hΘ hθ (by linarith) le_rfl fun h ↦ ?_)
    (mul_structuredConstant_le_twoLevelConstant x)
  exact absurd hBd h.ne_empty

/-- [INC-P012, Lemma `lem:twolevel`(iii)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. If `C_∂(θ) = C(θ)`, then `C_x(θ) = x² C(θ)`; and `C_1(θ) = C(θ)`. -/
theorem twoLevelConstant_eq_of_boundary_eq {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x) :
    (Incognita.BatchedBandits.boundaryConstant Θ θ =
        Incognita.BatchedBandits.structuredConstant Θ θ →
      Incognita.BatchedBandits.twoLevelConstant Θ x θ =
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ) ∧
    Incognita.BatchedBandits.twoLevelConstant Θ 1 θ =
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := twoLevelConstant_bounds hΘ hθ hx
    exact le_antisymm hu (h ▸ (le_max_right _ _).trans hl)
  · obtain ⟨hl, hu⟩ := twoLevelConstant_bounds hΘ hθ le_rfl
    exact le_antisymm (by simpa using hu) (by simpa using (le_max_left _ _).trans hl)

end Incognita.P012
