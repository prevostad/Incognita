/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.P007.GravesLai
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # P012, Lemma `lem:bsp-alloc`: the strictly convex allocation

Proofs of the frozen statements of [INC-P012, Lemma `lem:bsp-alloc`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `bsp_allocation_unique` (i), (ii): the feasible set is non-empty, closed and convex, and the
  allocation is the unique minimiser of the strictly convex objective on it;
* `bsp_allocation_cost` (iii): the cost of the allocation at the true means against `C(θ)`.

The divergences to an instance of `Θ_B` are finite, so that the constraints are also inequalities
between real numbers (`mem_feasible_iff`), and the sublevel sets of the objective are bounded by
`mul_sub_le_one_add_objective`. For (iii), the finite-weight formula of `C(θ)` is
[INC-P007, Lemma `lem:gl-reduction`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter Finset
open Incognita.BatchedBandits Incognita.BatchedBandits.BSP
open LMLExplore (klBer)

open scoped ENNReal NNReal Topology

namespace Incognita.P012

section Lemmas

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-! ### Instances of `Θ_B` and their means -/

section Means

variable [Countable α]

/-- The means of an instance of `Θ_B` are in `(0, 1)`. -/
lemma meanVec_mem_Ioo {θ : Kernel α ℝ} (hθ : θ ∈ bernoulliClass α) (b : α) :
    meanVec θ b ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨p, hp, -, rfl⟩ := hθ
  rw [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]
  exact hp b

/-- The divergence between two instances of `Θ_B` at an arm is `kl` of their means. -/
lemma klDiv_eq_klBer_meanVec {θ l : Kernel α ℝ} (hθ : θ ∈ bernoulliClass α)
    (hl : l ∈ bernoulliClass α) (b : α) :
    klDiv (θ b) (l b) = klBer (meanVec θ b) (meanVec l b) := by
  obtain ⟨p, -, -, rfl⟩ := hθ
  obtain ⟨q, -, -, rfl⟩ := hl
  simp only [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
    LMLExplore.klDiv_bernoulliMeasure one_ne_zero]

/-- Two instances of `Θ_B` with the same mean at an arm have the same law there. -/
lemma apply_eq_of_meanVec_eq {θ l : Kernel α ℝ} (hθ : θ ∈ bernoulliClass α)
    (hl : l ∈ bernoulliClass α) {b : α} (h : meanVec l b = meanVec θ b) : l b = θ b := by
  obtain ⟨p, -, -, rfl⟩ := hθ
  obtain ⟨q, -, -, rfl⟩ := hl
  simp only [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit] at h
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
    Subtype.ext h]

end Means

variable [Fintype α]

/-- At the means of `θ ∈ Θ ⊆ Θ_B` and `ρ = 0`, the localised alternatives are the confusing
instances of `θ` [INC-P012, proof of Lemma `lem:bsp-alloc`, Step 3]. -/
lemma localAlternatives_zero_eq_confusing [Nonempty α] {Θ : Set (Kernel α ℝ)}
    (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ} (hθ : θ ∈ Θ) :
    localAlternatives Θ (meanVec θ) (bestArm θ) 0 = confusing Θ θ := by
  refine (confusing_subset_localAlternatives Θ θ).antisymm' ?_
  rintro l ⟨hl, hla, h0⟩
  have h : meanVec l (bestArm θ) = meanVec θ (bestArm θ) :=
    sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  refine ⟨⟨hl, apply_eq_of_meanVec_eq (hΘ hθ) (hΘ hl) h⟩, fun b hb ↦ ?_⟩
  obtain rfl : b = bestArm θ := by
    by_contra hne
    exact (sub_pos.2 (meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hne)).ne'
      (gap_eq_bestArm_sub.symm.trans hb)
  rw [gap_eq_bestArm_sub, sub_pos]
  exact meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hl) hla.symm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- `σ = log(1 + ε/10) / log K > 0`. -/
lemma exponent_pos [Nontrivial α] {ε : ℝ} (hε : 0 < ε) : 0 < exponent (Fintype.card α) ε :=
  div_pos (Real.log_pos (by linarith)) (Real.log_pos (by exact_mod_cast Fintype.one_lt_card))

/-! ### The feasible set -/

variable [DecidableEq α] [Nonempty α] {Θ : Set (Kernel α ℝ)} {v η : α → ℝ} {a : α} {ρ σ : ℝ}

omit [Nonempty α] in
/-- The constraint of an instance of `Θ_B` as a real number. -/
lemma sum_ofReal_mul_klBer (hη : ∀ b, 0 ≤ η b) {l : Kernel α ℝ} (hl : l ∈ bernoulliClass α) :
    ∑ b ∈ univ.erase a, ENNReal.ofReal (η b) * klBer (v b) (meanVec l b) =
      ENNReal.ofReal (∑ b ∈ univ.erase a, η b * (klBer (v b) (meanVec l b)).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hη b) ENNReal.toReal_nonneg]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [ENNReal.ofReal_mul (hη b),
    ENNReal.ofReal_toReal (LMLExplore.klBer_ne_top (meanVec_mem_Ioo hl b))]

/-- The feasible allocations, with constraints between real numbers. -/
lemma mem_feasible_iff (hΘ : Θ ⊆ bernoulliClass α) :
    η ∈ feasible Θ v a ρ ↔ (∀ b, 0 ≤ η b) ∧ η a = 0 ∧ ∀ l ∈ localAlternatives Θ v a ρ,
      1 ≤ ∑ b ∈ univ.erase a, η b * (klBer (v b) (meanVec l b)).toReal := by
  refine and_congr_right fun h0 ↦ and_congr_right fun _ ↦ forall₂_congr fun l hl ↦ ?_
  rw [sum_ofReal_mul_klBer h0 (hΘ hl.1), ENNReal.one_le_ofReal]

/-- [INC-P012, Lemma `lem:bsp-alloc`(i)] The feasible set is closed. -/
lemma isClosed_feasible (hΘ : Θ ⊆ bernoulliClass α) : IsClosed (feasible Θ v a ρ) := by
  have : feasible Θ v a ρ = (⋂ b, {η | 0 ≤ η b}) ∩ ({η | η a = 0} ∩
      ⋂ l ∈ localAlternatives Θ v a ρ,
        {η | 1 ≤ ∑ b ∈ univ.erase a, η b * (klBer (v b) (meanVec l b)).toReal}) := by
    ext η
    simp [mem_feasible_iff hΘ]
  rw [this]
  refine (isClosed_iInter fun b ↦ isClosed_le continuous_const (continuous_apply b)).inter
    ((isClosed_eq (continuous_apply a) continuous_const).inter
      (isClosed_biInter fun l _ ↦ isClosed_le continuous_const ?_))
  fun_prop

/-- [INC-P012, Lemma `lem:bsp-alloc`(i)] The feasible set is convex. -/
lemma convex_feasible (hΘ : Θ ⊆ bernoulliClass α) : Convex ℝ (feasible Θ v a ρ) := by
  intro η hη η' hη' s t hs ht hst
  rw [mem_feasible_iff hΘ] at hη hη' ⊢
  refine ⟨fun b ↦ ?_, by simp [hη.2.1, hη'.2.1], fun l hl ↦ ?_⟩
  · have := hη.1 b
    have := hη'.1 b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib,
      ← mul_sum]
    nlinarith [hη.2.2 l hl, hη'.2.2 l hl]

/-- [INC-P012, Lemma `lem:bsp-alloc`(i)] The feasible set is non-empty: a localised alternative
moves its optimal arm by more than half the gap `Δ`, so that the constant allocation `2 / Δ²` is
feasible, by Pinsker's inequality. -/
lemma feasible_nonempty (hΘ : Θ ⊆ bernoulliClass α) (hv : ∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ b, b ≠ a → Δ ≤ v a - v b) (hρ : ρ < Δ / 2) :
    (feasible Θ v a ρ).Nonempty := by
  refine ⟨fun b ↦ if b = a then 0 else 2 / Δ ^ 2, (mem_feasible_iff hΘ).2
    ⟨fun b ↦ by positivity, by simp, fun l hl ↦ ?_⟩⟩
  have hc := meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hl.1) hl.2.1.symm
  have hla := (abs_le.1 hl.2.2).1
  have hca := hgap _ hl.2.1
  set c := bestArm l
  have hmc := meanVec_mem_Ioo (hΘ hl.1) c
  have hpin := LMLExplore.ofReal_two_mul_sq_le_klBer (Set.Ioo_subset_Icc_self (hv c))
    (Set.Ioo_subset_Icc_self hmc)
  rw [ENNReal.ofReal_le_iff_le_toReal (LMLExplore.klBer_ne_top hmc)] at hpin
  have hk : Δ ^ 2 / 2 ≤ (klBer (v c) (meanVec l c)).toReal := by
    refine le_trans ?_ hpin
    nlinarith
  calc (1 : ℝ) = 2 / Δ ^ 2 * (Δ ^ 2 / 2) := by field_simp
    _ ≤ (if c = a then 0 else 2 / Δ ^ 2) * (klBer (v c) (meanVec l c)).toReal := by
        rw [ite_eq_right hl.2.1]
        gcongr
    _ ≤ _ := single_le_sum (f := fun b ↦ (if b = a then 0 else 2 / Δ ^ 2) *
        (klBer (v b) (meanVec l b)).toReal) (fun b _ ↦ by positivity)
        (mem_erase.2 ⟨hl.2.1, mem_univ c⟩)

/-! ### The objective -/

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] in
/-- The objective is jointly continuous in the means and the allocation. -/
lemma continuous_objective (hσ : 0 < σ) (a : α) :
    Continuous fun z : (α → ℝ) × (α → ℝ) ↦ objective σ z.1 a z.2 := by
  unfold objective
  refine continuous_finsetSum _ fun b _ ↦ Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ?_
  linarith

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] in
/-- **The sublevel sets of the objective are bounded** [INC-P012, proof of Lemma `lem:bsp-alloc`,
Step 2]: `η_b (ϑ_a - ϑ_b) ≤ 1 + F_σ(η; ϑ, a)`. -/
lemma mul_sub_le_one_add_objective (hσ : 0 < σ) (hη : ∀ b, 0 ≤ η b)
    (hv : ∀ b, b ≠ a → v b < v a) {b : α} (hb : b ≠ a) :
    η b * (v a - v b) ≤ 1 + objective σ v a η := by
  have h0 (c : α) (hc : c ∈ univ.erase a) : 0 ≤ η c * (v a - v c) :=
    mul_nonneg (hη c) (sub_nonneg.2 (hv c (ne_of_mem_erase hc)).le)
  have hb' : b ∈ univ.erase a := mem_erase.2 ⟨hb, mem_univ b⟩
  have h1 : (η b * (v a - v b)) ^ (1 + σ) ≤ objective σ v a η :=
    single_le_sum (f := fun c ↦ (η c * (v a - v c)) ^ (1 + σ))
      (fun c hc ↦ Real.rpow_nonneg (h0 c hc) _) hb'
  rcases le_total (η b * (v a - v b)) 1 with h | h
  · linarith [Real.rpow_nonneg (h0 b hb') (1 + σ)]
  · linarith [Real.self_le_rpow_of_one_le h (by linarith : 1 ≤ 1 + σ)]

/-- [INC-P012, proof of Lemma `lem:bsp-alloc`, Step 2] The objective is strictly convex on the
feasible set. -/
lemma strictConvexOn_objective (hΘ : Θ ⊆ bernoulliClass α) (hσ : 0 < σ)
    (hv : ∀ b, b ≠ a → v b < v a) : StrictConvexOn ℝ (feasible Θ v a ρ) (objective σ v a) := by
  refine ⟨convex_feasible hΘ, fun η hη η' hη' hne s t hs ht hst ↦ ?_⟩
  have hconv := strictConvexOn_rpow (by linarith : 1 < 1 + σ)
  have h0 (c : α) (hc : c ∈ univ.erase a) : 0 < v a - v c := sub_pos.2 (hv c (ne_of_mem_erase hc))
  have hlin (c : α) : (s • η + t • η') c * (v a - v c) =
      s • (η c * (v a - v c)) + t • (η' c * (v a - v c)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
  have hba : b ≠ a := fun h ↦ hb (by rw [h, hη.2.1, hη'.2.1])
  have hb' : b ∈ univ.erase a := mem_erase.2 ⟨hba, mem_univ b⟩
  simp only [objective, hlin, smul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun c hc ↦ hconv.convexOn.2 (mul_nonneg (hη.1 c) (h0 c hc).le)
    (mul_nonneg (hη'.1 c) (h0 c hc).le) hs.le ht.le hst) ⟨b, hb', hconv.2
      (mul_nonneg (hη.1 b) (h0 b hb').le) (mul_nonneg (hη'.1 b) (h0 b hb').le)
      (fun h ↦ hb (mul_right_cancel₀ (h0 b hb').ne' h)) hs ht hst⟩

/-- [INC-P012, proof of Lemma `lem:bsp-alloc`, Step 2] The objective attains its minimum on a
non-empty feasible set. -/
lemma exists_isMinOn_objective (hΘ : Θ ⊆ bernoulliClass α) (hσ : 0 < σ)
    (hv : ∀ b, b ≠ a → v b < v a) (hne : (feasible Θ v a ρ).Nonempty) :
    ∃ η ∈ feasible Θ v a ρ, IsMinOn (objective σ v a) (feasible Θ v a ρ) η := by
  obtain ⟨η₀, hη₀⟩ := hne
  set M := objective σ v a η₀
  have hcont : Continuous (objective σ v a) :=
    (continuous_objective hσ a).comp (Continuous.prodMk_right v)
  -- a feasible allocation of value at most `M` is in a box
  have hbox {η : α → ℝ} (hη : η ∈ feasible Θ v a ρ) (hM : objective σ v a η ≤ M) :
      η ∈ Set.Icc 0 fun b ↦ (1 + M) / (v a - v b) := by
    refine ⟨hη.1, fun b ↦ ?_⟩
    rcases eq_or_ne b a with rfl | hb
    · simp [hη.2.1]
    · rw [le_div_iff₀ (sub_pos.2 (hv b hb))]
      linarith [mul_sub_le_one_add_objective hσ hη.1 hv hb]
  obtain ⟨η, hη, hmin⟩ := (isCompact_Icc.inter_left (isClosed_feasible hΘ)).exists_isMinOn
    ⟨η₀, hη₀, hbox hη₀ le_rfl⟩ hcont.continuousOn
  refine ⟨η, hη.1, fun η' hη' ↦ ?_⟩
  rcases le_total (objective σ v a η') M with h | h
  · exact hmin ⟨hη', hbox hη' h⟩
  · exact (hmin ⟨hη₀, hbox hη₀ le_rfl⟩ : _ ≤ M).trans h

/-- The allocation is a feasible minimiser, and the only one [INC-P012, Lemma
`lem:bsp-alloc`(ii)]. -/
lemma allocation_spec (hΘ : Θ ⊆ bernoulliClass α) (hσ : 0 < σ)
    (hv : ∀ b, b ≠ a → v b < v a) (hne : (feasible Θ v a ρ).Nonempty) :
    allocation Θ σ v a ρ ∈ feasible Θ v a ρ ∧
      IsMinOn (objective σ v a) (feasible Θ v a ρ) (allocation Θ σ v a ρ) ∧
      ∀ η ∈ feasible Θ v a ρ, IsMinOn (objective σ v a) (feasible Θ v a ρ) η →
        η = allocation Θ σ v a ρ := by
  have h := exists_isMinOn_objective hΘ hσ hv hne
  have hspec : allocation Θ σ v a ρ ∈ feasible Θ v a ρ ∧
      IsMinOn (objective σ v a) (feasible Θ v a ρ) (allocation Θ σ v a ρ) := by
    rw [allocation, dite_eq_left h]
    exact h.choose_spec
  exact ⟨hspec.1, hspec.2, fun η hη hmin ↦
    (strictConvexOn_objective hΘ hσ hv).eq_of_isMinOn hmin hspec.2 hη hspec.1⟩

/-- Without localised alternative, the allocation is `0` [INC-P012, Lemma `lem:bsp-alloc`(ii)]. -/
lemma allocation_eq_zero (hΘ : Θ ⊆ bernoulliClass α) (hσ : 0 < σ)
    (hv : ∀ b, b ≠ a → v b < v a) (h : localAlternatives Θ v a ρ = ∅) :
    allocation Θ σ v a ρ = 0 := by
  have h0 := zero_mem_feasible h
  refine ((allocation_spec hΘ hσ hv ⟨0, h0⟩).2.2 0 h0 fun η hη ↦ ?_).symm
  have hz : objective σ v a 0 = 0 := by
    simp [objective, Real.zero_rpow (by linarith : 1 + σ ≠ 0)]
  rw [Set.mem_ofPred_eq, hz]
  exact sum_nonneg fun b hb ↦ Real.rpow_nonneg
    (mul_nonneg (hη.1 b) (sub_nonneg.2 (hv b (ne_of_mem_erase hb)).le)) _

/-! ### The cost at the true means -/

/-- **`C(θ)` from the feasible set** [INC-P012, proof of Lemma `lem:bsp-alloc`, Step 3]: for
`θ ∈ Θ ⊆ Θ_B`, `C(θ)` is the infimum of `∑_{b ≠ a} η_b Δ_b(θ)` over `𝓕(μ(θ), a⋆(θ), 0)`. The finite
weights and the arm `a⋆(θ)` are [INC-P007, Lemma `lem:gl-reduction`]. -/
lemma structuredConstant_eq_iInf_feasible [Nontrivial α] (hΘ : Θ ⊆ bernoulliClass α)
    {θ : Kernel α ℝ} (hθ : θ ∈ Θ) :
    structuredConstant Θ θ = ⨅ η ∈ feasible Θ (meanVec θ) (bestArm θ) 0,
      ENNReal.ofReal (∑ b ∈ univ.erase (bestArm θ), η b * gap θ b) := by
  have hprob {l : Kernel α ℝ} (hl : l ∈ bernoulliClass α) (b : α) :
      IsProbabilityMeasure (l b) ∧ Integrable id (l b) := by
    obtain ⟨p, -, -, rfl⟩ := hl
    exact ⟨inferInstance, LMLExplore.Bandits.integrable_id_bernoulliBandit p b⟩
  have hgap (b : α) (hb : b ≠ bestArm θ) : 0 < gap θ b := by
    rw [gap_eq_bestArm_sub, sub_pos]
    exact meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  have hcost {w : α → ℝ} (hw : ∀ b, 0 ≤ w b) :
      ENNReal.ofReal (∑ b ∈ univ.erase (bestArm θ), w b * gap θ b) =
        ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (w b) * ENNReal.ofReal (gap θ b) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hw b) gap_nonneg]
    exact sum_congr rfl fun b _ ↦ ENNReal.ofReal_mul (hw b)
  rw [structuredConstant, P007.gravesLai_reduction (E := sameOptLaw Θ θ)
    (fun l hl ↦ hprob (hΘ hl.1)) (hprob (hΘ hθ)) hgap]
  refine le_antisymm (le_iInf₂ fun η hη ↦ ?_) (le_iInf₂ fun w hw ↦ ?_)
  · rw [hcost hη.1]
    refine iInf₂_le (fun b ↦ (η b).toNNReal) fun l hl _ ↦ ?_
    refine (hη.2.2 l (confusing_subset_localAlternatives Θ θ hl)).trans_eq
      (sum_congr rfl fun b _ ↦ ?_)
    rw [klDiv_eq_klBer_meanVec (hΘ hθ) (hΘ hl.1.1), ENNReal.ofReal]
  · have hw0 (b : α) : (0 : ℝ) ≤ if b = bestArm θ then 0 else (w b : ℝ) := by positivity
    have hwb {b : α} (hb : b ∈ univ.erase (bestArm θ)) :
        ENNReal.ofReal (if b = bestArm θ then 0 else (w b : ℝ)) = w b := by
      rw [ite_eq_right (ne_of_mem_erase hb), ENNReal.ofReal_coe_nnreal]
    have hmem : (fun b ↦ if b = bestArm θ then 0 else (w b : ℝ)) ∈
        feasible Θ (meanVec θ) (bestArm θ) 0 := by
      refine ⟨hw0, by simp, fun l hl ↦ ?_⟩
      rw [localAlternatives_zero_eq_confusing hΘ hθ] at hl
      refine (hw l hl hl.1.2).trans_eq (sum_congr rfl fun b hb ↦ ?_)
      rw [hwb hb, klDiv_eq_klBer_meanVec (hΘ hθ) (hΘ hl.1.1)]
    refine (iInf₂_le _ hmem).trans_eq ?_
    rw [hcost hw0]
    exact sum_congr rfl fun b hb ↦ by rw [hwb hb]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] in
/-- **The linear cost of a minimiser of the objective** [INC-P012, proof of Lemma `lem:bsp-alloc`,
Step 4]: if `F_σ(η) ≤ F_σ(η')`, then `∑_{b ≠ a} η_b Δ_b ≤ K^{σ/(1+σ)} ∑_{b ≠ a} η'_b Δ_b`, by
Hölder's inequality. -/
lemma sum_le_of_objective_le {η' : α → ℝ} (hσ : 0 < σ) (hη : ∀ b, 0 ≤ η b) (hη' : ∀ b, 0 ≤ η' b)
    (hv : ∀ b, b ≠ a → v b < v a) (h : objective σ v a η ≤ objective σ v a η') :
    ∑ b ∈ univ.erase a, η b * (v a - v b) ≤
      (Fintype.card α : ℝ) ^ (σ / (1 + σ)) * ∑ b ∈ univ.erase a, η' b * (v a - v b) := by
  have h1 : 0 < 1 + σ := by linarith
  have h0 {w : α → ℝ} (hw : ∀ b, 0 ≤ w b) (b : α) (hb : b ∈ univ.erase a) :
      0 ≤ w b * (v a - v b) :=
    mul_nonneg (hw b) (sub_nonneg.2 (hv b (ne_of_mem_erase hb)).le)
  have hK : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hS := sum_nonneg (h0 hη')
  refine (Real.rpow_le_rpow_iff (sum_nonneg (h0 hη)) (by positivity) h1).1 ?_
  calc (∑ b ∈ univ.erase a, η b * (v a - v b)) ^ (1 + σ)
      ≤ (#(univ.erase a) : ℝ) ^ (1 + σ - 1) * objective σ v a η :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ (by linarith) (h0 hη)
    _ ≤ (Fintype.card α : ℝ) ^ σ * objective σ v a η' := by
        rw [add_sub_cancel_left]
        gcongr
        · exact sum_nonneg fun b hb ↦ Real.rpow_nonneg (h0 hη b hb) _
        · exact card_le_univ _
    _ ≤ (Fintype.card α : ℝ) ^ σ * (∑ b ∈ univ.erase a, η' b * (v a - v b)) ^ (1 + σ) := by
        gcongr
        exact Real.sum_rpow_le_rpow_sum _ (h0 hη') (by linarith)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) hS, ← Real.rpow_mul hK, div_mul_cancel₀ _ h1.ne']

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The smallest gap of a vector with a unique maximiser is positive. -/
lemma iInf_sub_pos [Finite α] [Nontrivial α] (hv : ∀ b, b ≠ a → v b < v a) :
    0 < ⨅ b : {b // b ≠ a}, (v a - v b) := by
  have : Nonempty {b // b ≠ a} := nonempty_subtype.2 (exists_ne a)
  exact Finite.lt_ciInf_iff.2 fun b ↦ sub_pos.2 (hv b b.property)

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The smallest gap is at most every gap. -/
lemma iInf_sub_le [Finite α] {b : α} (hb : b ≠ a) :
    ⨅ b : {b // b ≠ a}, (v a - v b) ≤ v a - v b :=
  ciInf_le (Set.finite_range fun b : {b // b ≠ a} ↦ v a - v b).bddBelow ⟨b, hb⟩

/-- At the means of an instance of `Θ_B` and `ρ = 0`, the feasible set is non-empty. -/
lemma feasible_meanVec_nonempty [Nontrivial α] (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ}
    (hθ : θ ∈ Θ) : (feasible Θ (meanVec θ) (bestArm θ) 0).Nonempty := by
  have hpos := iInf_sub_pos (v := meanVec θ) (a := bestArm θ) fun b hb ↦
    meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  exact feasible_nonempty hΘ (meanVec_mem_Ioo (hΘ hθ)) hpos (fun b hb ↦ iInf_sub_le hb)
    (half_pos hpos)

end Lemmas

/-! ### The frozen statements -/

/-- [INC-P012, Lemma `lem:bsp-alloc`(i), (ii)] Let `Θ ⊆ Θ_B`, `σ = log(1 + ε/10) / log K`, `a` an
arm, `ϑ ∈ (0, 1)^α` with `Δ_ϑ = min_{b ≠ a} (ϑ_a - ϑ_b) > 0`, and `ρ ∈ [0, Δ_ϑ / 2)`. Then
`𝓕(ϑ, a, ρ)` is a non-empty closed convex set, on which `F_σ(·; ϑ, a)` attains its minimum at the
unique point `η_σ(ϑ, a, ρ)`, which is `0` when `Λ_ρ(ϑ, a)` is empty. -/
theorem bsp_allocation_unique {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    (a : α) {v : α → ℝ} (hv : ∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) {Δ : ℝ}
    (hΔ : Δ = ⨅ b : {b // b ≠ a}, (v a - v b)) (hΔ0 : 0 < Δ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) (Δ / 2)) :
    ((Incognita.BatchedBandits.BSP.feasible Θ v a ρ).Nonempty ∧
        IsClosed (Incognita.BatchedBandits.BSP.feasible Θ v a ρ) ∧
        Convex ℝ (Incognita.BatchedBandits.BSP.feasible Θ v a ρ)) ∧
      (Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ ∈
          Incognita.BatchedBandits.BSP.feasible Θ v a ρ ∧
        IsMinOn (Incognita.BatchedBandits.BSP.objective σ v a)
          (Incognita.BatchedBandits.BSP.feasible Θ v a ρ)
          (Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ) ∧
        ∀ η ∈ Incognita.BatchedBandits.BSP.feasible Θ v a ρ,
          IsMinOn (Incognita.BatchedBandits.BSP.objective σ v a)
            (Incognita.BatchedBandits.BSP.feasible Θ v a ρ) η →
          η = Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ) ∧
      (Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ = ∅ →
        Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ = 0) := by
  have hgap (b : α) (hb : b ≠ a) : Δ ≤ v a - v b := hΔ ▸ iInf_sub_le hb
  have hlt (b : α) (hb : b ≠ a) : v b < v a := by linarith [hgap b hb]
  have hσ0 : 0 < σ := hσ ▸ exponent_pos hε.1
  have hne := feasible_nonempty hΘ hv hΔ0 hgap hρ.2
  exact ⟨⟨hne, isClosed_feasible hΘ, convex_feasible hΘ⟩, allocation_spec hΘ hσ0 hlt hne,
    allocation_eq_zero hΘ hσ0 hlt⟩

/-- [INC-P012, Lemma `lem:bsp-alloc`(iii)] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)` and
`σ = log(1 + ε/10) / log K`. For `θ ∈ Θ`, `a = a⋆(θ)` and `η⋆ = η_σ(μ(θ), a, 0)`: `C(θ) < ∞`;
`C(θ) > 0` if `Λ(θ) ≠ ∅`; `∑_{b ≠ a} η⋆_b Δ_b(θ) ≤ K^{σ/(1+σ)} C(θ)`; and
`∑_{b ≠ a} η⋆_b Δ_b(θ) < (1 + ε/10) C(θ)` if `Λ(θ) ≠ ∅`. The positivity of `C(θ)` is read on the
cost bound: `C(θ) = 0` would give `η⋆ = 0`, which is not feasible. -/
theorem bsp_allocation_cost {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ σ (Incognita.BatchedBandits.meanVec θ)
      (Bandits.bestArm θ) 0) :
    Incognita.BatchedBandits.structuredConstant Θ θ < ⊤ ∧
      ((Incognita.BatchedBandits.confusing Θ θ).Nonempty →
        0 < Incognita.BatchedBandits.structuredConstant Θ θ) ∧
      ENNReal.ofReal (∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), η b * Bandits.gap θ b) ≤
        ENNReal.ofReal ((Fintype.card α : ℝ) ^ (σ / (1 + σ))) *
          Incognita.BatchedBandits.structuredConstant Θ θ ∧
      ((Incognita.BatchedBandits.confusing Θ θ).Nonempty →
        ENNReal.ofReal (∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), η b * Bandits.gap θ b) <
          ENNReal.ofReal (1 + ε / 10) * Incognita.BatchedBandits.structuredConstant Θ θ) := by
  have hσ0 : 0 < σ := hσ ▸ exponent_pos hε.1
  have hlt (b : α) (hb : b ≠ bestArm θ) : meanVec θ b < meanVec θ (bestArm θ) :=
    meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  have hne := feasible_meanVec_nonempty hΘ hθ
  obtain ⟨hmem, hmin, -⟩ := allocation_spec hΘ hσ0 hlt hne
  rw [← hη] at hmem hmin
  have hC := structuredConstant_eq_iInf_feasible hΘ hθ
  have hfin : structuredConstant Θ θ < ⊤ := by
    obtain ⟨η', hη'⟩ := hne
    rw [hC]
    exact (iInf₂_le η' hη').trans_lt ENNReal.ofReal_lt_top
  have hK : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  have hc : 0 < (Fintype.card α : ℝ) ^ (σ / (1 + σ)) := Real.rpow_pos_of_pos (by linarith) _
  have hcost : ENNReal.ofReal (∑ b ∈ univ.erase (bestArm θ), η b * gap θ b) ≤
      ENNReal.ofReal ((Fintype.card α : ℝ) ^ (σ / (1 + σ))) * structuredConstant Θ θ := by
    simp only [hC, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun η' hη' ↦ ?_
    rw [← ENNReal.ofReal_mul hc.le]
    simp only [gap_eq_bestArm_sub]
    exact ENNReal.ofReal_le_ofReal (sum_le_of_objective_le hσ0 hmem.1 hη'.1 hlt (hmin hη'))
  have hpos (hΛ : (confusing Θ θ).Nonempty) : 0 < structuredConstant Θ θ := by
    rw [← localAlternatives_zero_eq_confusing hΘ hθ] at hΛ
    refine pos_iff_ne_zero.2 fun h0 ↦ zero_notMem_feasible hΛ ?_
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hcost
    have h1 (b : α) (_ : b ∈ univ.erase (bestArm θ)) : 0 ≤ η b * gap θ b :=
      mul_nonneg (hmem.1 b) gap_nonneg
    have h2 := (sum_eq_zero_iff_of_nonneg h1).1 (hcost.antisymm (sum_nonneg h1))
    have hη0 : η = 0 := funext fun b ↦ by
      rcases eq_or_ne b (bestArm θ) with rfl | hb
      · exact hmem.2.1
      · refine (mul_eq_zero.1 (h2 b (mem_erase.2 ⟨hb, mem_univ b⟩))).resolve_right ?_
        rw [gap_eq_bestArm_sub]
        exact (sub_pos.2 (hlt b hb)).ne'
    exact hη0 ▸ hmem
  refine ⟨hfin, hpos, hcost, fun hΛ ↦ hcost.trans_lt ?_⟩
  refine ENNReal.mul_lt_mul_left (hpos hΛ).ne' hfin.ne
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hε.1])).2 ?_)
  calc (Fintype.card α : ℝ) ^ (σ / (1 + σ)) < (Fintype.card α : ℝ) ^ σ :=
        Real.rpow_lt_rpow_of_exponent_lt hK (div_lt_self hσ0 (by linarith))
    _ = 1 + ε / 10 := by
        rw [hσ, exponent, Real.rpow_def_of_pos (by linarith),
          mul_div_cancel₀ _ (Real.log_pos hK).ne', Real.exp_log (by linarith [hε.1])]

end Incognita.P012
