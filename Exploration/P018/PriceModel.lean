/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.NoUniformLearner
public import Incognita.P018.PurchaseSet
public import Incognita.P018.ShiftValue
public import Incognita.TransferBandits.StructuredExamples
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-! # P018, `thm:price`(ii): the model

The purchases that suffice at one horizon are given by finitely many linear constraints. For any
finite family of constraints, a finite Bernoulli model with one source has one alternative per
constraint, with prescribed divergences. The value at its parameter `none` is then a linear
programme in the purchases.

## Main statements

* `exists_finset_mem_purchaseSet_iff`: the constraints (Step 3 of the paper).
* `exists_klBer_half_eq`: the Bernoulli laws at a prescribed divergence of `Ber(1/2)`.
* `exists_bernoulliSourceModel`: the model (Step 4 of the paper).
* `value_none_le`, `le_value_none`: the value as a linear programme.

Draft (not reviewed, namespace `Incognita.Exploration.P018`), complete and without `sorry`. It waits
for the pull request of `price_lower`, which moves it to `Incognita/P018/`.
-/

@[expose] public section

open MeasureTheory Bandits Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P018

open Incognita.P018

section Constraints

variable {m d : ℕ} {p : Fin m → Fin d → ℝ}

/-- What suffices at the horizon `i` costs at least as much as `p_i`. -/
lemma sum_le_sum_of_mem_purchaseSet (hp : Monotone fun i ↦ ∑ k, p i k) {i : Fin m}
    {x : Fin d → ℝ} (hx : x ∈ purchaseSet p i) : ∑ k, p i k ≤ ∑ k, x k := by
  refine purchaseSet_subset (S := {x | ∑ k, p i k ≤ ∑ k, x k}) ?_ ?_ (fun j hij ↦ hp hij) hx
  · exact convex_halfSpace_ge (f := fun x : Fin d → ℝ ↦ ∑ k, x k)
      ⟨fun x y ↦ by simp [Finset.sum_add_distrib], fun c x ↦ by simp [Finset.mul_sum]⟩ _
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_ofPred, Pi.add_apply, Finset.sum_add_distrib] at ha ⊢
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ (Set.mem_Ici.1 hb) k]

/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 3] The set `P_i` is given by finitely many
constraints `∑_k a_k x_k ≥ 1` with `a ≥ 0`: the cone of the `(t x, t)`, `x ∈ P_i`, is finitely
generated, so it is an intersection of finitely many half-spaces. -/
lemma exists_finset_mem_purchaseSet_iff (h0 : 0 ≤ p) (i : Fin m) :
    ∃ N : Finset (Fin d → ℝ), (∀ a ∈ N, 0 ≤ a) ∧
      ∀ x, x ∈ purchaseSet p i ↔ 0 ≤ x ∧ ∀ a ∈ N, 1 ≤ ∑ k, a k * x k := by
  classical
  let g : Set.Ici i ⊕ Fin d → (Fin d → ℝ) × ℝ :=
    Sum.elim (fun j ↦ (p j, 1)) fun k ↦ (Pi.single k 1, 0)
  obtain ⟨F, hF⟩ := (Submodule.fg_span (R := ℝ≥0) (Set.finite_range g)).cone_dualFG
  have hmem (y : (Fin d → ℝ) × ℝ) : y ∈ Submodule.span ℝ≥0 (Set.range g) ↔ ∀ f ∈ F, 0 ≤ f y := by
    rw [← hF]
    exact Iff.rfl
  have hgen (f) (hf : f ∈ F) (j) : 0 ≤ f (g j) :=
    (hmem _).1 (Submodule.subset_span ⟨j, rfl⟩) f hf
  have hf (f : Module.Dual ℝ ((Fin d → ℝ) × ℝ)) (x : Fin d → ℝ) :
      f (x, 1) = ∑ k, f (Pi.single k 1, 0) * x k + f (0, 1) := by
    have h : (x, (1 : ℝ)) = ∑ k, x k • ((Pi.single k 1, 0) : (Fin d → ℝ) × ℝ) + (0, 1) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_zero]
      exact pi_eq_sum_univ' x
    rw [h, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  refine ⟨(F.filter fun f ↦ f (0, 1) < 0).image fun f k ↦ f (Pi.single k 1, 0) / -f (0, 1),
    ?_, fun x ↦ ⟨fun hx ↦ ⟨nonneg_of_mem_purchaseSet h0 hx, ?_⟩, fun ⟨hx0, hx⟩ ↦ ?_⟩⟩
  · intro a ha k
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_filter] at hf'
    exact div_nonneg (hgen f hf'.1 (.inr k)) (neg_nonneg.2 hf'.2.le)
  · intro a ha
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_filter] at hf'
    have h : 0 ≤ f (x, 1) := by
      refine purchaseSet_subset (S := {x | 0 ≤ f (x, 1)}) ?_ ?_
        (fun j hij ↦ hgen f hf'.1 (.inl ⟨j, hij⟩)) hx
      · intro y hy z hz a b ha hb hab
        have : (a • y + b • z, (1 : ℝ)) = a • (y, 1) + b • (z, 1) :=
          Prod.ext rfl (by simp [hab])
        rw [Set.mem_ofPred, this, map_add, map_smul, map_smul]
        exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
      · rintro _ ⟨y, hy, z, hz, rfl⟩
        rw [Set.mem_ofPred, hf] at hy ⊢
        have : 0 ≤ ∑ k, f (Pi.single k 1, 0) * z k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hgen f hf'.1 (.inr k)) (hz k)
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        linarith
    rw [hf] at h
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ (neg_pos.2 hf'.2)]
    linarith
  · have h : (x, (1 : ℝ)) ∈ Submodule.span ℝ≥0 (Set.range g) := (hmem _).2 fun f hfF ↦ by
      rw [hf]
      have hs : 0 ≤ ∑ k, f (Pi.single k 1, 0) * x k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hgen f hfF (.inr k)) (hx0 k)
      rcases lt_or_ge (f (0, 1)) 0 with h | h
      · have h1 := hx _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hfF, h⟩))
        simp only [div_mul_eq_mul_div, ← Finset.sum_div] at h1
        rw [le_div_iff₀ (neg_pos.2 h)] at h1
        linarith
      · exact add_nonneg hs h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).1 h
    rw [Fintype.sum_sum_type] at hc
    have h1 : ∑ j : Set.Ici i, (c (.inl j) : ℝ) = 1 := by
      simpa [g, Prod.snd_sum, NNReal.smul_def] using congrArg Prod.snd hc
    have h2 : _ = x := congrArg Prod.fst hc
    refine mem_purchaseSet_of_le ((convex_purchaseSet p i).sum_mem (t := Finset.univ)
      (w := fun j : Set.Ici i ↦ (c (.inl j) : ℝ)) (z := fun j ↦ p j) (fun _ _ ↦ NNReal.coe_nonneg _)
      h1 fun j _ ↦ mem_purchaseSet_of_index_le j.property) ?_
    refine le_of_le_of_eq ?_ h2
    simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      NNReal.smul_def]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
      smul_nonneg (NNReal.coe_nonneg _) (Pi.single_nonneg.2 zero_le_one))

end Constraints

/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 4] The means at the divergence `v` of
`Ber(1/2)` are `(1 ± r)/2` with `r = √(1 - e^{-2v})`; the larger one exceeds `3/4` for `v ≥ 1`. -/
lemma exists_klBer_half_eq {v : ℝ} (hv : 0 ≤ v) : ∃ r ∈ Set.Ico (0 : ℝ) 1, (1 ≤ v → 1 / 2 < r) ∧
    LMLExplore.klBer (1 / 2) ((1 + r) / 2) = ENNReal.ofReal v ∧
    LMLExplore.klBer (1 / 2) ((1 - r) / 2) = ENNReal.ofReal v := by
  have he : 0 < Real.exp (-2 * v) := Real.exp_pos _
  have he1 : Real.exp (-2 * v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set r := √(1 - Real.exp (-2 * v)) with hr
  have hr2 : r ^ 2 = 1 - Real.exp (-2 * v) := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by nlinarith
  have hlog : Real.log (1 + r) + Real.log (1 - r) = -2 * v := by
    rw [← Real.log_mul (by linarith) (by linarith), show (1 + r) * (1 - r) = Real.exp (-2 * v) by
      linear_combination -hr2, Real.log_exp]
  have hkl {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : Real.log (2 * x) + Real.log (2 * (1 - x)) =
      -2 * v) : LMLExplore.klBer (1 / 2) x = ENNReal.ofReal v := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [LMLExplore.klBer_eq_ofReal_klBerReal h12 (Set.Ioo_subset_Icc_self hx)
      (LMLExplore.klBer_ne_top hx), InformationTheory.klBerReal_apply]
    congr 1
    have h1 : (1 / 2 : ℝ) / x = (2 * x)⁻¹ := by field_simp
    have h2 : (1 - 1 / 2 : ℝ) / (1 - x) = (2 * (1 - x))⁻¹ := by
      have := (sub_pos.2 hx.2).ne'
      field_simp
      norm_num
    rw [h1, h2, Real.log_inv, Real.log_inv]
    linarith
  refine ⟨r, ⟨hr0, hr1⟩, fun hv1 ↦ ?_, hkl ⟨by linarith, by linarith⟩ ?_,
    hkl ⟨by linarith, by linarith⟩ ?_⟩
  · have h : Real.exp (-2 * v) < 3 / 4 := by
      have h1 : 1 + 2 * v ≤ Real.exp (2 * v) := by linarith [Real.add_one_le_exp (2 * v)]
      rw [show -2 * v = -(2 * v) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    nlinarith
  · rw [← hlog]; congr 2 <;> ring
  · rw [← hlog, add_comm]; congr 2 <;> ring

section Model

variable {α J : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {d : ℕ} {b : α} (e : Fin d ≃ {k // k ≠ b}) {w : J → Fin d → ℝ} {u : J → ℝ}

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A sum over the arms other than `b`, numbered by `e`. -/
lemma sum_erase_eq_sum_fin [DecidableEq α] {R : Type*} [AddCommMonoid R] (f : α → R) :
    ∑ k ∈ Finset.univ.erase b, f k = ∑ l, f (e l) := by
  rw [Equiv.sum_comp e fun k ↦ f k]
  exact Finset.sum_subtype _ (by simp) f

/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 4] **The model.** For every finite family `J`
of alternatives with divergences `w j l` at the arm `e l` and `u j` at the source, where one of the
`w j l` is at least `1`, there is a finite Bernoulli model whose parameter `none` has the best arm
`b`, gaps `1/4` and exactly these alternatives. -/
lemma exists_bernoulliSourceModel [Finite J] (hw : ∀ j l, 0 ≤ w j l) (hw1 : ∀ j, ∃ l, 1 ≤ w j l)
    (hu : ∀ j, 0 ≤ u j) : ∃ (_ : MetricSpace (Option J)) (p : Option J → α → I)
      (q : Option J → Unit → I), (bernoulliSourceModel p q).HasContinuousDivergences ∧
      none ∈ (bernoulliSourceModel p q).uniqueOptimal ∧
      bestArm ((bernoulliSourceModel p q).target none) = b ∧
      (∀ k ≠ b, gap ((bernoulliSourceModel p q).target none) k = 1 / 4) ∧
      (bernoulliSourceModel p q).alternatives none = Set.range some ∧
      (∀ j l, (bernoulliSourceModel p q).targetKL (e l) none (some j) = ENNReal.ofReal (w j l)) ∧
      ∀ j, (bernoulliSourceModel p q).sourceKL () none (some j) = ENNReal.ofReal (u j) := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat (Option J)
  let _ : MetricSpace (Option J) := MetricSpace.induced f hf inferInstance
  choose r hr hr1 hrp hrm using fun j l ↦ exists_klBer_half_eq (hw j l)
  choose ρ hρ _ hρp _ using fun j ↦ exists_klBer_half_eq (hu j)
  choose L hL using hw1
  -- the mean of the arm `e l` under `some j`: the larger one for `l = L j` only
  let x : J → Fin d → ℝ := fun j l ↦ if l = L j then (1 + r j l) / 2 else (1 - r j l) / 2
  have hx (j l) : x j l ∈ Set.Ioo (0 : ℝ) 1 := by
    have := hr j l
    simp only [x]
    split_ifs <;> constructor <;> linarith [this.1, this.2]
  let p : Option J → α → I := fun ϑ k ↦ if h : k ≠ b then
      ϑ.elim ⟨1 / 2, by norm_num⟩ fun j ↦ ⟨x j (e.symm ⟨k, h⟩), Set.Ioo_subset_Icc_self (hx _ _)⟩
    else ⟨3 / 4, by norm_num⟩
  let q : Option J → Unit → I := fun ϑ _ ↦ ϑ.elim ⟨1 / 2, by norm_num⟩ fun j ↦
    ⟨(1 + ρ j) / 2, by constructor <;> linarith [(hρ j).1, (hρ j).2]⟩
  have hpb (ϑ) : (p ϑ b : ℝ) = 3 / 4 := by simp [p]
  have hp0 (k) (hk : k ≠ b) : (p none k : ℝ) = 1 / 2 := by simp [p, hk]
  have hpe (j l) : (p (some j) (e l) : ℝ) = x j l := by simp [p, (e l).property]
  have hgap (k) : gap ((bernoulliSourceModel p q).target none) k = 3 / 4 - p none k := by
    rw [gap_bernoulliSourceModel p q (a := b) (fun k ↦ ?_), hpb]
    rw [← Subtype.coe_le_coe, hpb]
    by_cases hk : k = b
    · rw [hk, hpb]
    · rw [hp0 k hk]; norm_num
  have hgap' (k) (hk : k ≠ b) : gap ((bernoulliSourceModel p q).target none) k = 1 / 4 := by
    rw [hgap, hp0 k hk]; norm_num
  have hbest : bestArm ((bernoulliSourceModel p q).target none) = b := by
    by_contra h
    have := hgap' _ h
    rw [gap_bestArm] at this
    norm_num at this
  refine ⟨inferInstance, p, q, ?_, fun k hk ↦ ?_, hbest, hgap', ?_, fun j l ↦ ?_, fun j ↦ ?_⟩
  · have : Finite (Option J) := inferInstance
    refine hasContinuousDivergences_bernoulliSourceModel (fun _ ↦ continuous_of_discreteTopology)
      (fun _ ↦ continuous_of_discreteTopology) (fun ϑ k ↦ ?_) fun ϑ _ ↦ ?_
    · by_cases hk : k = b
      · rw [hk, hpb]; norm_num
      · cases ϑ with
        | none => rw [hp0 k hk]; norm_num
        | some j => simpa [p, hk] using hx j (e.symm ⟨k, hk⟩)
    · cases ϑ with
      | none => norm_num [q]
      | some j => constructor <;> simp only [q, Option.elim] <;> linarith [(hρ j).1, (hρ j).2]
  · rw [hgap' k (hbest ▸ hk)]; norm_num
  · ext ϑ
    rw [StructuredModel.alternatives, hbest]
    cases ϑ with
    | none =>
      simp only [Set.mem_ofPred, StructuredModel.suboptimalAt, Set.mem_range, reduceCtorEq,
        exists_false, iff_false, not_and]
      intro h
      rw [hgap, hpb] at h
      norm_num at h
    | some j =>
      refine ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [StructuredModel.mem_suboptimalAt_iff]
        refine lt_of_lt_of_le ?_ (le_ciSup (Set.finite_range _).bddAbove (e (L j) : α))
        simp only [bernoulliSourceModel, LMLExplore.Bandits.integral_id_bernoulliBandit]
        rw [hpb, hpe]
        simp only [x, ite_true]
        linarith [hr1 j (L j) (hL j)]
      · rw [targetKL_bernoulliSourceModel, hpb, hpb, LMLExplore.klBer_self]
  · rw [targetKL_bernoulliSourceModel, hp0 _ (e l).property, hpe]
    simp only [x]
    split_ifs
    exacts [hrp j l, hrm j l]
  · exact (targetKL_bernoulliSourceModel q p () none (some j)).trans (hρp j)

variable {M : StructuredModel (Option J) α Unit} (hb : bestArm (M.target none) = b)
  (hgap : ∀ k ≠ b, gap (M.target none) k = 1 / 4) (halt : M.alternatives none = Set.range some)
  (hw : ∀ j l, 0 ≤ w j l) (hu : ∀ j, 0 ≤ u j)
  (htgt : ∀ j l, M.targetKL (e l) none (some j) = ENNReal.ofReal (w j l))
  (hsrc : ∀ j, M.sourceKL () none (some j) = ENNReal.ofReal (u j))

include hb hw hu htgt hsrc in
omit [MeasurableSingletonClass α] in
/-- The information of an allocation against the alternative `j`. -/
lemma information_none (x : α → ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (j : J) :
    M.information none x (fun _ ↦ ENNReal.ofReal c) (some j) =
      ENNReal.ofReal (∑ l, w j l * x (e l) + u j * c) := by
  classical
  have h : ∀ l, 0 ≤ w j l * x (e l) := fun l ↦ mul_nonneg (hw j l) (NNReal.coe_nonneg _)
  rw [StructuredModel.information, hb, ENNReal.ofReal_add (Finset.sum_nonneg fun l _ ↦ h l)
    (mul_nonneg (hu j) hc), ENNReal.ofReal_sum_of_nonneg fun l _ ↦ h l]
  congr 1
  · convert sum_erase_eq_sum_fin e fun k ↦ (x k : ℝ≥0∞) * M.targetKL k none (some j) using 2 with l
    rw [htgt, ENNReal.ofReal_mul (hw j l), ENNReal.ofReal_coe_nnreal, mul_comm]
  · rw [Fintype.sum_unique, ENNReal.ofReal_mul (hu j), mul_comm]
    exact congrArg (· * _) (hsrc j)

include hb hgap in
omit [MeasurableSingletonClass α] in
/-- The cost of an allocation at the parameter `none`. -/
lemma ofReal_allocationCost_none (x : α → ℝ≥0) :
    ENNReal.ofReal (BatchedBandits.allocationCost x (M.target none)) =
      ENNReal.ofReal ((∑ l, (x (e l) : ℝ)) / 4) := by
  classical
  have h : gap (M.target none) b = 0 := hb ▸ gap_bestArm
  rw [BatchedBandits.allocationCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    sum_erase_eq_sum_fin e, h, mul_zero, zero_add, Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [hgap _ (e l).property]; ring)

include hb hgap in
/-- The mean regret at the parameter `none`. -/
lemma integral_onlineRegret_none {T : ℕ} (Q : Measure (Source Unit × (Fin T → α × ℝ)))
    [IsFiniteMeasure Q] : ∫ x, onlineRegret (M.target none) x.2 ∂Q =
      (∑ l, ∫ x, (onlineCount (e l : α) x.2 : ℝ) ∂Q) / 4 := by
  classical
  have h : gap (M.target none) b = 0 := hb ▸ gap_bestArm
  rw [integral_onlineRegret, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    sum_erase_eq_sum_fin e, h, zero_mul, zero_add, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hgap _ (e l).property]; ring

include hb hgap halt hw hu htgt hsrc

omit [MeasurableSingletonClass α] in
/-- An allocation that satisfies the constraints bounds the value from above. -/
lemma value_none_le {c : ℝ} (hc : 0 ≤ c) {x : Fin d → ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ j, 1 ≤ ∑ l, w j l * x l + u j * c) :
    M.value none (fun _ ↦ ENNReal.ofReal c) ≤ ENNReal.ofReal ((∑ l, x l) / 4) := by
  classical
  let y : α → ℝ≥0 := fun k ↦ if h : k ≠ b then (x (e.symm ⟨k, h⟩)).toNNReal else 0
  have hy (l) : (y (e l) : ℝ) = x l := by 
    simpa [y, (e l).property] using hx0 l
  refine (iInf₂_le y fun ϑ hϑ ↦ ?_).trans_eq ?_
  · obtain ⟨j, rfl⟩ := halt ▸ hϑ
    rw [information_none e hb hw hu htgt hsrc y hc, ENNReal.one_le_ofReal]
    simpa only [hy] using hx j
  · rw [ofReal_allocationCost_none e hb hgap]
    simp only [hy]

omit [MeasurableSingletonClass α] in
/-- A bound of the cost of the allocations that satisfy the constraints bounds the value from
below. -/
lemma le_value_none {c : ℝ} (hc : 0 ≤ c) {B : ℝ}
    (h : ∀ x : Fin d → ℝ, 0 ≤ x → (∀ j, 1 ≤ ∑ l, w j l * x l + u j * c) → B ≤ ∑ l, x l) :
    ENNReal.ofReal (B / 4) ≤ M.value none fun _ ↦ ENNReal.ofReal c := by
  refine le_iInf₂ fun x hx ↦ ?_
  rw [ofReal_allocationCost_none e hb hgap]
  gcongr
  refine h (fun l ↦ x (e l)) (fun l ↦ NNReal.coe_nonneg _) fun j ↦ ?_
  have := hx (some j) (halt ▸ ⟨j, rfl⟩)
  rwa [information_none e hb hw hu htgt hsrc x hc, ENNReal.one_le_ofReal] at this

end Model

end Incognita.Exploration.P018
