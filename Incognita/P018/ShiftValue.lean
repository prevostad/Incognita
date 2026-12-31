/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ShiftRegular

/-! # P018, `prop:shift`(ii)-(iv): the value of data with a common shift

Without source data the constraints of the programme are lower bounds of the coordinates, one for
each suboptimal arm. With infinite sizes, the only alternatives that matter keep the laws of the
sources: one unknown remains, the shift, and the programme has one linear constraint, or none.

## Main statements

* `programme_eq_sum_of_forall_iff`, `programme_eq_iInf_of_forall_iff`: the programme when its
  constraints are lower bounds of the coordinates, and when they are one linear constraint.
* `value_top_eq_zero`: the value at infinite sizes is `0` if every alternative changes a source.
* `shift_value` [INC-P018, prop:shift (ii)-(iv)]. -/

@[expose] public section

open MeasureTheory InformationTheory Bandits Filter Topology Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le exists_gap_eq_minGap)

open LMLExplore (klBer)

open scoped ENNReal NNReal

namespace Incognita.P018

section Programme

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ ϑ : Θ}

open Classical in
/-- The cost of an allocation is a sum over the arms `k ≠ k⋆`. -/
lemma ofReal_allocationCost_eq_sum_erase (x : α → ℝ≥0) :
    ENNReal.ofReal (allocationCost x (M.target θ)) =
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
        ENNReal.ofReal (gap (M.target θ) k) * x k := by
  rw [ofReal_allocationCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ (bestArm (M.target θ))),
    gap_bestArm, ENNReal.ofReal_zero, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

variable [Fintype ι]

open Classical in
/-- If the constraints are lower bounds `x_k ≥ B_k`, `k ≠ k⋆`, the programme is
`∑_{k ≠ k⋆} Δ_k B_k`. -/
lemma programme_eq_sum_of_forall_iff {D : Set Θ} {c : ι → ℝ≥0∞} (B : α → ℝ≥0)
    (h : ∀ x : α → ℝ≥0, (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) ↔
      ∀ k ≠ bestArm (M.target θ), B k ≤ x k) :
    M.programme θ D c = ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
      ENNReal.ofReal (gap (M.target θ) k) * B k := by
  refine le_antisymm ((iInf₂_le B ((h B).2 fun _ _ ↦ le_rfl)).trans_eq
    (ofReal_allocationCost_eq_sum_erase B)) (le_iInf₂ fun x hx ↦ ?_)
  rw [ofReal_allocationCost_eq_sum_erase]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  gcongr
  exact (h x).1 hx k (Finset.ne_of_mem_erase hk)

open Classical in
/-- If the constraints are one linear constraint `∑_{k ≠ k⋆} x_k d_k ≥ 1`, the programme is
`min_{k ≠ k⋆} Δ_k / d_k`. -/
lemma programme_eq_iInf_of_forall_iff {D : Set Θ} {c : ι → ℝ≥0∞} (d : α → ℝ≥0∞)
    (hd0 : ∀ k ≠ bestArm (M.target θ), d k ≠ 0) (hd : ∀ k ≠ bestArm (M.target θ), d k ≠ ∞)
    (h : ∀ x : α → ℝ≥0, (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) ↔
      1 ≤ ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * d k) :
    M.programme θ D c = ⨅ k ∈ {k | k ≠ bestArm (M.target θ)},
      ENNReal.ofReal (gap (M.target θ) k) / d k := by
  refine le_antisymm (le_iInf₂ fun k hk ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · -- buy the arm `k` only
    have hmem : k ∈ Finset.univ.erase (bestArm (M.target θ)) :=
      Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
    have hinv : ((d k)⁻¹.toNNReal : ℝ≥0∞) = (d k)⁻¹ :=
      ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (hd0 k hk))
    refine (iInf₂_le (Pi.single k (d k)⁻¹.toNNReal) ((h _).2 ?_)).trans_eq ?_
    · rw [Finset.sum_eq_single_of_mem k hmem fun a _ ha ↦ by simp [ha], Pi.single_eq_same, hinv,
        ENNReal.inv_mul_cancel (hd0 k hk) (hd k hk)]
    · rw [ofReal_allocationCost_eq_sum_erase,
        Finset.sum_eq_single_of_mem k hmem fun a _ ha ↦ by simp [ha], Pi.single_eq_same, hinv,
        ENNReal.div_eq_inv_mul, mul_comm]
  · set m := ⨅ k ∈ {k | k ≠ bestArm (M.target θ)}, ENNReal.ofReal (gap (M.target θ) k) / d k
    calc m ≤ m * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * d k :=
          le_mul_of_one_le_right zero_le ((h x).1 hx)
      _ = ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), m * d k * x k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ _ := by
          rw [ofReal_allocationCost_eq_sum_erase]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          gcongr
          have hk' : k ∈ {k | k ≠ bestArm (M.target θ)} := Finset.ne_of_mem_erase hk
          exact ENNReal.mul_le_of_le_div (iInf₂_le k hk')

/-- With infinite sizes, an alternative that changes the law of a source is excluded. -/
lemma information_top_eq_top (x : α → ℝ≥0) {j : ι} (hj : M.sourceKL j θ ϑ ≠ 0) :
    M.information θ x (fun _ ↦ ∞) ϑ = ∞ := by
  have h : ∑ j, ∞ * M.sourceKL j θ ϑ = ∞ :=
    ENNReal.sum_eq_top.2 ⟨j, Finset.mem_univ j, ENNReal.top_mul hj⟩
  rw [StructuredModel.information, h, add_top]

/-- The value at infinite sizes is `0` if every alternative changes the law of a source. -/
lemma value_top_eq_zero (h : ∀ ϑ ∈ M.alternatives θ, ∃ j, M.sourceKL j θ ϑ ≠ 0) :
    M.value θ (fun _ ↦ ∞) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : α → ℝ≥0) fun ϑ hϑ ↦ ?_).trans
    (by simp [allocationCost])) zero_le
  obtain ⟨j, hj⟩ := h ϑ hϑ
  exact le_top.trans_eq (information_top_eq_top 0 hj).symm

end Programme

section Shift

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {J : Set α} [Fintype J] {μlow bmax : ℝ} {θ : CommonShiftParam α μlow bmax} {s : α}

/-- [INC-P018, proof of Proposition `prop:shift`, Step 2] Without source data, the constraints are
`x_a ≥ 1 / kl(μ_a, μ⋆)` for every `a ≠ k⋆`. -/
lemma forall_alternatives_iff_of_size_zero (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hs : s = bestArm ((commonShiftModel J μlow bmax).target θ))
    (hmax : ∀ k ≠ s, θ.val.1 k < θ.val.1 s) (hμ : θ.val.1 s < 1 - μlow)
    (hμb : θ.val.1 s + θ.val.2 < 1 - μlow) (x : α → ℝ≥0) :
    (∀ ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ,
      1 ≤ (commonShiftModel J μlow bmax).information θ x 0 ϑ) ↔
      ∀ a ≠ s, 1 ≤ x a * klBer (θ.val.1 a) (θ.val.1 s) := by
  classical
  have h01 (k : α) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  simp only [StructuredModel.information, targetKL_commonShiftModel hμlow, ← hs, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  constructor
  · intro hx a ha
    -- move the mean of `a` slightly above `μ⋆`
    have hlim : Tendsto (fun t ↦ (x a : ℝ≥0∞) * klBer (θ.val.1 a) t) (𝓝[>] (θ.val.1 s))
        (𝓝 (x a * klBer (θ.val.1 a) (θ.val.1 s))) :=
      ENNReal.Tendsto.const_mul (LMLExplore.tendsto_klBer_nhdsGT
        (Set.Ioo_subset_Icc_self (h01 a)) (hmax a ha).le (h01 s).2) (.inr ENNReal.coe_ne_top)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hμ (lt_sub_iff_add_lt.2 hμb))] with t ht
    have ht1 := ht.2.trans_le (min_le_left _ _)
    have ht2 := ht.2.trans_le (min_le_right _ _)
    have hval : (∀ k, Function.update θ.val.1 a t k ∈ Set.Icc μlow (1 - μlow)) ∧
        θ.val.2 ∈ Set.Icc (-bmax) bmax ∧
        ∀ k, Function.update θ.val.1 a t k + θ.val.2 ∈ Set.Icc μlow (1 - μlow) := by
      refine ⟨fun k ↦ ?_, θ.property.2.1, fun k ↦ ?_⟩ <;> rcases eq_or_ne k a with rfl | hk
      · rw [Function.update_self]
        exact ⟨(θ.property.1 s).1.trans ht.1.le, ht1.le⟩
      · rw [Function.update_of_ne hk]; exact θ.property.1 k
      · rw [Function.update_self]
        constructor <;> linarith [(θ.property.2.2 s).1, ht.1]
      · rw [Function.update_of_ne hk]; exact θ.property.2.2 k
    have h := hx ⟨(Function.update θ.val.1 a t, θ.val.2), hval⟩
      ((mem_alternatives_commonShiftModel hμlow hs).2
        ⟨Function.update_of_ne ha.symm _ _, a, by simpa using ht.1⟩)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
      fun k _ hk ↦ by simp [Function.update_of_ne hk]] at h
    simpa only [Function.update_self] using h
  · intro hx ϑ hϑ
    obtain ⟨h1, a, ha⟩ := (mem_alternatives_commonShiftModel hμlow hs).1 hϑ
    have has : a ≠ s := fun h ↦ by rw [h, h1] at ha; exact lt_irrefl _ ha
    refine (hx a has).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun k ↦ (x k : ℝ≥0∞) * klBer (θ.val.1 k) (ϑ.val.1 k)) (fun _ _ ↦ zero_le)
      (Finset.mem_erase.2 ⟨has, Finset.mem_univ a⟩)))
    gcongr
    exact LMLExplore.monotoneOn_klBer _ (hmax a has).le ((hmax a has).trans ha).le ha.le

omit [Fintype J] in
/-- [INC-P018, proof of Proposition `prop:shift`, Step 3] An alternative that keeps the laws of the
sources of all the arms `k ≠ k⋆` moves their means by the same number `b - b̃ > Δ_min`. -/
lemma lt_sub_of_forall_sourceKL_eq_zero (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hs : s = bestArm ((commonShiftModel J μlow bmax).target θ)) (hJ : J = {s}ᶜ) {D : ℝ}
    (hD : ∀ k ≠ s, D ≤ θ.val.1 s - θ.val.1 k) {ϑ : CommonShiftParam α μlow bmax}
    (hϑ : ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ)
    (h0 : ∀ j, (commonShiftModel J μlow bmax).sourceKL j θ ϑ = 0) :
    D < θ.val.2 - ϑ.val.2 ∧ ∀ k ≠ s, ϑ.val.1 k = θ.val.1 k + (θ.val.2 - ϑ.val.2) := by
  have hk (k : α) (hk : k ≠ s) : ϑ.val.1 k = θ.val.1 k + (θ.val.2 - ϑ.val.2) := by
    have := (sourceKL_commonShiftModel_eq_zero_iff hμlow).1 (h0 ⟨k, by rw [hJ]; exact hk⟩)
    linarith
  obtain ⟨h1, a, ha⟩ := (mem_alternatives_commonShiftModel hμlow hs).1 hϑ
  have has : a ≠ s := fun h ↦ by rw [h, h1] at ha; exact lt_irrefl _ ha
  exact ⟨by linarith [hk a has, hD a has], hk⟩

/-- [INC-P018, proof of Proposition `prop:shift`, Step 3] With infinite sizes for the sources of all
the arms `k ≠ k⋆`, and if the shift `b - D` is admissible, where `D = Δ_min`, the constraints are
`∑_{k ≠ k⋆} x_k kl(μ_k, μ_k + D) ≥ 1`. -/
lemma forall_alternatives_iff_of_size_top [DecidableEq α]
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hs : s = bestArm ((commonShiftModel J μlow bmax).target θ)) (hJ : J = {s}ᶜ) {D : ℝ}
    (hD0 : 0 < D) (hD : ∀ k ≠ s, D ≤ θ.val.1 s - θ.val.1 k)
    (hDa : ∃ a ≠ s, D = θ.val.1 s - θ.val.1 a) (hμ : θ.val.1 s < 1 - μlow)
    (hμb : ∀ k, μlow < θ.val.1 k + θ.val.2) (hb : -bmax < θ.val.2 - D) (x : α → ℝ≥0) :
    (∀ ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ,
      1 ≤ (commonShiftModel J μlow bmax).information θ x (fun _ ↦ ∞) ϑ) ↔
      1 ≤ ∑ k ∈ Finset.univ.erase s, x k * klBer (θ.val.1 k) (θ.val.1 k + D) := by
  have h01 (k : α) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  have hinfo (ϑ : CommonShiftParam α μlow bmax)
      (h0 : ∀ j, (commonShiftModel J μlow bmax).sourceKL j θ ϑ = 0) :
      (commonShiftModel J μlow bmax).information θ x (fun _ ↦ ∞) ϑ =
        ∑ k ∈ Finset.univ.erase s, x k * klBer (θ.val.1 k) (ϑ.val.1 k) := by
    simp only [StructuredModel.information, targetKL_commonShiftModel hμlow, ← hs, h0, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  constructor
  · intro hx
    obtain ⟨a, has, ha⟩ := hDa
    -- the shifts slightly below `b - D`
    have hlim : Tendsto (fun t ↦ ∑ k ∈ Finset.univ.erase s,
        (x k : ℝ≥0∞) * klBer (θ.val.1 k) (θ.val.1 k + t)) (𝓝[>] D)
        (𝓝 (∑ k ∈ Finset.univ.erase s, x k * klBer (θ.val.1 k) (θ.val.1 k + D))) := by
      refine tendsto_finsetSum _ fun k hk ↦
        ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.coe_ne_top)
      have hk' := hD k (Finset.ne_of_mem_erase hk)
      refine (LMLExplore.tendsto_klBer_nhdsGT (Set.Ioo_subset_Icc_self (h01 k))
        (by linarith : θ.val.1 k ≤ θ.val.1 k + D) (by linarith [(h01 s).2])).comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.add continuous_id).tendsto D).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact add_lt_add_right (Set.mem_Ioi.1 ht) _
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (show D < D + (1 - μlow - θ.val.1 s) by linarith),
      Ioo_mem_nhdsGT (show D < D + (θ.val.2 - D + bmax) by linarith),
      Ioo_mem_nhdsGT (show D < D + (θ.val.1 a + θ.val.2 - μlow) by linarith [hμb a])]
      with t ht ht1 ht2 ht3
    have ht0 : D < t := ht
    have hval : (∀ k, (if k = s then θ.val.1 s else θ.val.1 k + t) ∈ Set.Icc μlow (1 - μlow)) ∧
        θ.val.2 - t ∈ Set.Icc (-bmax) bmax ∧
        ∀ k, (if k = s then θ.val.1 s else θ.val.1 k + t) + (θ.val.2 - t) ∈
          Set.Icc μlow (1 - μlow) := by
      refine ⟨fun k ↦ ?_, ⟨by linarith [ht2.2], by linarith [θ.property.2.1.2]⟩, fun k ↦ ?_⟩ <;>
        split_ifs with hk
      · exact θ.property.1 s
      · constructor <;> linarith [(θ.property.1 k).1, hD k hk, ht1.2]
      · constructor <;> linarith [(θ.property.2.2 s).2, ht3.2]
      · constructor <;> linarith [(θ.property.2.2 k).1, (θ.property.2.2 k).2]
    have h := hx ⟨(fun k ↦ if k = s then θ.val.1 s else θ.val.1 k + t, θ.val.2 - t), hval⟩
      ((mem_alternatives_commonShiftModel hμlow hs).2
        ⟨by simp, a, by simp only [has, ite_false]; linarith⟩)
    rw [hinfo _ fun j ↦ (sourceKL_commonShiftModel_eq_zero_iff hμlow).2 ?_] at h
    · refine h.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
      simp [Finset.ne_of_mem_erase hk]
    · have hj : (j : α) ≠ s := hJ.subset j.property
      simp only [hj, ite_false]
      ring
  · intro hx ϑ hϑ
    by_cases h0 : ∀ j, (commonShiftModel J μlow bmax).sourceKL j θ ϑ = 0
    · obtain ⟨h1, h2⟩ := lt_sub_of_forall_sourceKL_eq_zero hμlow hs hJ hD hϑ h0
      rw [hinfo ϑ h0]
      refine hx.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [h2 k (Finset.ne_of_mem_erase hk)]
      gcongr
      exact LMLExplore.monotoneOn_klBer _ (Set.mem_Ici.2 (by linarith))
        (Set.mem_Ici.2 (by linarith)) (by linarith)
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      exact le_top.trans_eq (information_top_eq_top x hj).symm

end Shift

open Classical in
/-- [INC-P018, Proposition `prop:shift`(ii), (iii) and (iv)] In the model of a common shift, let
`θ = (μ, b) ∈ Θ_1` satisfy `μ_k, μ_k + b ∈ (μlow, 1 - μlow)` for every `k`, and `|b| < bmax`.
(ii) Without source data, `V_θ(0) = ∑_{k ≠ k⋆} Δ_k / kl(μ_k, μ⋆)`.
(iii) If `𝒥` is the set of the arms `k ≠ k⋆` and all the sizes are infinite, `V_θ(∞, …, ∞)` is
`min_{k ≠ k⋆} Δ_k / kl(μ_k, μ_k + Δ_min)` if `b - Δ_min > -bmax`, and `0` if `b - Δ_min < -bmax`.
(iv) If `𝒥 = [K]` and all the sizes are infinite, `V_θ(∞, …, ∞) = 0`. -/
@[nolint unusedArguments]
theorem shift_value {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {μlow bmax : ℝ}
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (_hbmax : 0 < bmax) (J : Set α) [Fintype J]
    {θ : CommonShiftParam α μlow bmax} (hθ : θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal)
    (hμ : ∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow))
    (hμb : ∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) (_hb : |θ.val.2| < bmax) {kstar : α}
    (hk : kstar = bestArm ((commonShiftModel J μlow bmax).target θ)) {Δ : α → ℝ}
    (hΔ : Δ = gap ((commonShiftModel J μlow bmax).target θ)) {Δmin : ℝ}
    (hΔmin : Δmin = BatchedBandits.minGap ((commonShiftModel J μlow bmax).target θ)) :
    (commonShiftModel J μlow bmax).value θ 0 = ∑ k ∈ Finset.univ.erase kstar,
        ENNReal.ofReal (Δ k) / klBer (θ.val.1 k) (θ.val.1 kstar) ∧
      (J = {kstar}ᶜ → -bmax < θ.val.2 - Δmin →
        (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) =
          ⨅ k ∈ {k | k ≠ kstar}, ENNReal.ofReal (Δ k) / klBer (θ.val.1 k) (θ.val.1 k + Δmin)) ∧
      (J = {kstar}ᶜ → θ.val.2 - Δmin < -bmax →
        (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) = 0) ∧
      (J = Set.univ → (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) = 0) := by
  have h01 (k : α) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  have hgap (k : α) : gap ((commonShiftModel J μlow bmax).target θ) k =
      θ.val.1 kstar - θ.val.1 k := by rw [hk]; exact gap_commonShiftModel hμlow k
  have hpos (k : α) (h : k ≠ kstar) : 0 < θ.val.1 kstar - θ.val.1 k :=
    hgap k ▸ hθ k (hk ▸ h)
  have hD (k : α) (h : k ≠ kstar) : Δmin ≤ θ.val.1 kstar - θ.val.1 k := by
    rw [hΔmin, ← hgap k]
    exact minGap_le (hθ k (hk ▸ h))
  have hD0 : 0 < Δmin := hΔmin ▸ minGap_pos hK hθ
  have hDa : ∃ a ≠ kstar, Δmin = θ.val.1 kstar - θ.val.1 a := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hK
    obtain ⟨k, hk'⟩ := exists_ne kstar
    obtain ⟨a, ha, h⟩ := exists_gap_eq_minGap ⟨k, hθ k (hk ▸ hk')⟩
    refine ⟨a, fun h' ↦ ?_, by rw [hΔmin, ← h, hgap]⟩
    rw [hgap, h', sub_self] at ha
    exact lt_irrefl _ ha
  -- `kl(μ_k, q)` is positive and finite for `μ_k < q < 1`
  have hkl0 (k : α) {q : ℝ} (h1 : θ.val.1 k < q) (h2 : q < 1) : klBer (θ.val.1 k) q ≠ 0 :=
    fun h ↦ h1.ne ((LMLExplore.klBer_eq_zero_iff (Set.Ioo_subset_Icc_self (h01 k))
      ⟨((h01 k).1.trans h1).le, h2.le⟩).1 h)
  have hkl (k : α) {q : ℝ} (h1 : θ.val.1 k < q) (h2 : q < 1) : klBer (θ.val.1 k) q ≠ ∞ :=
    LMLExplore.klBer_ne_top ⟨(h01 k).1.trans h1, h2⟩
  refine ⟨?_, fun hJ hb' ↦ ?_, fun hJ hb' ↦ value_top_eq_zero fun ϑ hϑ ↦ ?_,
    fun hJ ↦ value_top_eq_zero fun ϑ hϑ ↦ ?_⟩
  · have hB (k : α) (h : k ≠ kstar) :
        ((klBer (θ.val.1 k) (θ.val.1 kstar))⁻¹.toNNReal : ℝ≥0∞) =
          (klBer (θ.val.1 k) (θ.val.1 kstar))⁻¹ :=
      ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (hkl0 k (sub_pos.1 (hpos k h)) (h01 kstar).2))
    rw [StructuredModel.value, programme_eq_sum_of_forall_iff
      (fun k ↦ (klBer (θ.val.1 k) (θ.val.1 kstar))⁻¹.toNNReal), ← hk, hΔ]
    · refine Finset.sum_congr rfl fun k h ↦ ?_
      rw [hB k (Finset.ne_of_mem_erase h), ENNReal.div_eq_inv_mul, mul_comm]
    · intro x
      rw [forall_alternatives_iff_of_size_zero hμlow hk (fun k h ↦ sub_pos.1 (hpos k h))
        (hμ kstar).2 (hμb kstar).2, ← hk]
      refine forall₂_congr fun k h ↦ ?_
      have h1 := sub_pos.1 (hpos k h)
      rw [← ENNReal.coe_le_coe, hB k h, ← one_div,
        ENNReal.div_le_iff (hkl0 k h1 (h01 kstar).2) (hkl k h1 (h01 kstar).2)]
  · have hlt (k : α) (h : k ≠ kstar) : θ.val.1 k + Δmin < 1 := by
      linarith [hD k h, (h01 kstar).2]
    subst hk
    rw [StructuredModel.value, programme_eq_iInf_of_forall_iff
      (fun k ↦ klBer (θ.val.1 k) (θ.val.1 k + Δmin))
      (fun k h ↦ hkl0 k (by linarith) (hlt k h)) (fun k h ↦ hkl k (by linarith) (hlt k h))
      (forall_alternatives_iff_of_size_top hμlow rfl hJ hD0 hD hDa (hμ _).2
        (fun k ↦ (hμb k).1) hb'), hΔ]
  · by_contra! h0
    have h1 := (lt_sub_of_forall_sourceKL_eq_zero hμlow hk hJ hD hϑ h0).1
    linarith [ϑ.property.2.1.1]
  · by_contra! h0
    have h1 (k : α) := (sourceKL_commonShiftModel_eq_zero_iff hμlow).1
      (h0 ⟨k, by rw [hJ]; exact Set.mem_univ k⟩)
    obtain ⟨h2, a, ha⟩ := (mem_alternatives_commonShiftModel hμlow hk).1 hϑ
    have h3 : θ.val.1 a ≤ θ.val.1 kstar := by
      rcases eq_or_ne a kstar with h | h
      exacts [by rw [h], (sub_pos.1 (hpos a h)).le]
    linarith [h1 kstar, h1 a]

end Incognita.P018
