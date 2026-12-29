/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ModelContinuity

/-! # P018, `lem:value`(a)-(c): the programme is bounded, attained, convex and semicontinuous

An alternative keeps the law of the best arm `k⋆` and makes another arm at least as good, so this
arm moves by at least `Δ_min`. Every constraint of the programme `W_θ(𝒟; c)` therefore has a
positive coefficient, and the programme is a minimum over a compact box of allocations.

## Main statements

* `information_ge` [INC-P018, lem:value(a)], `value_attained` [INC-P018, lem:value(b)],
  `value_convex` [INC-P018, lem:value(c)].
* `exists_mem_box_programme_eq`: the minimum is attained in a compact box that does not depend on
  the set of alternatives nor on the sizes `c`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le exists_gap_eq_minGap)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-! ### The gaps of a parameter of `Θ_1` -/

section Gaps

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ ϑ : Θ}

/-- With at least two arms, `Δ_min > 0` for `θ ∈ Θ_1`. -/
lemma minGap_pos (hK : 2 ≤ Fintype.card α) (hθ : θ ∈ M.uniqueOptimal) :
    0 < minGap (M.target θ) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hK
  obtain ⟨k, hk⟩ := exists_ne (bestArm (M.target θ))
  obtain ⟨a, ha, h⟩ := exists_gap_eq_minGap ⟨k, hθ k hk⟩
  exact h ▸ ha

omit [Fintype α] [Nonempty α] in
/-- An arm has the same mean under two parameters that give it the same law. -/
lemma mean_eq_of_targetKL_eq_zero {k : α} (h : M.targetKL k θ ϑ = 0) :
    (M.target ϑ k)[id] = (M.target θ k)[id] := by
  rw [klDiv_eq_zero_iff.1 h]

omit [Fintype α] [Nonempty α] in
/-- Under a limit of parameters of `𝓑_s`, some other arm is at least as good as `s`. -/
lemma exists_ne_mean_le_of_mem_closure [Finite α] [TopologicalSpace Θ]
    (hM : M.HasContinuousDivergences) {s : α} (hϑ : ϑ ∈ closure (M.suboptimalAt s)) :
    ∃ k ≠ s, (M.target ϑ s)[id] ≤ (M.target ϑ k)[id] := by
  have hcl : IsClosed (⋃ k ∈ {k : α | k ≠ s},
      {ϑ | (M.target ϑ s)[id] ≤ (M.target ϑ k)[id]}) :=
    (Set.toFinite {k : α | k ≠ s}).isClosed_biUnion fun k _ ↦
      isClosed_le (continuous_mean hM s) (continuous_mean hM k)
  have h := closure_minimal (fun ϑ' h' ↦ ?_) hcl hϑ
  · simpa using h
  obtain ⟨k, hk⟩ := mem_suboptimalAt_iff_exists.1 h'
  exact Set.mem_biUnion (x := k) (fun h ↦ absurd hk (by simp [h])) hk.le

end Gaps

/-! ### Claim (a) -/

open Classical in
/-- [INC-P018, Lemma `lem:value`(a)] Let `θ ∈ Θ_1`. For every `ϑ ∈ 𝓐̄_θ`,
`∑_{k ≠ k⋆} κ_k(θ, ϑ) ≥ 2 Δ_min²`. -/
theorem information_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {ϑ : Θ} (hϑ : ϑ ∈ M.closedAlternatives θ) :
    ENNReal.ofReal (2 * BatchedBandits.minGap (M.target θ) ^ 2) ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), M.targetKL k θ ϑ := by
  obtain ⟨k, hk, hle⟩ := exists_ne_mean_le_of_mem_closure hM hϑ.1
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ M.targetKL k θ ϑ) (fun _ _ ↦ zero_le)
    (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩))
  rw [ENNReal.ofReal_le_iff_le_toReal (hM.targetKL_ne_top k θ ϑ)]
  have h0 := minGap_pos hK hθ
  have h1 := minGap_le (hθ k hk)
  rw [gap_eq_bestArm_sub, ← mean_eq_of_targetKL_eq_zero hϑ.2] at h1
  obtain ⟨h2, h3⟩ := mean_tv_kl hK hM θ ϑ k
  have h4 : minGap (M.target θ) ≤ √((M.targetKL k θ ϑ).toReal / 2) := by
    refine le_trans ?_ (h2.trans h3)
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h5 := (Real.le_sqrt' h0).1 h4
  linarith

/-! ### Claim (b) -/

section Attained

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ ϑ : Θ}

/-- The best arm does not enter the cost. -/
lemma allocationCost_congr {x y : α → ℝ≥0} (h : ∀ k ≠ bestArm (M.target θ), x k = y k) :
    allocationCost x (M.target θ) = allocationCost y (M.target θ) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = bestArm (M.target θ)
  · simp [hk]
  · rw [h k hk]

omit [Nonempty α] in
lemma continuous_allocationCost (ν : Kernel α ℝ) :
    Continuous fun x : α → ℝ≥0 ↦ allocationCost x ν :=
  continuous_finsetSum _ fun k _ ↦
    (NNReal.continuous_coe.comp (continuous_apply k)).mul continuous_const

variable [Fintype ι]

/-- The best arm does not enter the constraints. -/
lemma information_congr {x y : α → ℝ≥0} (h : ∀ k ≠ bestArm (M.target θ), x k = y k)
    (c : ι → ℝ≥0∞) (ϑ : Θ) : M.information θ x c ϑ = M.information θ y c ϑ := by
  classical
  unfold StructuredModel.information
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.ne_of_mem_erase hk)]

/-- The information is continuous in the allocation and in the sizes, since the divergences are
finite. -/
lemma continuous_information [TopologicalSpace Θ] (hM : M.HasContinuousDivergences) (θ ϑ : Θ) :
    Continuous fun p : (α → ℝ≥0) × (ι → ℝ≥0∞) ↦ M.information θ p.1 p.2 ϑ := by
  classical
  refine (continuous_finsetSum _ fun k _ ↦ ?_).add (continuous_finsetSum _ fun j _ ↦ ?_)
  · exact (ENNReal.continuous_mul_const (hM.targetKL_ne_top k θ ϑ)).comp
      (ENNReal.continuous_coe.comp ((continuous_apply k).comp continuous_fst))
  · exact (ENNReal.continuous_mul_const (hM.sourceKL_ne_top j θ ϑ)).comp
      ((continuous_apply j).comp continuous_snd)

variable [MetricSpace Θ] [CompactSpace Θ] [MeasurableSingletonClass α] [MeasurableSingletonClass ι]

/-- The allocation `x_k = 1 / (2 Δ_min²)` satisfies all the constraints, whatever the sizes. -/
lemma one_le_information_const (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) (hϑ : ϑ ∈ M.closedAlternatives θ) (c : ι → ℝ≥0∞) :
    1 ≤ M.information θ (fun _ ↦ (1 / (2 * minGap (M.target θ) ^ 2)).toNNReal) c ϑ := by
  classical
  have h0 := minGap_pos hK hθ
  refine le_trans ?_ le_self_add
  rw [← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_right (information_ge hK hM hθ hϑ) _)
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
    ENNReal.ofReal_one]

/-- The minimum of the programme is at most `H_θ`, and it is attained in the box of the allocations
with coordinates at most `H_θ / Δ_min`. -/
lemma exists_mem_box_programme_eq (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ}
    (hD : D ⊆ M.closedAlternatives θ) (c : ι → ℝ≥0∞) :
    M.programme θ D c ≤ ENNReal.ofReal (M.valueBound θ) ∧
      ∃ x ∈ Set.Icc (0 : α → ℝ≥0)
          (fun _ ↦ (M.valueBound θ / minGap (M.target θ)).toNNReal),
        (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) ∧
          ENNReal.ofReal (allocationCost x (M.target θ)) = M.programme θ D c := by
  classical
  have h0 := minGap_pos hK hθ
  set s := bestArm (M.target θ) with hs
  set b : α → ℝ≥0 := fun _ ↦ (M.valueBound θ / minGap (M.target θ)).toNNReal with hb
  set x₀ : α → ℝ≥0 := fun _ ↦ (1 / (2 * minGap (M.target θ) ^ 2)).toNNReal with hx₀
  have hcost₀ : allocationCost x₀ (M.target θ) = M.valueBound θ := by
    rw [allocationCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), hs, gap_bestArm, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hx₀, Real.coe_toNNReal _ (by positivity)]
    ring
  have hfeas₀ : ∀ ϑ ∈ D, 1 ≤ M.information θ x₀ c ϑ := fun ϑ hϑ ↦
    one_le_information_const hK hM hθ (hD hϑ) c
  -- an allocation of cost at most `H_θ` can be moved into the box
  have hbox : ∀ x : α → ℝ≥0, (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) →
      allocationCost x (M.target θ) ≤ M.valueBound θ → ∃ y ∈ Set.Icc 0 b,
        (∀ ϑ ∈ D, 1 ≤ M.information θ y c ϑ) ∧
          allocationCost y (M.target θ) = allocationCost x (M.target θ) := by
    intro x hx hxc
    have hxy : ∀ k ≠ s, (if k = s then 0 else x k) = x k := fun k hk ↦ ite_eq_right hk
    refine ⟨fun k ↦ if k = s then 0 else x k, ⟨fun _ ↦ zero_le, fun k ↦ ?_⟩, fun ϑ hϑ ↦ ?_,
      allocationCost_congr hxy⟩
    · by_cases hk : k = s
      · simp [hk]
      · simp only [hk, ite_false, hb]
        refine NNReal.le_toNNReal_of_coe_le ((le_div_iff₀ h0).2 (le_trans ?_ hxc))
        refine le_trans (mul_le_mul_of_nonneg_left (minGap_le (hθ k hk)) (x k).coe_nonneg) ?_
        exact Finset.single_le_sum (f := fun k ↦ (x k : ℝ) * gap (M.target θ) k)
          (fun a _ ↦ mul_nonneg (x a).coe_nonneg gap_nonneg) (Finset.mem_univ k)
    · rw [information_congr hxy]
      exact hx ϑ hϑ
  have hclosed : IsClosed {x : α → ℝ≥0 | ∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun ϑ _ ↦ isClosed_le continuous_const
      ((continuous_information hM θ ϑ).comp (Continuous.prodMk_left c))
  obtain ⟨y₀, hy₀, hyf₀, hyc₀⟩ := hbox x₀ hfeas₀ hcost₀.le
  obtain ⟨x, ⟨hxb, hxf⟩, hmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isMinOn
    ⟨y₀, hy₀, hyf₀⟩ (continuous_allocationCost (M.target θ)).continuousOn
  have hxle : allocationCost x (M.target θ) ≤ M.valueBound θ :=
    (hmin ⟨hy₀, hyf₀⟩).trans (hyc₀.trans hcost₀).le
  have heq : ENNReal.ofReal (allocationCost x (M.target θ)) = M.programme θ D c := by
    refine le_antisymm (le_iInf₂ fun y hy ↦ ENNReal.ofReal_le_ofReal ?_) (iInf₂_le x hxf)
    rcases le_total (allocationCost y (M.target θ)) (M.valueBound θ) with h | h
    · obtain ⟨z, hz, hzf, hzc⟩ := hbox y hy h
      exact (hmin ⟨hz, hzf⟩).trans hzc.le
    · exact hxle.trans h
  exact ⟨heq ▸ ENNReal.ofReal_le_ofReal hxle, x, hxb, hxf, heq⟩

end Attained

/-- [INC-P018, Lemma `lem:value`(b)] Let `θ ∈ Θ_1` and `𝒟 ⊂ 𝓐̄_θ`. The function `W_θ(𝒟; ·)` is
nonincreasing in each coordinate, takes values in `[0, H_θ]`, and is attained at an `x` with
`x_k ≤ H_θ / Δ_min` for every `k ≠ k⋆`. -/
theorem value_attained {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) :
    Antitone (M.programme θ D) ∧ ∀ c : ι → ℝ≥0∞,
      M.programme θ D c ≤ ENNReal.ofReal (M.valueBound θ) ∧
      ∃ x : α → ℝ≥0, (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) ∧
        ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ)) = M.programme θ D c ∧
        ∀ k ≠ bestArm (M.target θ),
          (x k : ℝ) ≤ M.valueBound θ / BatchedBandits.minGap (M.target θ) := by
  refine ⟨StructuredModel.programme_antitone θ D, fun c ↦ ?_⟩
  obtain ⟨h, x, hxb, hxf, hxc⟩ := exists_mem_box_programme_eq hK hM hθ hD c
  refine ⟨h, x, hxf, hxc, fun k _ ↦ ?_⟩
  have h0 : 0 ≤ M.valueBound θ / minGap (M.target θ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg gap_nonneg (by positivity))
      (minGap_pos hK hθ).le
  exact (NNReal.coe_le_coe.2 (hxb.2 k)).trans_eq (Real.coe_toNNReal _ h0)

/-! ### Claim (c) -/

section Linear

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} [Fintype ι]

omit [Nonempty α] in
/-- The cost is linear in the allocation. -/
lemma ofReal_allocationCost_add (ν : Kernel α ℝ) (a b : ℝ≥0) (x y : α → ℝ≥0) :
    ENNReal.ofReal (allocationCost (a • x + b • y) ν) =
      a * ENNReal.ofReal (allocationCost x ν) + b * ENNReal.ofReal (allocationCost y ν) := by
  simp only [ofReal_allocationCost, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ENNReal.coe_add, ENNReal.coe_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The information is linear in the allocation and in the sizes. -/
lemma information_add (θ ϑ : Θ) (a b : ℝ≥0) (x y : α → ℝ≥0) (c c' : ι → ℝ≥0) :
    M.information θ (a • x + b • y) (fun j ↦ ((a • c + b • c') j : ℝ≥0∞)) ϑ =
      a * M.information θ x (fun j ↦ (c j : ℝ≥0∞)) ϑ +
        b * M.information θ y (fun j ↦ (c' j : ℝ≥0∞)) ϑ := by
  classical
  simp only [StructuredModel.information, mul_add, Finset.mul_sum, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ENNReal.coe_add, ENNReal.coe_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
  ring

end Linear

/-- [INC-P018, Lemma `lem:value`(c)] Let `θ ∈ Θ_1` and `𝒟 ⊂ 𝓐̄_θ`. The function `W_θ(𝒟; ·)` is
convex on `[0, ∞)^𝒥` and lower semicontinuous on `[0, ∞]^𝒥`. The sublevel sets are the projections
of closed sets along the compact box of `exists_mem_box_programme_eq`. -/
theorem value_convex {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) :
    ConvexOn ℝ≥0 Set.univ (fun c : ι → ℝ≥0 ↦ M.programme θ D fun j ↦ (c j : ℝ≥0∞)) ∧
      LowerSemicontinuous (M.programme θ D) := by
  constructor
  · refine ⟨convex_univ, fun c _ c' _ a b _ _ hab ↦ ?_⟩
    obtain ⟨-, x, -, hxf, hxc⟩ := exists_mem_box_programme_eq hK hM hθ hD fun j ↦ (c j : ℝ≥0∞)
    obtain ⟨-, y, -, hyf, hyc⟩ := exists_mem_box_programme_eq hK hM hθ hD fun j ↦ (c' j : ℝ≥0∞)
    simp only [ENNReal.smul_def, smul_eq_mul]
    rw [← hxc, ← hyc, ← ofReal_allocationCost_add]
    refine iInf₂_le (a • x + b • y) fun ϑ hϑ ↦ ?_
    rw [information_add]
    calc (1 : ℝ≥0∞) = a * 1 + b * 1 := by rw [mul_one, mul_one]; exact_mod_cast hab.symm
      _ ≤ _ := by gcongr; exacts [hxf ϑ hϑ, hyf ϑ hϑ]
  · refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
    set b : α → ℝ≥0 := fun _ ↦ (M.valueBound θ / minGap (M.target θ)).toNNReal
    have hF : IsClosed {p : Set.Icc 0 b × (ι → ℝ≥0∞) |
        (∀ ϑ ∈ D, 1 ≤ M.information θ p.1 p.2 ϑ) ∧
          ENNReal.ofReal (allocationCost p.1 (M.target θ)) ≤ a} := by
      have hval : Continuous fun p : Set.Icc 0 b × (ι → ℝ≥0∞) ↦ (p.1 : α → ℝ≥0) :=
        continuous_subtypeVal.comp continuous_fst
      rw [Set.ofPred_and]
      refine IsClosed.inter ?_ (isClosed_le (ENNReal.continuous_ofReal.comp
        ((continuous_allocationCost (M.target θ)).comp hval)) continuous_const)
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun ϑ _ ↦ isClosed_le continuous_const
        ((continuous_information hM θ ϑ).comp (hval.prodMk continuous_snd))
    convert isClosedMap_snd_of_compactSpace _ hF using 1
    ext c
    constructor
    · intro hc
      obtain ⟨-, x, hxb, hxf, hxc⟩ := exists_mem_box_programme_eq hK hM hθ hD c
      exact ⟨(⟨x, hxb⟩, c), ⟨hxf, hxc.trans_le hc⟩, rfl⟩
    · rintro ⟨⟨x, c'⟩, ⟨hxf, hxc⟩, rfl⟩
      exact le_trans (iInf₂_le (f := fun (x : α → ℝ≥0) _ ↦
        ENNReal.ofReal (allocationCost x (M.target θ))) (x : α → ℝ≥0) hxf) hxc

end Incognita.P018
