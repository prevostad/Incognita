/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.NoUniformLearner

/-! # P018, `prop:shift`, the assumption and (i): the common shift is regular

In the common-shift model the divergences are `kl` of the means, so an alternative of `θ = (μ, b)`
is a parameter that keeps the mean of the best arm and gives a larger one to another arm. Regularity
is the density condition of `lem:regular`, checked along a segment that starts at the closed
alternative.

## Main statements

* `targetKL_commonShiftModel`, `sourceKL_commonShiftModel` and the conditions under which they are
  zero; `mem_alternatives_commonShiftModel`.
* `shift_regular` [INC-P018, prop:shift, first claim and (i)]. -/

@[expose] public section

open MeasureTheory InformationTheory Bandits Filter Topology Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P018

section Model

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {J : Set α} {μlow bmax : ℝ}

/-- The means of the common-shift model are in `(0, 1)`. -/
lemma mem_Ioo_of_mem_Icc_shift (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : ℝ}
    (hx : x ∈ Set.Icc μlow (1 - μlow)) : x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hμlow.1.trans_le hx.1, by linarith [hx.2, hμlow.1]⟩

/-- The divergence of the arm `k` is `kl(μ_k, μ̃_k)`. -/
lemma targetKL_commonShiftModel (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (k : α)
    (θ ϑ : CommonShiftParam α μlow bmax) :
    (commonShiftModel J μlow bmax).targetKL k θ ϑ =
      LMLExplore.klBer (θ.val.1 k) (ϑ.val.1 k) := by
  have h (θ : CommonShiftParam α μlow bmax) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  rw [commonShiftModel, targetKL_bernoulliSourceModel,
    Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (h θ)),
    Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (h ϑ))]

/-- The divergence of the source `j` is `kl(μ_j + b, μ̃_j + b̃)`. -/
lemma sourceKL_commonShiftModel (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : J)
    (θ ϑ : CommonShiftParam α μlow bmax) :
    (commonShiftModel J μlow bmax).sourceKL j θ ϑ =
      LMLExplore.klBer (θ.val.1 j + θ.val.2) (ϑ.val.1 j + ϑ.val.2) := by
  have h (θ : CommonShiftParam α μlow bmax) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.2.2 j)
  -- the sources are the arms of the model with the roles exchanged
  refine (targetKL_bernoulliSourceModel
    (fun (θ : CommonShiftParam α μlow bmax) (j : J) ↦
      Set.projIcc (0 : ℝ) 1 zero_le_one (θ.val.1 j + θ.val.2))
    (fun θ k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (θ.val.1 k)) j θ ϑ).trans ?_
  rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (h θ)),
    Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (h ϑ))]

lemma targetKL_commonShiftModel_eq_zero_iff (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) {k : α}
    {θ ϑ : CommonShiftParam α μlow bmax} :
    (commonShiftModel J μlow bmax).targetKL k θ ϑ = 0 ↔ ϑ.val.1 k = θ.val.1 k := by
  have h (θ : CommonShiftParam α μlow bmax) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  rw [targetKL_commonShiftModel hμlow, LMLExplore.klBer_eq_zero_iff
    (Set.Ioo_subset_Icc_self (h θ)) (Set.Ioo_subset_Icc_self (h ϑ)), eq_comm]

lemma sourceKL_commonShiftModel_eq_zero_iff (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) {j : J}
    {θ ϑ : CommonShiftParam α μlow bmax} :
    (commonShiftModel J μlow bmax).sourceKL j θ ϑ = 0 ↔
      ϑ.val.1 j + ϑ.val.2 = θ.val.1 j + θ.val.2 := by
  have h (θ : CommonShiftParam α μlow bmax) := mem_Ioo_of_mem_Icc_shift hμlow (θ.property.2.2 j)
  rw [sourceKL_commonShiftModel hμlow, LMLExplore.klBer_eq_zero_iff
    (Set.Ioo_subset_Icc_self (h θ)) (Set.Ioo_subset_Icc_self (h ϑ)), eq_comm]

/-- [INC-P018, prop:shift, first claim] Assumption `ass:model` holds in the common-shift model. -/
lemma hasContinuousDivergences_commonShiftModel (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (commonShiftModel J μlow bmax).HasContinuousDivergences := by
  have h1 (θ : CommonShiftParam α μlow bmax) (k : α) :=
    mem_Ioo_of_mem_Icc_shift hμlow (θ.property.1 k)
  have h2 (θ : CommonShiftParam α μlow bmax) (k : α) :=
    mem_Ioo_of_mem_Icc_shift hμlow (θ.property.2.2 k)
  have e {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
    rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hx)]
  refine hasContinuousDivergences_bernoulliSourceModel (fun k ↦ ?_) (fun j ↦ ?_)
    (fun θ k ↦ ?_) fun θ j ↦ ?_
  · simp only [e (h1 _ k)]; fun_prop
  · simp only [e (h2 _ _)]; fun_prop
  · rw [e (h1 θ k)]; exact h1 θ k
  · rw [e (h2 θ j)]; exact h2 θ j

end Model

section Alternatives

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {J : Set α} {μlow bmax : ℝ} {θ ϑ : CommonShiftParam α μlow bmax}

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The set of the parameters of the common-shift model is compact. -/
lemma compactSpace_commonShiftParam (μlow bmax : ℝ) :
    CompactSpace (CommonShiftParam α μlow bmax) := by
  have h2 : IsClosed {p : (α → ℝ) × ℝ | ∀ k, p.1 k + p.2 ∈ Set.Icc μlow (1 - μlow)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (by fun_prop)
  have hbox : IsCompact
      ((Set.univ.pi fun _ : α ↦ Set.Icc μlow (1 - μlow)) ×ˢ Set.Icc (-bmax) bmax) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  refine (isCompact_iff_compactSpace (s := {p : (α → ℝ) × ℝ | _})).1 ?_
  convert hbox.inter_right h2 using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, and_assoc]

/-- The gaps of the common-shift model. -/
lemma gap_commonShiftModel (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (k : α) :
    gap ((commonShiftModel J μlow bmax).target θ) k =
      θ.val.1 (bestArm ((commonShiftModel J μlow bmax).target θ)) - θ.val.1 k := by
  rw [gap_eq_bestArm_sub, commonShiftModel_target_mean J hμlow.1.le,
    commonShiftModel_target_mean J hμlow.1.le]

/-- The alternatives of the common-shift model keep the mean of the best arm and give a larger one
to another arm. -/
lemma mem_alternatives_commonShiftModel (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) {s : α}
    (hs : s = bestArm ((commonShiftModel J μlow bmax).target θ)) :
    ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ ↔
      ϑ.val.1 s = θ.val.1 s ∧ ∃ a, θ.val.1 s < ϑ.val.1 a := by
  have h : ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ ↔
      ϑ ∈ (commonShiftModel J μlow bmax).suboptimalAt s ∧
        (commonShiftModel J μlow bmax).targetKL s θ ϑ = 0 := by rw [hs]; rfl
  rw [h, mem_suboptimalAt_iff_exists, targetKL_commonShiftModel_eq_zero_iff hμlow, and_comm]
  simp only [commonShiftModel_target_mean J hμlow.1.le]
  exact and_congr_right fun h ↦ by rw [h]

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A parameter is in the closure of `A` if, for small `t > 0`, the point at time `t` of a segment
that starts from it is a parameter of `A`. -/
lemma mem_closure_of_segment {A : Set (CommonShiftParam α μlow bmax)} (δ : α → ℝ) (β : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ ϑ' ∈ A, ϑ'.val = (fun k ↦ ϑ.val.1 k + t * δ k, ϑ.val.2 + t * β)) :
    ϑ ∈ closure A := by
  rw [closure_subtype]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun t : ℝ ↦ ((fun k ↦ ϑ.val.1 k + t * δ k, ϑ.val.2 + t * β) : (α → ℝ) × ℝ)) ?_ ?_
  · have hc : Continuous fun t : ℝ ↦
        ((fun k ↦ ϑ.val.1 k + t * δ k, ϑ.val.2 + t * β) : (α → ℝ) × ℝ) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [h] with t ⟨ϑ', h1, h2⟩
    exact ⟨ϑ', h1, h2⟩

end Alternatives

/-- A strict inequality leaves room for a small increase. -/
lemma eventually_add_lt_of_lt {x y : ℝ} (h : x < y) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t < y := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
  linarith [ht.2]

/-- [INC-P018, Proposition `prop:shift`, first claim and (i)] In the model of a common shift,
Assumption `ass:model` holds. Let `θ = (μ, b) ∈ Θ_1` satisfy `μ_k, μ_k + b ∈ (μlow, 1 - μlow)` for
every `k`, and `|b| < bmax`. If `b - Δ_k ≠ -bmax` for every `k ≠ k⋆`, then `θ` is regular. -/
@[nolint unusedArguments]
theorem shift_regular {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {μlow bmax : ℝ}
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (_hbmax : 0 < bmax) (J : Set α) [Fintype J] :
    (commonShiftModel J μlow bmax).HasContinuousDivergences ∧
      ∀ θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal,
        (∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow)) →
        (∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) → |θ.val.2| < bmax →
        (∀ k ≠ bestArm ((commonShiftModel J μlow bmax).target θ),
          θ.val.2 - gap ((commonShiftModel J μlow bmax).target θ) k ≠ -bmax) →
        (commonShiftModel J μlow bmax).IsRegular θ := by
  classical
  have hM := hasContinuousDivergences_commonShiftModel (J := J) (bmax := bmax) hμlow
  refine ⟨hM, fun θ hθ hμ hμb hb hne ↦ ?_⟩
  have := compactSpace_commonShiftParam (α := α) μlow bmax
  refine (regular_of_dense hK hM hθ).1 fun S ϑ ⟨hϑ, hS⟩ ↦ ?_
  by_cases hA : ϑ ∈ (commonShiftModel J μlow bmax).alternatives θ
  · exact subset_closure ⟨hA, hS⟩
  obtain ⟨a, has, ha⟩ := exists_ne_mean_le_of_mem_closure hM hϑ.1
  have hϑs := (targetKL_commonShiftModel_eq_zero_iff hμlow).1 hϑ.2
  have hgap := hθ a has
  have hnea := hne a has
  rw [gap_commonShiftModel hμlow] at hgap hnea
  simp only [commonShiftModel_target_mean J hμlow.1.le] at ha
  generalize hs : bestArm ((commonShiftModel J μlow bmax).target θ) = s at *
  rw [mem_alternatives_commonShiftModel hμlow hs.symm] at hA
  push Not at hA
  have hle := hA hϑs
  have hSeq (k : α) (hk : k ∈ J) (h : ⟨k, hk⟩ ∈ S) : ϑ.val.1 k + ϑ.val.2 = θ.val.1 k + θ.val.2 :=
    (sourceKL_commonShiftModel_eq_zero_iff hμlow).1 (hS _ h)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hb' := abs_lt.1 hb
  have hϑb := ϑ.property.2.1
  by_cases hcase : (∀ h : a ∈ J, ⟨a, h⟩ ∉ S) ∧ θ.val.1 s + ϑ.val.2 < 1 - μlow
  · -- increase the mean of `a`
    refine mem_closure_of_segment (fun k ↦ if k = a then 1 else 0) 0 ?_
    filter_upwards [hpos, eventually_add_lt_of_lt (hμ s).2, eventually_add_lt_of_lt hcase.2]
      with t ht h1 h2
    refine ⟨⟨_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩, ⟨?_, fun j hj ↦ ?_⟩, rfl⟩
    · dsimp only
      split_ifs <;> constructor <;> linarith [hle k, (ϑ.property.1 k).1, (ϑ.property.1 k).2]
    · simpa using hϑb
    · dsimp only
      split_ifs <;> constructor <;> linarith [hle k, (ϑ.property.2.2 k).1, (ϑ.property.2.2 k).2]
    · rw [mem_alternatives_commonShiftModel hμlow hs.symm]
      refine ⟨by simp [has.symm, hϑs], a, ?_⟩
      simp only [ite_true]
      linarith
    · rw [sourceKL_commonShiftModel_eq_zero_iff hμlow]
      have : (j : α) ≠ a := fun h ↦ hcase.1 (h ▸ j.property) (by convert hj; exact h.symm)
      simpa [this] using hSeq j j.property hj
  · -- decrease the shift, and increase as much the means that must follow
    have hor : (∃ h : a ∈ J, ⟨a, h⟩ ∈ S) ∨ 1 - μlow ≤ θ.val.1 s + ϑ.val.2 := by
      by_contra! h; exact hcase h
    have hsS : ∀ h : s ∈ J, ⟨s, h⟩ ∉ S := fun h h' ↦ by
      have h1 := hSeq s h h'
      rcases hor with ⟨h2, h3⟩ | h2
      · linarith [hSeq a h2 h3]
      · linarith [(hμb s).2]
    have hblow : -bmax < ϑ.val.2 := by
      rcases hor with ⟨h2, h3⟩ | h2
      · exact lt_of_le_of_ne hϑb.1 fun h ↦ hnea (by linarith [hSeq a h2 h3, hle a])
      · linarith [(hμb s).2]
    have hslow : μlow < ϑ.val.1 s + ϑ.val.2 := by
      rcases hor with ⟨h2, h3⟩ | h2
      · linarith [hSeq a h2 h3, (hμb a).1, hle a]
      · linarith [hμlow.2]
    set P : α → Prop := fun k ↦ (∃ h : k ∈ J, ⟨k, h⟩ ∈ S) ∨ k = a ∨
      (k ≠ s ∧ ϑ.val.1 k + ϑ.val.2 = μlow) with hP
    have hPs : ¬ P s := by
      rintro (⟨h, h'⟩ | h | h)
      exacts [hsS h h', has h.symm, h.1 rfl]
    have hlow (k : α) (hk : ¬ P k) : μlow < ϑ.val.1 k + ϑ.val.2 := by
      by_cases hks : k = s
      · exact hks ▸ hslow
      · exact lt_of_le_of_ne (ϑ.property.2.2 k).1 fun h ↦ hk (.inr (.inr ⟨hks, h.symm⟩))
    have hroom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ¬ P k → μlow + t < ϑ.val.1 k + ϑ.val.2 :=
      eventually_all.2 fun k ↦ by
        by_cases hk : P k
        · exact .of_forall fun _ h ↦ absurd hk h
        · exact (eventually_add_lt_of_lt (hlow k hk)).mono fun _ h _ ↦ h
    refine mem_closure_of_segment (fun k ↦ if P k then 1 else 0) (-1) ?_
    filter_upwards [hpos, eventually_add_lt_of_lt (hμ s).2, eventually_add_lt_of_lt hblow, hroom]
      with t ht h1 h2 h3
    refine ⟨⟨_, fun k ↦ ?_, by constructor <;> dsimp only <;> linarith [hϑb.2], fun k ↦ ?_⟩,
      ⟨?_, fun j hj ↦ ?_⟩, rfl⟩
    · dsimp only
      split_ifs <;> constructor <;> linarith [hle k, (ϑ.property.1 k).1, (ϑ.property.1 k).2]
    · have h4 := ϑ.property.2.2 k
      dsimp only
      split_ifs with hk
      · constructor <;> linarith [h4.1, h4.2]
      · constructor <;> linarith [h4.1, h4.2, h3 k hk]
    · rw [mem_alternatives_commonShiftModel hμlow hs.symm]
      refine ⟨by simp [hPs, hϑs], a, ?_⟩
      have : P a := .inr (.inl rfl)
      simp only [this, ite_true]
      linarith
    · rw [sourceKL_commonShiftModel_eq_zero_iff hμlow]
      have : P j := .inl ⟨j.property, hj⟩
      simp only [this, ite_true]
      linarith [hSeq j j.property hj]

end Incognita.P018
