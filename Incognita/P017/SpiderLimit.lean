/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.TieDuration

/-! # Paths that are close to a spider

Tools for [INC-P017, Lemma `lem:minimal`]. A path `χ` of the rewards is an *almost spider*, up to
`ε`, when on every interval `[r, r']` of times either the means of the arms are equal up to `ε` at
some time, or one arm `j` has the largest mean, up to `ε`, and the rewards of the other arms are
constant.

* `isClosed_almostSpider`: for each `ε`, these paths form a closed set, so that the property passes
  to the weak limits.
* `exists_leader_of_no_tie`: on an interval without a tie, a path that is an almost spider for every
  `ε > 0` has one leader.
* `exists_leg_of_no_tie`, `isSpider_path`: such a path has the properties (S1) and (S2) of
  [INC-P017, Definition `def:spider`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- The almost spiders, up to `ε`, form a closed set of paths. -/
lemma isClosed_almostSpider {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : α → E) (J : Finset α) (ε : ℝ) :
    IsClosed {q : Omega α | ∀ r r' : I, r ≤ r' →
      (∃ s ∈ Set.Icc r r', ∀ j ∈ J, ∀ k ∈ J, |⟪v j - v k, ∑ l, q.1 s l • v l⟫_ℝ| ≤ ε) ∨
      ∃ j ∈ J, (∀ k ∈ J, ∀ s ∈ Set.Icc r r', -ε ≤ ⟪v j - v k, ∑ l, q.1 s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', q.1 s k = q.1 s' k} := by
  simp only [Set.ofPred_forall, Set.ofPred_or]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun r' ↦ isClosed_iInter fun _ ↦ .union ?_ ?_
  · have h : {q : Omega α | ∃ s ∈ Set.Icc r r', ∀ j ∈ J, ∀ k ∈ J,
        |⟪v j - v k, ∑ l, q.1 s l • v l⟫_ℝ| ≤ ε} = Prod.fst '' {p : Omega α × I |
          p.2 ∈ Set.Icc r r' ∧ ∀ j ∈ J, ∀ k ∈ J, |⟪v j - v k, ∑ l, p.1.1 p.2 l • v l⟫_ℝ| ≤ ε} := by
      ext q; simp
    rw [h]
    refine isClosedMap_fst_of_compactSpace _ ?_
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_Icc.preimage continuous_snd).inter ?_
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
  · have h : {q : Omega α | ∃ j ∈ J, (∀ k ∈ J, ∀ s ∈ Set.Icc r r',
        -ε ≤ ⟪v j - v k, ∑ l, q.1 s l • v l⟫_ℝ) ∧
          ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', q.1 s k = q.1 s' k} =
        ⋃ j ∈ J, {q | (∀ k ∈ J, ∀ s ∈ Set.Icc r r', -ε ≤ ⟪v j - v k, ∑ l, q.1 s l • v l⟫_ℝ) ∧
          ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', q.1 s k = q.1 s' k} := by
      ext q; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [h]
    refine J.finite_toSet.isClosed_biUnion fun j _ ↦ ?_
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ ?_
    · exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦
        isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun s' ↦ isClosed_iInter fun _ ↦
          isClosed_eq (by fun_prop) (by fun_prop)

section Path

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {w : ι → ℝ} {χ : C(I, ι → ℝ)} [Fintype ι]

/-- **The limit `ε → 0`**: on an interval without a tie, a path that is an almost spider for every
`ε > 0` has one leader, and the rewards of the other arms are constant. -/
lemma exists_leader_of_no_tie (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (h : ∀ ε : ℝ, 0 < ε → ∀ r r' : I, r ≤ r' →
      (∃ s ∈ Set.Icc r r', ∀ j k, |⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ| ≤ ε) ∨
      ∃ j, (∀ k, ∀ s ∈ Set.Icc r r', -ε ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', χ s k = χ s' k)
    {r r' : I} (hr : r ≤ r') (hne : ∀ s ∈ Set.Icc r r', χ s ∉ Submodule.span ℝ {w}) :
    ∃ j, (∀ k, ∀ s ∈ Set.Icc r r', 0 ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
      ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', χ s k = χ s' k := by
  let f : I → ℝ := fun s ↦ ∑ j, ∑ k, |⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ|
  have hf : Continuous f := by fun_prop
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hr) hf.continuousOn
  have h0 : 0 < f s₀ := by
    refine (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _).lt_of_ne fun h1 ↦
      hne s₀ hs₀ (mem_span_of_inner_sub_eq_zero hv hw fun j k ↦ ?_)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      abs_nonneg _).1 h1.symm j (Finset.mem_univ j)
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).1 h2 k
      (Finset.mem_univ k))
  set N : ℝ := Fintype.card ι * Fintype.card ι
  have hN : 0 ≤ N := by positivity
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ j,
      (∀ k, ∀ s ∈ Set.Icc r r', -ε ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', χ s k = χ s' k := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < f s₀ / (N + 1) by positivity)] with ε hε
    refine (h ε hε.1 r r' hr).resolve_left fun ⟨s, hs, h1⟩ ↦ ?_
    have h2 : f s ≤ N * ε :=
      (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ h1 j k).trans_eq (by
        simp [N, mul_assoc])
    have h3 := (lt_div_iff₀ (by positivity)).1 hε.2
    have h4 : f s₀ ≤ f s := hmin hs
    nlinarith [hε.1]
  obtain ⟨j, hj⟩ := frequently_exists.1 hev.frequently
  refine ⟨j, fun k s hs ↦ le_of_not_gt fun hlt ↦ ?_, hj.exists.choose_spec.2⟩
  obtain ⟨ε, h1, h2⟩ := (hj.and_eventually (Ioo_mem_nhdsGT (neg_pos.2 hlt))).exists
  linarith [h1.1 k s hs, h2.2]

variable [DecidableEq ι]

/-- **After the last tie** [INC-P017, proof of Lemma `lem:minimal`, Steps 2 and 3]: a path that
starts at a tie is on the leg of one arm during every interval without a tie. -/
lemma exists_leg_of_no_tie (hw : IsLocalWeights v w) (h0 : χ 0 ∈ Submodule.span ℝ {w})
    (h : ∀ r r' : I, r ≤ r' → (∀ s ∈ Set.Icc r r', χ s ∉ Submodule.span ℝ {w}) →
      ∃ j, (∀ k, ∀ s ∈ Set.Icc r r', 0 ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', χ s k = χ s' k)
    {a a' : I} (ha : a ≤ a') (hne : ∀ s ∈ Set.Icc a a', χ s ∉ Submodule.span ℝ {w}) :
    ∃ j, (∀ s ∈ Set.Icc a a', χ s ∈ spiderLeg v w j) ∧
      ∀ k, k ≠ j → ∀ s ∈ Set.Icc a a', ∀ s' ∈ Set.Icc a a', χ s k = χ s' k := by
  -- the last tie `b`
  set T : Set I := {r | r ≤ a ∧ χ r ∈ Submodule.span ℝ {w}}
  have hT : IsClosed T := by
    simp only [T, Set.ofPred_and]
    exact (isClosed_le continuous_id continuous_const).inter
      ((Submodule.isClosed_of_finiteDimensional _).preimage χ.continuous)
  obtain ⟨hba, hb⟩ := hT.csSup_mem ⟨0, unitInterval.nonneg', h0⟩ (OrderTop.bddAbove _)
  set b := sSup T
  have hab : b < a := hba.lt_of_ne fun h1 ↦ hne a ⟨le_rfl, ha⟩ (h1 ▸ hb)
  have hev : ∀ᶠ r in 𝓝[>] b, ∃ j, r ≤ a ∧
      (∀ k, ∀ s ∈ Set.Icc r a', 0 ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r a', ∀ s' ∈ Set.Icc r a', χ s k = χ s' k := by
    filter_upwards [Ioc_mem_nhdsGT hab] with r hr
    obtain ⟨j, hj⟩ := h r a' (hr.2.trans ha) fun s hs hs' ↦ by
      rcases le_total s a with h1 | h1
      · exact (hr.1.trans_le hs.1).not_ge (le_sSup ⟨h1, hs'⟩)
      · exact hne s ⟨h1, hs.2⟩ hs'
    exact ⟨j, hr.2, hj⟩
  have : (𝓝[>] b).NeBot := nhdsGT_neBot_of_exists_gt ⟨a, hab⟩
  obtain ⟨j, hj⟩ := frequently_exists.1 hev.frequently
  have hconst : ∀ k, k ≠ j → ∀ s, b < s → s ≤ a' → χ s k = χ a k := fun k hk s hs hsa ↦ by
    obtain ⟨r, ⟨h1, -, h2⟩, h3⟩ := (hj.and_eventually (Ioo_mem_nhdsGT hs)).exists
    exact h2 k hk s ⟨h3.2.le, hsa⟩ a ⟨h1, ha⟩
  have hconst' : ∀ k, k ≠ j → χ b k = χ a k := fun k hk ↦ by
    have h1 : Continuous fun s ↦ χ s k := by fun_prop
    refine tendsto_nhds_unique (h1.continuousWithinAt (s := Set.Ioi b) (x := b))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT hab] with s hs using (hconst k hk s hs.1 (hs.2.trans ha)).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
  obtain ⟨r, h1, h2, -⟩ := hj.exists
  refine ⟨j, fun s hs ↦ ?_, fun k hk s hs s' hs' ↦
    (hconst k hk s (hab.trans_le hs.1) hs.2).trans (hconst k hk s' (hab.trans_le hs'.1) hs'.2).symm⟩
  have hχ : χ s = c • w + (χ s j - c * w j) • Pi.single j 1 := by
    funext l
    rcases eq_or_ne l j with rfl | hl
    · simp
    · have h3 := congrFun hc l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
        add_zero] at h3 ⊢
      rw [h3, hconst' l hl, hconst l hl s (hab.trans_le hs.1) hs.2]
  refine ⟨-c, χ s j - c * w j, by rw [neg_neg]; exact hχ, fun k ↦ ?_⟩
  have h3 := h2 k s ⟨h1.trans hs.1, hs.2⟩
  have h4 : ∑ l, χ s l • v l = c • ∑ l, w l • v l + (χ s j - c * w j) • v j := by
    conv_lhs => rw [hχ]
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, Pi.single_apply]
  have h5 : ⟪v j - v k, ∑ l, w l • v l⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right, hw.inner_eq, hw.inner_eq, sub_self]
  rwa [h4, inner_add_right, inner_smul_right, inner_smul_right, h5, mul_zero, zero_add] at h3

/-- **A path that is an almost spider for every `ε > 0` is that of a spider**: it has the properties
(S1) and (S2) of [INC-P017, Definition `def:spider`]. -/
lemma isSpider_path [Nonempty ι] (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (h0 : χ 0 = 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ r r' : I, r ≤ r' →
      (∃ s ∈ Set.Icc r r', ∀ j k, |⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ| ≤ ε) ∨
      ∃ j, (∀ k, ∀ s ∈ Set.Icc r r', -ε ≤ ⟪v j - v k, ∑ l, χ s l • v l⟫_ℝ) ∧
        ∀ k, k ≠ j → ∀ s ∈ Set.Icc r r', ∀ s' ∈ Set.Icc r r', χ s k = χ s' k) :
    (∀ s : I, ∃ j, χ s ∈ spiderLeg v w j) ∧
      ∀ A : Set I, A.OrdConnected → (∀ s ∈ A, χ s ∉ Submodule.span ℝ {w}) →
        ∃ j, (∀ s ∈ A, χ s ∈ spiderLeg v w j) ∧ ∀ k ≠ j, ∀ s ∈ A, ∀ t ∈ A, χ s k = χ t k := by
  have key := fun {a a' : I} ↦ exists_leg_of_no_tie (a := a) (a' := a') hw
    (h0 ▸ Submodule.zero_mem _) fun r r' hr ↦ exists_leader_of_no_tie hv hw h hr
  have h1 : ∀ s : I, ∃ j, χ s ∈ spiderLeg v w j := fun s ↦ by
    by_cases hs : χ s ∈ Submodule.span ℝ {w}
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hs
      exact ⟨Classical.arbitrary ι, hc ▸ smul_mem_spiderLeg v w c _⟩
    · obtain ⟨j, hj, -⟩ := key (le_refl s) fun t ht ↦ by rwa [le_antisymm ht.2 ht.1]
      exact ⟨j, hj s ⟨le_rfl, le_rfl⟩⟩
  refine ⟨h1, fun A hA hne ↦ ?_⟩
  by_cases hmove : ∃ j, ∃ s ∈ A, ∃ t ∈ A, χ s j ≠ χ t j
  · -- the arm whose rewards move is the same for all the intervals contained in `A`
    obtain ⟨j, s, hs, t, ht, hst⟩ := hmove
    have h2 : ∀ x ∈ A, ∀ y ∈ A, χ x ∈ spiderLeg v w j ∧ ∀ k ≠ j, χ x k = χ y k := by
      intro x hx y hy
      have hmin : ∀ {a b}, a ∈ A → b ∈ A → min a b ∈ A := fun {a b} ha hb ↦ by
        rcases min_choice a b with h3 | h3 <;> rwa [h3]
      have hmax : ∀ {a b}, a ∈ A → b ∈ A → max a b ∈ A := fun {a b} ha hb ↦ by
        rcases max_choice a b with h3 | h3 <;> rwa [h3]
      obtain ⟨i, h3, h4⟩ := key (a := min (min s t) (min x y)) (a' := max (max s t) (max x y))
        (by simp) fun z hz ↦ hne z (hA.out (hmin (hmin hs ht) (hmin hx hy))
          (hmax (hmax hs ht) (hmax hx hy)) hz)
      have h5 : j = i := by
        by_contra hji
        exact hst (h4 j hji s (by simp) t (by simp))
      subst h5
      exact ⟨h3 x (by simp), fun k hk ↦ h4 k hk x (by simp) y (by simp)⟩
    exact ⟨j, fun x hx ↦ (h2 x hx x hx).1, fun k hk x hx y hy ↦ (h2 x hx y hy).2 k hk⟩
  · push Not at hmove
    rcases A.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact ⟨Classical.arbitrary ι, by simp, by simp⟩
    · obtain ⟨j, hj⟩ := h1 s
      exact ⟨j, fun t ht ↦ (funext fun k ↦ hmove k t ht s hs : χ t = χ s) ▸ hj,
        fun k _ x hx y hy ↦ hmove k x hx y hy⟩

end Path

end Incognita.P017
