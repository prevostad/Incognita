/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ExactConstant
public import Incognita.P013.GridLimit
public import Incognita.P013.GridUpperBound
public import TauCeti.Order.Filter.ENNReal

/-! # P013: the constants and the regret of the rounded learners

* `grid_optimal_constant` [INC-P013, Corollary `cor:optimal`, consistency and counts]: the learner
  on a fixed grid is consistent (Theorem `thm:main`(i), with `𝒦^(M)_a > 0`), its counts are between
  the lower bound of Proposition `prop:lower` and Theorem `thm:main`(ii), and the constants converge
  by Theorem `thm:main`(iii).
* `grid_optimal_regret` [INC-P013, Corollary `cor:optimal`, regret] and `exact_regret`
  [INC-P013, Corollary `cor:exact`, regret]: the regret is the sum of the counts weighted by the
  gaps, so the bounds on the counts are summed over the arms (`sum_gap_le_liminf_regret`,
  `limsup_regret_le_sum_gap`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-! ### Sums over the arms -/

section Regret

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- [INC-P013, proof of Corollary `cor:exact`] Lower bounds on the counts of the suboptimal arms
give a lower bound on the regret `∑_k Δ_k E_k(T)` divided by `l(T)`. -/
lemma sum_gap_le_liminf_regret (ν : Kernel α ℝ) {E : α → ℕ → ℝ≥0∞} {l : ℕ → ℝ≥0∞} {D : α → ℝ≥0∞}
    (h : ∀ a, (ν a)[id] < bestMean ν → D a ≤ liminf (fun T ↦ E a T / l T) atTop) :
    ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
        ENNReal.ofReal (Bandits.gap ν a) * D a ≤
      liminf (fun T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) * E k T) / l T) atTop := by
  set F := Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν)
  calc _ ≤ ∑ a ∈ F, liminf (fun T ↦ ENNReal.ofReal (Bandits.gap ν a) * (E a T / l T)) atTop :=
        Finset.sum_le_sum fun a ha ↦ by
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          gcongr
          exact h a (Finset.mem_filter.1 ha).2
    _ ≤ liminf (fun T ↦ ∑ a ∈ F, ENNReal.ofReal (Bandits.gap ν a) * (E a T / l T)) atTop :=
        ENNReal.sum_liminf_le_liminf_sum F _
    _ ≤ _ := by
        refine liminf_le_liminf (.of_forall fun T ↦ ?_)
        simp_rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
        exact (Finset.sum_le_sum fun a _ ↦ le_of_eq (by ring)).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- [INC-P013, proof of Corollary `cor:optimal`] Upper bounds on the counts of the suboptimal arms
give an upper bound on the regret `∑_k Δ_k E_k(T)` divided by `l(T)`: the optimal arms have no
gap. -/
lemma limsup_regret_le_sum_gap (ν : Kernel α ℝ) {E : α → ℕ → ℝ≥0∞} {l : ℕ → ℝ≥0∞} {D : α → ℝ≥0∞}
    (h : ∀ a, (ν a)[id] < bestMean ν → limsup (fun T ↦ E a T / l T) atTop ≤ D a) :
    limsup (fun T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) * E k T) / l T) atTop ≤
      ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
        ENNReal.ofReal (Bandits.gap ν a) * D a := by
  have heq : (fun T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) * E k T) / l T) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
        fun T ↦ ENNReal.ofReal (Bandits.gap ν a) * (E a T / l T) := by
    funext T
    simp_rw [Finset.sum_apply, ENNReal.div_eq_inv_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · ring
    · have hgap : ENNReal.ofReal (Bandits.gap ν k) = 0 :=
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (not_lt.1 hk))
      rw [hgap, zero_mul, mul_zero]
  rw [heq]
  refine (Finset.le_sum_of_subadditive (fun u : ℕ → ℝ≥0∞ ↦ limsup u atTop) ?_
    ENNReal.limsup_add_le' _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  · exact (limsup_const (0 : ℝ≥0∞)).le
  · rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    gcongr
    exact h a (Finset.mem_filter.1 ha).2

end Regret

/-! ### The fixed grids -/

/-- [INC-P013, Corollary `cor:optimal`, consistency] The learner on a fixed grid belongs to
`Cons(N')` for all deterministic sizes `N'`: its pulls of a suboptimal arm are `O(log T)`. -/
lemma isConsistentOnSizes_roundedTransfer_const {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ} (hM : 1 ≤ M)
    (N' : ℕ → α → ℕ) :
    IsConsistentOnSizes (unitDriftClass 𝓕 L) N'
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) := by
  intro ν ν' hΘ k hk p hp
  have hν : ν ∈ unitBandits α := hΘ.1
  have hν' : ν' ∈ unitBandits α := hΘ.2.1
  have hd : ∀ k, unitIpm 𝓕 (ν k) (ν' k) < L k := hΘ.2.2
  have := hν.1
  have := hν'.1
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  obtain ⟨hup, hpos⟩ := (grid_upper_bound hK h𝓕 hL hν hν' hi (hd i) hM N' hk).1
  set I := (unitGridKs M (ν k) (bestMean ν))⁻¹
  have hfin : I ≠ ∞ := ENNReal.inv_ne_top.2 hpos.ne'
  have hB : I < ENNReal.ofReal (I.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  have hlim : Tendsto (fun T : ℕ ↦ (I.toReal + 1) * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (I.toReal + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_lt_of_limsup_lt (hup.trans_lt hB), eventually_ge_atTop 3] with T hT hT3
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog,
    ENNReal.ofReal_lt_ofReal_iff'] at hT
  rw [← mul_div_assoc]
  gcongr
  exact ((div_lt_iff₀ hlog).1 hT.1).le

/-- [INC-P013, Proposition `prop:lower`] The lower bound with a rate: if `N'_a(T) / log T → c`,
every learner of `Cons(N')` pulls the suboptimal arm `a` at least `(D_a(c) - o(1)) log T` times. -/
lemma lower_bound_of_tendsto {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {N' : ℕ → α → ℕ}
    {π : TransferAlgorithm α} (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) {c : ℝ}
    (hc : Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c)) :
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)) atTop := by
  have hsup := P002.limsup_div_log_eq_ofReal hc
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun T ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  have h := lower_bound hK h𝓕 hL N' hπ hνν' ha (by rw [hsup]; exact ENNReal.ofReal_lt_top)
  rwa [hsup, ENNReal.toReal_ofReal hc0] at h

/-- [INC-P013, Corollary `cor:optimal`, consistency and counts] The learner on a fixed grid is
consistent, and its number of pulls of a suboptimal arm is asymptotically between `D_a(c_a) log T`
and `D^(M)_a(c_a) log T`, whose constant tends to `D_a(c_a)` as `M → ∞`. -/
theorem grid_optimal_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    (∀ M : ℕ, 1 ≤ M → ∀ N'' : ℕ → α → ℕ, IsConsistentOnSizes (unitDriftClass 𝓕 L) N''
      (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate)) ∧
    ∀ a, (ν a)[id] < bestMean ν →
      let E : ℕ → ℕ → ℝ≥0∞ := fun M T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν'
        (constSize (N' T)) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T)) /
          ENNReal.ofReal (Real.log T)
      (∀ M : ℕ, 1 ≤ M →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a)) ≤ liminf (E M) atTop ∧
        liminf (E M) atTop ≤ limsup (E M) atTop ∧
        limsup (E M) atTop ≤ ENNReal.ofReal
          (unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) (c a))) ∧
      Tendsto (fun M : ℕ ↦ unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) (c a)) atTop
        (𝓝 (unitArmConstant 𝓕 L ν ν' a (c a))) := by
  have hcons (M : ℕ) (hM : 1 ≤ M) (N'' : ℕ → α → ℕ) :=
    isConsistentOnSizes_roundedTransfer_const hK h𝓕 hL hM N''
  refine ⟨hcons, ?_⟩
  intro a ha E
  have hν : ν ∈ unitBandits α := hνν'.1
  have hν' : ν' ∈ unitBandits α := hνν'.2.1
  have := hν.1
  have := hν'.1
  have hc0 : 0 ≤ c a := ge_of_tendsto' (hc a ha) fun T ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  refine ⟨fun M hM ↦ ⟨lower_bound_of_tendsto hK h𝓕 hL (hcons M hM N') hνν' ha (hc a ha),
    liminf_le_limsup, (grid_upper_bound hK h𝓕 hL hν hν' hi (hνν'.2.2 i) hM N' ha).2 (c a) hc0
      (hc a ha)⟩, ?_⟩
  exact ((grid_constant_limit h𝓕 (hL a) (P := ⟨ν a, inferInstance⟩) (P' := ⟨ν' a, inferInstance⟩)
    (mem_unitIntervalLaws_iff.2 (hν.2 a)) (mem_unitIntervalLaws_iff.2 (hν'.2 a)) ha
    (P008.bestMean_le_one hν) rfl).1 (c a) hc0).2

/-- [INC-P013, Corollary `cor:optimal`, regret] Every learner of `Cons(N')` has regret at least
`(𝓡 - o(1)) log T`, and the first-order constant of the regret on the grid `S_M` tends to `𝓡` as
`M → ∞`. -/
theorem grid_optimal_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    let R : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦
      (∑ k, ENNReal.ofReal (Bandits.gap ν k) * ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
    let Rstar : ℝ≥0∞ := ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν a) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a))
    (∀ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π → Rstar ≤ liminf (R π) atTop) ∧
    Tendsto (fun M : ℕ ↦ limsup (R (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate)) atTop) atTop
      (𝓝 Rstar) := by
  intro R Rstar
  obtain ⟨hcons, hcount⟩ := grid_optimal_constant hK h𝓕 hL hνν' N' hc
  have hlow (π : TransferAlgorithm α) (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) :
      Rstar ≤ liminf (R π) atTop :=
    sum_gap_le_liminf_regret ν fun a ha ↦ lower_bound_of_tendsto hK h𝓕 hL hπ hνν' ha (hc a ha)
  refine ⟨hlow, ?_⟩
  -- the constants of the grids tend to `𝓡`
  have hlim : Tendsto (fun M : ℕ ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν a) * ENNReal.ofReal
        (unitGridDriftConstant M 𝓕 (L a) (ν a) (ν' a) (bestMean ν) (c a))) atTop (𝓝 Rstar) :=
    tendsto_finsetSum _ fun a ha ↦ ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (hcount a (Finset.mem_filter.1 ha).2).2) (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (hlow _ (hcons M hM N')).trans liminf_le_limsup
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact limsup_regret_le_sum_gap ν fun a ha ↦ ((hcount a ha).1 M hM).2.2

/-! ### The refined learners -/

/-- [INC-P013, Corollary `cor:exact`, regret] The regret of the refined learners is
`(𝓡 + o(1)) log T`, and `𝓡` is the least `liminf_T R_T / log T` over `Cons(N')`. -/
theorem exact_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hM : IsRoundedSchedule M δ) (N' : ℕ → α → ℕ) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    let R : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦
      (∑ k, ENNReal.ofReal (Bandits.gap ν k) * ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
    let Rstar : ℝ≥0∞ := ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν k) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k (c k))
    Tendsto (R (roundedTransfer 𝓕 L M δ)) atTop (𝓝 Rstar) ∧
    IsLeast {r | ∃ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π ∧ r = liminf (R π) atTop}
      Rstar := by
  intro R Rstar
  obtain ⟨hcons, hcount⟩ := exact_constant hK h𝓕 hL hM N'
  have hlow (π : TransferAlgorithm α) (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) :
      Rstar ≤ liminf (R π) atTop :=
    sum_gap_le_liminf_regret ν fun a ha ↦ lower_bound_of_tendsto hK h𝓕 hL hπ hνν' ha (hc a ha)
  have hup : limsup (R (roundedTransfer 𝓕 L M δ)) atTop ≤ Rstar :=
    limsup_regret_le_sum_gap ν fun a ha ↦ (hcount ν ν' hνν' a ha (c a)
      (ge_of_tendsto' (hc a ha) fun T ↦
        div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)) (hc a ha)).1.limsup_eq.le
  have hlim := tendsto_of_le_liminf_of_limsup_le (hlow _ hcons) hup
  refine ⟨hlim, ⟨_, hcons, hlim.liminf_eq.symm⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact hlow π hπ

end Incognita.P013
