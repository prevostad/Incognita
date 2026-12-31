/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Prefix
public import Incognita.P011.VirtualModel
public import Incognita.P014.PriceLower
public import Incognita.P014.Units

/-! # P014, `thm:horizon`(i): the lower bound for a learner that sees a horizon

Proofs of the frozen statements `Incognita.P014.horizon_lower_long_batches` (the text after
[INC-P014, Theorem `thm:horizon`]: the lower bound on the class `𝒢_X`) and
`Incognita.P014.horizon_lower` [INC-P014, Theorem `thm:horizon`(i)], which follows from it.

The grids are those of `exists_powGrid`, `log t_{ℓ+1} ≈ x_ℓ log t_ℓ`, with exponents in `[1, X]`.
Let `p = min(X, Y)` and `p' = Y / p`, so that `p p' = Y`. The exponents are `p, p', p, p', …`,
except at the ranks of a set `S`, where they are `X`: from an even rank `ℓ`, the exponents `p, p'`
are the paper's short continuation of `t_ℓ` and `X, X` the long one, both with no other end in
`(t_ℓ, t_ℓ^Y]` than a common one. The set `S` is the limit of the stages (`exists_set_frequently`).
The paper doubles the time between two short continuations; here they follow one another. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- Two grids with the same ends up to the rank `N` and the following ones larger than `B` have the
same ends in `[0, B]`: `P011.range_inter_Iio_eq` for a real bound. -/
lemma mem_range_iff_of_t_eq {K N : ℕ} {g g' : Grid K} {B : ℝ} (h : ∀ j ≤ N, g.t j = g'.t j)
    (hB : B < g.t (N + 1)) (hB' : B < g'.t (N + 1)) {u : ℕ} (hu : (u : ℝ) ≤ B) :
    u ∈ Set.range g.t ↔ u ∈ Set.range g'.t := by
  have hB0 : 0 ≤ B := (Nat.cast_nonneg u).trans hu
  have h1 := Set.ext_iff.1 (P011.range_inter_Iio_eq h ((Nat.floor_lt hB0).2 hB)
    ((Nat.floor_lt hB0).2 hB')) u
  have h2 : u ∈ Set.Iio (⌊B⌋₊ + 1) := Nat.lt_succ_of_le (Nat.le_floor hu)
  exact ⟨fun h3 ↦ (h1.1 ⟨h3, h2⟩).1, fun h3 ↦ (h1.2 ⟨h3, h2⟩).1⟩

section Counts

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- `ϱ_{ν,a}(Π, X) ≤ ϱ°_{ν,a}(Π, X)`: the class `𝒢°_X` contains `𝒢_X`, where the two benchmarks are
equal at large ranks. -/
lemma priceFactor_le_groupPriceFactor (π : Grid (Fintype.card α) → Algorithm Unit α ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (X : ℝ) :
    priceFactor π ν a X ≤ groupPriceFactor π ν a X := by
  refine iSup₂_le fun g hg ↦ le_iSup₂_of_le g (gridClass_subset_groupedGridClass _ X hg)
    (limsup_congr ?_).le
  filter_upwards [eventually_longEnd_groupIndex_add_two hg] with ℓ hℓ
  rw [hℓ]

/-- On a grid of `𝒢_X`, if the factor over `𝒢_X` is less than `q`: for large `ℓ`,
`𝒦_a E[N_a(t_ℓ)]` is at most `q log t_{ℓ+2}`, and larger than `b log t_{ℓ+2}` if `b < 1`
(`main_lower`). -/
lemma eventually_count_mem_of_priceFactor_lt (hK : 2 ≤ Fintype.card α) {X q : ℝ} (hX : 1 ≤ X)
    {π : Grid (Fintype.card α) → Algorithm Unit α ℝ} (hb : ∀ g, IsBatched (π g) g)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (h : priceFactor π ν a X < ENNReal.ofReal q) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) {b : ℝ} (hb1 : b < 1) :
    ∀ᶠ ℓ in atTop,
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
        ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) ≤
          q * g.logEnd (ℓ + 2) ∧
      b * g.logEnd (ℓ + 2) < (LMLExplore.Bandits.dInf unitLaws (ν a)
        (⨆ b, ∫ y, id y ∂(ν b))).toReal *
          ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν)) := by
  have hd := P000.toReal_dInf_pos hν ha
  have hratio : ∃ Y : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ Y := ⟨X + 1,
    (eventually_lt_of_limsup_lt (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))).mono
      fun _ hℓ ↦ (EReal.coe_lt_coe_iff.1 hℓ).le⟩
  obtain ⟨C, -, hC⟩ := exists_count_le_of_priceFactor_lt_top hν ha hX (h.trans_le le_top) hg
  filter_upwards [eventually_count_le_of_priceFactor_lt h hg,
    main_lower hK g hratio (π g) (hb g) (hc g hg) ν hν ha ⟨C, hC⟩ _
      (div_lt_div_of_pos_right hb1 hd)] with ℓ h1 h2
  refine ⟨h1, ?_⟩
  have h4 := (lt_div_iff₀ (g.logEnd_pos (ℓ := ℓ + 2) (by omega))).1 h2
  rwa [div_mul_eq_mul_div, div_lt_iff₀' hd] at h4

/-- On a grid of `𝒢_X`, if the factor over `𝒢°_X` is less than `q`: for large `ℓ`,
`𝒦_a E[N_a(t_ℓ)]` is at most `q log t_{ℓ+2}`, and larger than `b log t_{ℓ+2}` if `b < 1`. -/
lemma eventually_count_mem_of_gridClass (hK : 2 ≤ Fintype.card α) {X q : ℝ}
    {π : Grid (Fintype.card α) → Algorithm Unit α ℝ} (hb : ∀ g, IsBatched (π g) g)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (h : groupPriceFactor π ν a X < ENNReal.ofReal q) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) {b : ℝ} (hb1 : b < 1) :
    ∀ᶠ ℓ in atTop,
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
        ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) ≤
          q * g.logEnd (ℓ + 2) ∧
      b * g.logEnd (ℓ + 2) < (LMLExplore.Bandits.dInf unitLaws (ν a)
        (⨆ b, ∫ y, id y ∂(ν b))).toReal *
          ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν)) := by
  have hX : 1 ≤ X := EReal.coe_le_coe_iff.1 ((le_limsup_of_frequently_le
    (Frequently.of_forall fun ℓ ↦ EReal.coe_le_coe_iff.2 (g.one_le_ratio ℓ))).trans hg.1)
  exact eventually_count_mem_of_priceFactor_lt hK hX hb
    (fun g hg ↦ hc g (gridClass_subset_groupedGridClass _ X hg)) hν ha
    ((priceFactor_le_groupPriceFactor π ν a X).trans_lt h) hg hb1

omit [Fintype α] in
/-- A learner that sees up to the power `Y` has the same expected counts at `t_ℓ` on two grids with
the same ends in `[0, t_ℓ^Y]`. -/
lemma integral_pullCount_eq_of_seesUpToPower {K : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    {π : Grid K → Algorithm Unit α ℝ} (hπ : SeesUpToPower Y π) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (a : α) {g g' : Grid K} {t : ℕ}
    (h : ∀ u : ℕ, (u : ℝ) ≤ (t : ℝ) ^ Y → (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) :
    ∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) =
      ∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure (π g') (Environment.bandit ν)) :=
  P011.integral_pullCount_eq_of_policy_eq _ (fun n hn ↦ hπ.policy_eq g g' n fun u _ hu ↦ h u
    (hu.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hY))) a

end Counts

/-- **The price of a horizon, lower bound on the grids with long batches** [INC-P014, Theorem
`thm:horizon`, the paragraph "Interpretation" after it]: the grids of the proof of (i) are in
`𝒢_X`. -/
theorem horizon_lower_long_batches {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : SeesUpToPower Y π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ priceFactor π ν a X := by
  classical
  by_contra hne
  obtain ⟨q, hq0, hq, hqX⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
  replace hqX := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).1 hqX
  obtain ⟨G, hdbl, -, hpow, hlog, hagree⟩ := exists_powGrid (Fintype.card α)
  have hmem {x : ℕ → ℝ} (h1 : ∀ ℓ, 1 ≤ x ℓ) (h2 : ∀ ℓ, x ℓ ≤ X) :
      G x ∈ gridClass (Fintype.card α) X := by
    refine mem_gridClass_of_doubling (hdbl x) ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact (hlog x ℓ hℓ (h1 ℓ)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (h2 ℓ) ((G x).logEnd_nonneg ℓ)) _)
  have hcount {x : ℕ → ℝ} (h1 : ∀ ℓ, 1 ≤ x ℓ) (h2 : ∀ ℓ, x ℓ ≤ X) {b : ℝ} (hb : b < 1) :=
    eventually_count_mem_of_priceFactor_lt hK hX hπ.isBatched hc hν ha hq (hmem h1 h2) hb
  -- the factor is at least `1`
  rcases lt_or_ge q 1 with hq1 | hq1
  · obtain ⟨ℓ, h1, h2⟩ := (hcount (x := fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ hX) hq1).exists
    exact absurd h2 (not_lt.2 h1)
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hqY : q * Y < X ^ 2 :=
    (lt_div_iff₀ hY0).1 ((lt_max_iff.1 hqX).resolve_left (not_lt.2 hq1))
  have hYX : Y < X ^ 2 := (le_mul_of_one_le_left hY0.le hq1).trans_lt hqY
  -- the exponents of the short continuation
  obtain ⟨p, p', hp1, hpX, hp'1, hp'X, hpp, hcase⟩ : ∃ p p' : ℝ, 1 ≤ p ∧ p ≤ X ∧ 1 ≤ p' ∧ p' ≤ X ∧
      p * p' = Y ∧ (p = X ∨ p = Y) := by
    rcases le_total X Y with h | h
    · refine ⟨X, Y / X, hX, le_rfl, (one_le_div hX0).2 h, (div_le_iff₀ hX0).2 ?_,
        mul_div_cancel₀ _ hX0.ne', Or.inl rfl⟩
      rw [← sq]
      exact hYX.le
    · exact ⟨Y, 1, hY, h, le_rfl, hX, mul_one Y, Or.inr rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Set ℕ → ℕ → ℝ, ∀ S ℓ, x S ℓ = if ℓ ∈ S then X else
      if Even ℓ then p else p' := ⟨_, fun _ _ ↦ rfl⟩
  have hx1 (S : Set ℕ) (ℓ : ℕ) : 1 ≤ x S ℓ := by rw [hx]; split_ifs <;> assumption
  have hxX (S : Set ℕ) (ℓ : ℕ) : x S ℓ ≤ X := by
    rw [hx]; split_ifs
    exacts [le_rfl, hpX, hp'X]
  have hxp {S : Set ℕ} {ℓ : ℕ} (h : Even ℓ) : p ≤ x S ℓ ∧ p' ≤ x S (ℓ + 1) := by
    rw [hx, hx, ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h.add_one)]
    constructor <;> split_ifs <;> first | assumption | exact le_rfl
  -- the stages
  obtain ⟨S, hS⟩ := exists_set_frequently zero_le_one (P := fun A ℓ ↦ Even ℓ ∧
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      ∫ ω, (pullCount IT.action a ((G (x A)).t ℓ) ω : ℝ)
        ∂(trajMeasure (π (G (x A))) (Environment.bandit ν)) ≤ q * (G (x A)).logEnd (ℓ + 2))
    fun A ↦ Nat.frequently_even.and_eventually
      ((hcount (hx1 A) (hxX A) zero_lt_one).mono fun _ h ↦ h.1)
  obtain ⟨b, hb1, hb2⟩ := exists_between ((div_lt_one (by positivity)).2 hqY)
  have hb0 : 0 < b := (div_nonneg (by positivity) (sq_nonneg X)).trans_lt hb1
  obtain ⟨ℓ, ⟨A, ⟨heven, h1⟩, hA, hSA, hSX⟩, ⟨-, h2⟩, h3, hℓ⟩ := (hS.and_eventually
    ((hcount (hx1 S) (hxX S) hb2).and
      (((G (x S)).tendsto_logEnd_atTop.const_mul_atTop (sub_pos.2 ((div_lt_iff₀
        (by positivity)).1 hb1))).eventually_gt_atTop (q * ((1 + p') * Real.log 2)) |>.and
          (eventually_ge_atTop 1)))).exists
  have hxA (j : ℕ) (hj : j < ℓ) : x S j = x A j := by
    rw [hx, hx]
    by_cases h : j ∈ S
    · rw [ite_eq_left h, ite_eq_left (Finset.mem_coe.2 ((hSA j hj).1 h))]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((hSA j hj).2 (Finset.mem_coe.1 h'))]
  have ht := hagree _ _ ℓ hxA
  have hu : (1 : ℝ) ≤ (G (x S)).t ℓ := by
    exact_mod_cast ((G (x S)).two_le_t hℓ).trans' one_le_two
  -- the two grids have the same ends in `[0, t_ℓ^Y]`
  have hrange (u : ℕ) (hu' : (u : ℝ) ≤ ((G (x S)).t ℓ : ℝ) ^ Y) :
      u ∈ Set.range (G (x S)).t ↔ u ∈ Set.range (G (x A)).t := by
    rcases hcase with h | h
    · -- `X ≤ Y`: the next end is the same, the second one is larger than `t_ℓ^Y`
      have ht' : ∀ j ≤ ℓ + 1, (G (x S)).t j = (G (x A)).t j :=
        hagree _ _ (ℓ + 1) fun j hj ↦ by
          rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
          · rw [hx, hx, ite_eq_left heven, h, ite_self, ite_self]
          · exact hxA j hj
      have hbig (T : Set ℕ) (hT : (G (x S)).t ℓ = (G (x T)).t ℓ) :
          ((G (x S)).t ℓ : ℝ) ^ Y < (G (x T)).t (ℓ + 1 + 1) := by
        rw [hT] at hu ⊢
        have h4 := (Real.rpow_le_rpow_of_exponent_le hu (hxp (S := T) heven).1).trans
          (hpow (x T) ℓ hℓ).le
        have h5 : (1 : ℝ) ≤ (G (x T)).t (ℓ + 1) := h4.trans' (Real.one_le_rpow hu (by linarith))
        calc _ = (((G (x T)).t ℓ : ℝ) ^ p) ^ p' := by rw [← Real.rpow_mul (by linarith), hpp]
          _ ≤ ((G (x T)).t (ℓ + 1) : ℝ) ^ p' :=
            Real.rpow_le_rpow (by positivity) h4 (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h5 (hxp heven).2
          _ < _ := hpow (x T) (ℓ + 1) (by omega)
      exact mem_range_iff_of_t_eq ht' (hbig S rfl) (hbig A (ht ℓ le_rfl)) hu'
    · -- `Y < X`: the next ends are larger than `t_ℓ^Y`
      have hbig (T : Set ℕ) (hT : (G (x S)).t ℓ = (G (x T)).t ℓ) :
          ((G (x S)).t ℓ : ℝ) ^ Y < (G (x T)).t (ℓ + 1) := by
        rw [hT] at hu ⊢
        exact (Real.rpow_le_rpow_of_exponent_le hu (h ▸ (hxp heven).1)).trans_lt (hpow (x T) ℓ hℓ)
      exact mem_range_iff_of_t_eq ht (hbig S rfl) (hbig A (ht ℓ le_rfl)) hu'
  rw [← ht ℓ le_rfl, ← integral_pullCount_eq_of_seesUpToPower hY0.le hπ ν a hrange] at h1
  -- the benchmark on the grid of the stage, and on the limit grid
  have hnot (j : ℕ) (hj : ℓ ≤ j) : j ∉ (A : Set ℕ) := fun h ↦ absurd (hA j h) (not_lt.2 hj)
  have h4 : (G (x A)).logEnd (ℓ + 2) ≤ (1 + p') * Real.log 2 + Y * (G (x S)).logEnd ℓ := by
    have h5 := hlog (x A) ℓ hℓ (hx1 A ℓ)
    have h6 := hlog (x A) (ℓ + 1) (by omega) (hx1 A _)
    rw [hx, ite_eq_right (hnot _ le_rfl), ite_eq_left heven] at h5
    rw [hx, ite_eq_right (hnot _ (Nat.le_succ ℓ)),
      ite_eq_right (Nat.not_even_iff_odd.2 heven.add_one)] at h6
    rw [← Grid.logEnd_eq_of_t_eq ht le_rfl] at h5
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ p' by linarith)
    calc _ ≤ Real.log 2 + p' * (Real.log 2 + p * (G (x S)).logEnd ℓ) := h6.trans (by linarith)
      _ = _ := by rw [← hpp]; ring
  have h5 : X ^ 2 * (G (x S)).logEnd ℓ ≤ (G (x S)).logEnd (ℓ + 2) := by
    have h6 (j : ℕ) (hj : 1 ≤ j) (hjS : j ∈ S) :
        X * (G (x S)).logEnd j ≤ (G (x S)).logEnd (j + 1) := by
      have h7 := hpow (x S) j hj
      have h8 := (G (x S)).t_pos hj
      rw [hx, ite_eq_left hjS] at h7
      rw [Grid.logEnd, Grid.logEnd, ← Real.log_rpow h8]
      exact Real.log_le_log (Real.rpow_pos_of_pos h8 X) h7.le
    have h7 := mul_le_mul_of_nonneg_left (h6 ℓ hℓ (hSX ℓ le_rfl (by omega))) hX0.le
    rw [sq, mul_assoc]
    exact h7.trans (h6 (ℓ + 1) (by omega) (hSX _ (by omega) (by omega)))
  have h6 := mul_le_mul_of_nonneg_left h4 hq0
  have h7 := mul_le_mul_of_nonneg_left h5 hb0.le
  linarith

/-- **The price of a horizon, lower bound** [INC-P014, Theorem `thm:horizon`(i)]: the bound on the
smaller class `𝒢_X`. -/
theorem horizon_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : SeesUpToPower Y π)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ groupPriceFactor π ν a X :=
  (horizon_lower_long_batches hK hX hY π hπ
    (fun g hg ↦ hc g (gridClass_subset_groupedGridClass _ X hg)) ν hν ha).trans
      (priceFactor_le_groupPriceFactor π ν a X)

end Incognita.P014
