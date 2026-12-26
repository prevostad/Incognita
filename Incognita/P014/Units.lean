/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.BlockGrid
public import Incognita.P014.Groups
public import Incognita.P014.PriceAttained

/-! # P014, `thm:units`: a number of known ends is worth nothing

Proofs of the frozen statements, with exactly their types:

* `Incognita.P014.units_lower` [INC-P014, Theorem `thm:units`, lower bound];
* `Incognita.P014.units_attained` [INC-P014, Theorem `thm:units`, equality].

The lower bound uses the limit grid `h` of `exists_gridClass_frequently` with `r = 0`, the one of
`thm:price`(i) for the learners of `𝓜_0`, and replaces each of its ends by a block of `k + 1` ends
(`exists_blockGrid`). At the first end of a block, a learner of `𝓜_k` knows ends of this block only,
so its count is that of a grid with doubling ends. The contradiction is with `groups_lower`(iii),
written for the class `𝒢°_X` in `eventually_lt_count_of_groupedGridClass`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

/-- On a grid of `𝒢°_X`, the ends `r_k`, completed by `r_0 = 0`, are a grid that satisfies the
hypotheses of `groups_lower`, and `k(ℓ)` is the index of `groups_lower`(iii). -/
lemma exists_longGrid_longEnd {K : ℕ} {X : ℝ} {g : Grid K} (hg : g ∈ groupedGridClass K X) :
    ∃ (r : Grid K) (m : ℕ → ℕ), (∀ k, r.t k = g.t (m k)) ∧ (∀ k, 1 ≤ k → r.t k = g.longEnd k) ∧
      Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop ∧
      Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (𝓝 0) ∧
      ∀ ℓ, 1 ≤ ℓ → g.longEnd (g.groupIndex ℓ + 2) = r.t (sInf {k | g.t ℓ ≤ r.t k} + 2) := by
  obtain ⟨-, hinf, h1, h2⟩ := hg
  set m : ℕ → ℕ := fun k ↦ if k = 0 then 0 else g.longRank k
  have hm (k : ℕ) (hk : 1 ≤ k) : m k = g.longRank k := ite_eq_right (by omega)
  have hm1 : 1 ≤ m 1 := (hm 1 le_rfl).symm ▸ (g.isLongEnd_longRank hinf 1).1
  have hmono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hm1
    · rw [hm k hk, hm (k + 1) (by omega)]
      exact Nat.nth_strictMono hinf (by omega)
  refine ⟨⟨fun k ↦ g.t (m k), g.t_zero, g.strictMono.comp hmono,
    g.le_t_one.trans (g.strictMono.monotone hm1)⟩, m, fun _ ↦ rfl,
    fun k hk ↦ congrArg g.t (hm k hk), h1.congr' ?_, h2.congr' ?_, fun ℓ hℓ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hm k hk]
    rfl
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hm k hk, hm (k + 1) (by omega)]
    rfl
  · have h3 : g.groupIndex ℓ = sInf {k | g.t ℓ ≤ g.t (m k)} := by
      refine congrArg sInf (Set.ext fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
      · change g.t ℓ ≤ g.t (m k)
        rw [hm k h.1]
        exact h.2
      · have h4 : g.t ℓ ≤ g.t (m k) := h
        have h5 : 1 ≤ k := by
          by_contra h6
          rw [show k = 0 by omega, show m 0 = 0 from rfl, g.t_zero] at h4
          have := g.two_le_t hℓ
          omega
        exact ⟨h5, by rw [hm k h5] at h4; exact h4⟩
    rw [Grid.longEnd, h3, ← hm _ (by omega)]

/-- `exists_longGrid_longEnd`, without the names `r_k` of the ends. -/
lemma exists_longGrid {K : ℕ} {X : ℝ} {g : Grid K} (hg : g ∈ groupedGridClass K X) :
    ∃ (r : Grid K) (m : ℕ → ℕ), (∀ k, r.t k = g.t (m k)) ∧
      Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop ∧
      Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (𝓝 0) ∧
      ∀ ℓ, 1 ≤ ℓ → g.longEnd (g.groupIndex ℓ + 2) = r.t (sInf {k | g.t ℓ ≤ r.t k} + 2) := by
  obtain ⟨r, m, h1, -, h2⟩ := exists_longGrid_longEnd hg
  exact ⟨r, m, h1, h2⟩

section Lower

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **`thm:groups`(iii) on the class `𝒢°_X`.** If the counts of `a` on a grid of `𝒢°_X` are
`O(log r_{k(ℓ)+2})`, then `liminf_ℓ E[N_a(t_ℓ)] / log r_{k(ℓ)+2} ≥ 1 / 𝒦_a`. -/
lemma eventually_lt_count_of_groupedGridClass (hK : 2 ≤ Fintype.card α) {X : ℝ}
    {g : Grid (Fintype.card α)} (hg : g ∈ groupedGridClass (Fintype.card α) X)
    {alg : Algorithm Unit α ℝ} (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {C : ℝ} (hC : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.longEnd (g.groupIndex ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) /
          Real.log (g.longEnd (g.groupIndex ℓ + 2)) := by
  intro c hc'
  obtain ⟨r, m, hr, hlong, hzero, hidx⟩ := exists_longGrid hg
  have hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1)) :=
    ⟨1, (hzero.eventually_le_const one_pos).mono fun k h ↦
      (div_le_iff₀ (g.logEnd_pos (by omega))).1 h⟩
  have hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X := ⟨X + 1, by
    filter_upwards [eventually_lt_of_limsup_lt
      (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))] with ℓ hℓ
    exact (EReal.coe_lt_coe_iff.1 hℓ).le⟩
  obtain ⟨⟨Y, hY⟩, -⟩ := ratio_and_length_of_groups hr hratio hlong hshort
  have hY0 : 0 ≤ Y := by
    obtain ⟨k, h⟩ := hY.exists
    exact zero_le_one.trans ((r.one_le_ratio k).trans h)
  have hY' := TwoAhead.eventually_logEnd_succ_le_mul hY
  obtain ⟨D, -, hD⟩ := eventually_logEnd_sInf_le hr hshort
  have hk := tendsto_sInf_end g r
  have hlog : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤
        max C 0 * (Y * (Y * D)) * Real.log (g.t ℓ) := by
    filter_upwards [hC, hk.eventually hY', hk.eventually ((tendsto_add_atTop_nat 1).eventually hY'),
      hD, eventually_ge_atTop 1] with ℓ h1 h2 h3 h4 h5
    rw [hidx ℓ h5] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul (le_max_left _ _) (h3.trans ?_) (r.logEnd_nonneg _) (le_max_right _ _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hY0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hY0
  filter_upwards [(groups_lower hK g r hr hratio hlong hshort alg hb hc ν hν ha
    ⟨_, hlog⟩).2 hzero c hc', eventually_ge_atTop 1] with ℓ h1 h2
  rwa [hidx ℓ h2]

omit [MeasurableSingletonClass α] in
/-- If the factor over `𝒢°_X` is less than `q`, then on every grid of `𝒢°_X`,
`𝒦_a E[N_a(t_ℓ)] ≤ q log r_{k(ℓ)+2}` for every large `ℓ`. -/
lemma eventually_count_le_of_groupPriceFactor_lt {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α} {X q : ℝ}
    (h : groupPriceFactor π ν a X < ENNReal.ofReal q) {g : Grid (Fintype.card α)}
    (hg : g ∈ groupedGridClass (Fintype.card α) X) :
    ∀ᶠ ℓ in atTop, (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) ≤
        q * Real.log (g.longEnd (g.groupIndex ℓ + 2)) := by
  have h1 := eventually_lt_of_limsup_lt ((le_iSup₂ (f := fun (g : Grid (Fintype.card α))
    (_ : g ∈ groupedGridClass (Fintype.card α) X) ↦ limsup (fun ℓ ↦ ENNReal.ofReal
      ((LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
        (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))) /
          Real.log (g.longEnd (g.groupIndex ℓ + 2)))) atTop) g hg).trans_lt h)
  filter_upwards [h1] with ℓ hℓ
  refine ((div_lt_iff₀ (g.logEnd_pos ?_)).1 (ENNReal.ofReal_lt_ofReal_iff'.1 hℓ).1).le
  exact (g.isLongEnd_longRank hg.2.1 _).1

end Lower

/-- **A number of known ends is worth nothing** [INC-P014, Theorem `thm:units`, lower bound]. -/
theorem units_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (X ^ 2) ≤ groupPriceFactor π ν a X := by
  by_contra hne
  obtain ⟨q, hq0, hq, hqX⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
  replace hqX := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).1 hqX
  set d := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal with hd
  have hd0 : 0 < d := P000.toReal_dInf_pos hν ha
  have hX2 : 0 < X ^ 2 := by positivity
  have hN : 1 ≤ k + 1 := by omega
  obtain ⟨B, hB⟩ := exists_blockGrid (Fintype.card α) hN
  -- the rank of the first end of the block of `h_ℓ`
  have hrank : Tendsto (fun ℓ ↦ (ℓ - 1) * (k + 1) + 1) atTop atTop :=
    tendsto_atTop_mono (fun ℓ ↦ by
      have := Nat.le_mul_of_pos_right (ℓ - 1) (show 0 < k + 1 by omega)
      change ℓ ≤ _
      omega) tendsto_id
  have hcount {Y : ℝ} (hY1 : 1 ≤ Y) (hYX : Y ≤ X) {h : Grid (Fintype.card α)}
      (hh : h ∈ gridClass (Fintype.card α) Y) : ∀ᶠ ℓ in atTop,
        d * ∫ ω, (pullCount IT.action a ((B h).t ((ℓ - 1) * (k + 1) + 1)) ω : ℝ)
          ∂(trajMeasure (π (B h)) (Environment.bandit ν)) ≤
            q * (Real.log (2 * ((k + 1 : ℕ) : ℝ)) + h.logEnd (ℓ + 2)) := by
    have hg := groupedGridClass_mono _ hYX (blockGrid_mem_groupedGridClass hN (hB h) hY1 hh)
    filter_upwards [hrank.eventually (eventually_count_le_of_groupPriceFactor_lt hq hg),
      (tendsto_sub_atTop_nat 1).eventually (eventually_longEnd_blockGrid hN (hB h) hh),
      eventually_ge_atTop 1] with ℓ h1 h2 h3
    rw [h2, show ℓ - 1 + 3 = ℓ + 2 by omega] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hq0)
    have h4 := (log_block_mem hN h (ℓ - 1 + 2) (show k + 1 - 1 < k + 1 by omega)).2
    rwa [show ℓ - 1 + 2 + 1 = ℓ + 2 by omega] at h4
  obtain ⟨h, hh, hfreq⟩ := exists_gridClass_frequently hX zero_le_one fun h hh ↦
    hcount le_rfl hX hh
  -- `thm:groups`(iii) with a constant `b / d`, `q / X² < b < 1`
  obtain ⟨b, hb1, hb2⟩ := exists_between ((div_lt_one hX2).2 hqX)
  have hb0 : 0 < b := (div_nonneg hq0 hX2.le).trans_lt hb1
  have hg := blockGrid_mem_groupedGridClass hN (hB h) hX hh
  have hlow := eventually_lt_count_of_groupedGridClass hK hg (hπ.isBatched _) (hc _ hg) ν hν ha
    (C := q / d) ((eventually_count_le_of_groupPriceFactor_lt hq hg).mono fun ℓ h1 ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀' hd0]; exact h1) (b / d)
    (div_lt_div_of_pos_right hb2 hd0)
  have hlarge := (h.tendsto_logEnd_atTop.const_mul_atTop
    (sub_pos.2 ((div_lt_iff₀ hX2).1 hb1))).eventually_gt_atTop
      (q * (Real.log (2 * ((k + 1 : ℕ) : ℝ)) + 2 * Real.log 2))
  obtain ⟨ℓ, ⟨h1, h', -, h2, h3, h4⟩, h5, h6, h7, h8⟩ := (hfreq.and_eventually
    ((hrank.eventually hlow).and (((tendsto_sub_atTop_nat 1).eventually
      (eventually_longEnd_blockGrid hN (hB h) hh)).and
        (hlarge.and (eventually_ge_atTop 1))))).exists
  -- the count at the first end of the block is the same on the two block grids
  have hagree : ∀ j, j ≤ (ℓ - 1) * (k + 1) + 1 ∨ j + 1 ≤ (ℓ - 1) * (k + 1) + 1 + k →
      (B h).t j = (B h').t j := by
    intro j hj
    rcases j with _ | p
    · rw [Grid.t_zero, Grid.t_zero]
    have hp : p / (k + 1) * (k + 1) + p % (k + 1) = p := Nat.div_add_mod' p (k + 1)
    have hi := Nat.mod_lt p (show 0 < k + 1 by omega)
    have h9 : p / (k + 1) ≤ ℓ - 1 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
      rw [Nat.succ_mul]; omega))
    have h10 := hB h (p / (k + 1)) _ hi
    have h11 := hB h' (p / (k + 1)) _ hi
    rw [hp] at h10 h11
    rw [h10, h11, h3 _ (by omega)]
  rw [← integral_pullCount_eq_of_infoModel hπ ν a hagree] at h2
  -- two doublings add `2 log 2` to the logarithm
  have h9 : h'.logEnd (ℓ + 2) = 2 * Real.log 2 + h.logEnd ℓ := by
    have h0 := (h'.t_pos h8).ne'
    rw [Grid.logEnd, h4 (ℓ + 1) (by omega), h4 ℓ le_rfl, Nat.cast_mul, Nat.cast_mul, Nat.cast_two,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero h0, Grid.logEnd,
      h3 ℓ (by omega)]
    ring
  have h10 : h.logEnd (ℓ + 2) ≤
      Real.log ((B h).longEnd ((B h).groupIndex ((ℓ - 1) * (k + 1) + 1) + 2)) := by
    have h11 := (log_block_mem hN h (ℓ - 1 + 2) (show k + 1 - 1 < k + 1 by omega)).1
    rw [show ℓ - 1 + 2 + 1 = ℓ + 2 by omega] at h11
    rwa [h6, show ℓ - 1 + 3 = ℓ + 2 by omega]
  have h12 := (lt_div_iff₀ ((h.logEnd_pos (show 1 ≤ ℓ + 2 by omega)).trans_le h10)).1 h5
  rw [div_mul_eq_mul_div, div_lt_iff₀' hd0] at h12
  have h13 : b * (X ^ 2 * h.logEnd ℓ) ≤ b * Real.log
      ((B h).longEnd ((B h).groupIndex ((ℓ - 1) * (k + 1) + 1) + 2)) :=
    mul_le_mul_of_nonneg_left (h1.trans h10) hb0.le
  rw [h9] at h2
  linarith

/-- [INC-P014, Theorem `thm:units`, equality] The counts of `TA₀^X` are at most
`(X² / 𝒦_a + o(1)) log t_ℓ` on every grid with `limsup_ℓ x_ℓ ≤ X`, and `r_{k(ℓ)+2} ≥ t_ℓ`; the
lower bound is `units_lower`. -/
theorem units_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {X : ℝ} (hX : 1 ≤ X) :
    InfoModel (0 : ℕ∞) (ta0 e X) ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta0 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor (ta0 e X) ν a X = ENNReal.ofReal (X ^ 2) := by
  have hπ : InfoModel (0 : ℕ∞) (ta0 e X) := infoModel_taThinned (fun _ _ ↦ X) e
  have hup (g : Grid (Fintype.card α)) (hg : g ∈ groupedGridClass (Fintype.card α) X)
      (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (a : α) (ha : 0 < gap ν a) :=
    fun q hq ↦ g.strictMono.tendsto_atTop.eventually
      (eventually_integral_pullCount_ta0_div_lt e hX (g := g) (fun X' hX' ↦ by
        filter_upwards [eventually_lt_of_limsup_lt
          (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 hX'))] with ℓ hℓ
        exact (EReal.coe_lt_coe_iff.1 hℓ).le) ν hν a ha q hq)
  have hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (ta0 e X g) g (unitBandits α) := fun g hg ↦
    isConsistentAtBatchEnds_of_upper g fun ν hν _ a ha ↦ hup g hg ν hν a ha
  refine ⟨hπ, hc, fun ν _ hν a ha ↦ le_antisymm (iSup₂_le fun g hg ↦ ?_)
    (units_lower hK hX 0 (ta0 e X) (by simpa using hπ) hc ν hν ha)⟩
  have hd0 := P000.toReal_dInf_pos hν ha
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  obtain ⟨q, hq0, hq, hqy⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hqy.le
  filter_upwards [hup g hg ν hν a ha _
    (div_lt_div_of_pos_right (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1 hd0),
    eventually_ge_atTop 1] with ℓ h1 h2
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : g.logEnd ℓ ≤ Real.log (g.longEnd (g.groupIndex ℓ + 2)) :=
    Real.log_le_log (g.t_pos h2) (by
      exact_mod_cast (g.groupIndex_spec hg.2.1 ℓ).2.trans (g.strictMono.monotone
        ((Nat.nth_strictMono hg.2.1).monotone (by omega))))
  have h4 := (div_lt_div_iff₀ (g.logEnd_pos h2) hd0).1 h1
  rw [div_le_iff₀ ((g.logEnd_pos h2).trans_le h3), mul_comm]
  exact h4.le.trans (mul_le_mul_of_nonneg_left h3 hq0)

end Incognita.P014
