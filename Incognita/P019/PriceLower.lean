/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PriceLower
public import Incognita.P019.LowerBound

/-! # P019, `thm:price`(i): the lower bounds on the price of information

Proof of `Incognita.P019.price_lower` [INC-P019, Theorem `thm:price`(i)]. A learner of `𝓜_k` with a
factor below `p_k` over `𝒢_X` is run on the grid of `P014.exists_doubling_frequently`. At infinitely
many `ℓ`, its count at `t_ℓ` is the one of a grid that doubles from `ℓ` on, at most
`(q / 𝒦_a) log (4 t_ℓ)` with `q < p_k`, although `log t_{ℓ+2} ≥ p_k log t_ℓ`. This contradicts
`lower_liminf`, whose hypothesis on the counts holds because the factor is finite.

The paper builds the grid by finite sequences of ends; the grid of [INC-P014] is built by finite
sets of ranks. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-- A grid whose ends at least double, with `log t_{ℓ+1} ≤ log 2 + X log t_ℓ` for large `ℓ`, is in
the class `𝒢_X` of [INC-P019, Definition `def:price`]. -/
lemma mem_longGridClass_of_doubling {K : ℕ} {X : ℝ} {g : Grid K}
    (hdbl : ∀ ℓ, 1 ≤ ℓ → 2 * g.t ℓ ≤ g.t (ℓ + 1))
    (hup : ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 1) ≤ Real.log 2 + X * g.logEnd ℓ) :
    g ∈ longGridClass K X :=
  ⟨P014.hasLongBatches_of_doubling hdbl, (P014.mem_gridClass_of_doubling hdbl hup).1⟩

/-- If `D` is positive and finite and `b < 1`, then `b / D < 1 / D` in `[0, ∞]`. -/
lemma ofReal_div_toReal_lt_inv {D : ℝ≥0∞} (hpos : 0 < D) (htop : D ≠ ∞) {b : ℝ} (hb : b < 1) :
    ENNReal.ofReal (b / D.toReal) < D⁻¹ := by
  have h : 0 < D.toReal := ENNReal.toReal_pos hpos.ne' htop
  rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hpos.ne'), ENNReal.toReal_inv]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  rw [div_eq_mul_inv]
  exact mul_lt_of_lt_one_left (by positivity) hb

section Aux

variable {F : Set (Measure ℝ)} {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {X : ℝ} {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α}

/-- [INC-P019, proof of Theorem `thm:price`(i), `k ≤ 2`] Let `r ≤ 1` and let `π ∈ 𝓜_k`, `k ≤ r + 1`,
be consistent at the batch ends of every grid of `𝒢_X`. Then `ϱ_{ν,a}(π, X) ≥ X^{2-r}`. -/
lemma ofReal_pow_le_classPriceFactor (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α) (hX : 1 ≤ X)
    {k r : ℕ} (hr : r ≤ 1) (hkr : k ≤ r + 1) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ longGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F)))
    (hν : ν ∈ productClass (fun _ ↦ F)) (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hpos : 0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])) :
    ENNReal.ofReal (X ^ (2 - r)) ≤ classPriceFactor F π ν a X := by
  by_contra hne
  obtain ⟨q, hq0, hq, hqX⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
  replace hqX := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).1 hqX
  set p := X ^ (2 - r)
  have hp : 0 < p := by positivity
  set D := (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])).toReal with hD_def
  have hD : 0 < D := ENNReal.toReal_pos hpos.ne' hreg.dInf_ne_top
  set v : Grid (Fintype.card α) → ℕ → ℝ := fun g ℓ ↦
    ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))
  have hle {g : Grid (Fintype.card α)} (hg : g ∈ longGridClass (Fintype.card α) X) :
      ∀ᶠ ℓ in atTop, D * v g ℓ ≤ q * g.logEnd (ℓ + 2) :=
    P014.eventually_le_of_worstFactor_lt (u := fun g ℓ ↦ D * v g ℓ) hq hg
  obtain ⟨g, hdbl, hup, hfreq⟩ := P014.exists_doubling_frequently hX hr
    (P := fun g ℓ ↦ D * v g ℓ ≤ q * g.logEnd (ℓ + 2)) fun g h1 h2 ↦
      hle (mem_longGridClass_of_doubling h1 (h2.mono fun ℓ h ↦ h.trans
        (by gcongr; exact g.logEnd_nonneg ℓ)))
  have hg := mem_longGridClass_of_doubling hdbl hup
  -- the counts at the next end are `O(log t_{ℓ+2})`
  have hlog : (fun ℓ ↦ v g (ℓ + 1)) =O[atTop] fun ℓ ↦ Real.log (g.t (ℓ + 2)) := by
    refine Asymptotics.IsBigO.of_bound (q * (X + 1) / D) ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hle hg),
      (tendsto_add_atTop_nat 2).eventually
        (P014.eventually_logEnd_succ_le (longGridClass_subset_gridClass _ _ hg))] with ℓ h1 h2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.log_natCast_nonneg _), div_mul_eq_mul_div, le_div_iff₀' hD]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hq0
  obtain ⟨b, hb1, hb2⟩ := exists_between ((div_lt_one hp).2 hqX)
  have hlow := eventually_lt_of_lt_liminf
    ((ofReal_div_toReal_lt_inv hpos hreg.dInf_ne_top hb2).trans_le
      (lower_liminf hF hK g (π g) (hπ.isBatched g) (hc g hg) ν hν ha hreg hlog))
  have hlarge := ((g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop
    (sub_pos.2 hb1)).eventually_gt_atTop (q * (2 * Real.log 2))
  obtain ⟨ℓ, ⟨h3, g', h4, h5, h6⟩, h1, h2, hℓ⟩ := (hfreq.and_eventually
    (hlow.and (hlarge.and (eventually_ge_atTop 1)))).exists
  have h7 : v g ℓ = v g' ℓ :=
    P014.integral_pullCount_eq_of_infoModel hπ ν a fun j hj ↦ h5 j (by omega)
  have h8 : g'.logEnd (ℓ + 2) = 2 * Real.log 2 + g.logEnd ℓ := by
    have h0 := (g'.t_pos hℓ).ne'
    rw [Grid.logEnd, h6 (ℓ + 1) (by omega), h6 ℓ le_rfl, Grid.logEnd, h5 ℓ (by omega)]
    push_cast
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero h0]
    ring
  have h9 : b * g.logEnd (ℓ + 2) ≤ D * v g ℓ := by
    have hL : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (by omega)
    have h := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1.le
    rwa [← hD_def, div_le_div_iff₀ hD hL, mul_comm _ D] at h
  have h10 : q * g.logEnd ℓ ≤ q / p * g.logEnd (ℓ + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h3 hq0]
  rw [h7] at h9
  rw [h8] at h4
  simp only [Function.comp_apply] at h2
  nlinarith

/-- [INC-P019, proof of Theorem `thm:price`(i), `k ≥ 3`] The factor of a learner consistent at the
batch ends of every grid of `𝒢_X` is at least `1`: this is `lower_limsup` on any grid of `𝒢_X`. -/
lemma one_le_classPriceFactor (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α) (hX : 1 ≤ X)
    (hb : ∀ g, IsBatched (π g) g) (hc : ∀ g ∈ longGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F)))
    (hν : ν ∈ productClass (fun _ ↦ F)) (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hpos : 0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])) :
    1 ≤ classPriceFactor F π ν a X := by
  by_contra hne
  obtain ⟨q, -, hq, hq1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
  rw [ENNReal.ofReal_lt_one] at hq1
  obtain ⟨g, hdbl, hup, -⟩ := P014.exists_doubling_frequently (K := Fintype.card α) hX zero_le_one
    (P := fun _ _ ↦ True) fun _ _ _ ↦ .of_forall fun _ ↦ trivial
  have hg := mem_longGridClass_of_doubling hdbl hup
  have hratio := eventually_lt_of_limsup_lt (hg.2.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))
  have h1 := lower_limsup hF hK g (π g) (hb g) (hc g hg) ν hν ha hreg
    ⟨X + 1, hratio.mono fun _ h ↦ (EReal.coe_lt_coe_iff.1 h).le⟩
  refine h1.not_gt (lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_)
    (ofReal_div_toReal_lt_inv hpos hreg.dInf_ne_top hq1))
  filter_upwards [P014.eventually_le_of_worstFactor_lt (u := fun g ℓ ↦
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)))
        hq hg] with ℓ hℓ
  have hL : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (by omega)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hL (ENNReal.toReal_pos hpos.ne' hreg.dInf_ne_top), mul_comm]
  exact hℓ

end Aux

/-- [INC-P019, Theorem `thm:price`(i)] Let `F` be a class, `X ≥ 1`, and let `π ∈ 𝓜_k` be such that
`π^g` is consistent at the batch ends of `g` on `F` for every `g ∈ 𝒢_X`. For every instance `ν` of
elements of `F` and every sub-optimal arm `a` such that `(ν_a, m⋆)` is regular in `F` and `𝒦_a > 0`,
`ϱ_{ν,a}(π, X)` is at least `X²` if `k ≤ 1`, `X` if `k = 2` and `1` if `k ≥ 3`. -/
theorem price_lower {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ longGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F)))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hpos : 0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤
      classPriceFactor F π ν a X := by
  split_ifs with h1 h2
  · exact ofReal_pow_le_classPriceFactor hF hK hX zero_le_one h1 hπ hc hν ha hreg hpos
  · simpa using ofReal_pow_le_classPriceFactor hF hK hX le_rfl h2.le hπ hc hν ha hreg hpos
  · simpa using one_le_classPriceFactor hF hK hX hπ.isBatched hc hν ha hreg hpos

end Incognita.P019
