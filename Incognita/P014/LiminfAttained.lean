/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.HurriedPlans
public import Incognita.P014.LowerBounds
public import Incognita.P014.TwoAheadLimits

/-! # P014, `cor:liminf`: a learner whose lower limit is `x / 𝒦_a`

* `tendsto_length_div_of_le`: the batches are long before `ψ_ℓ = O(log t_ℓ)`, if they are before
  `log t_ℓ`;
* `eventually_logEnd_add_two_le`, `eventually_logEnd_le_rpow_of_ratio_le`: bounded ratios;
* `liminf_attained`: the frozen statement of [INC-P014, Corollary `cor:liminf`], the learner. It
  hurries the ends of rank `2, 4, 8, …`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

section Grid

variable {K : ℕ} {g : Grid K}

/-- If `B_ℓ / log t_ℓ → ∞` and `0 < ψ_ℓ ≤ C log t_ℓ` for large `ℓ`, then `B_ℓ / ψ_ℓ → ∞`. -/
lemma tendsto_length_div_of_le {ψ : ℕ → ℝ} {C : ℝ}
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop)
    (hψ0 : ∀ ℓ, 1 ≤ ℓ → 0 < ψ ℓ) (hψ : ∀ᶠ ℓ in atTop, ψ ℓ ≤ C * g.logEnd ℓ) :
    Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / ψ ℓ) atTop atTop := by
  have hC : 0 < C := by
    obtain ⟨ℓ, h1, h2⟩ := (hψ.and (eventually_ge_atTop 1)).exists
    exact pos_of_mul_pos_left ((hψ0 ℓ h2).trans_le h1) (g.logEnd_nonneg ℓ)
  refine tendsto_atTop_mono' _ ?_ (hlen.atTop_div_const hC)
  filter_upwards [hψ, eventually_ge_atTop 1] with ℓ h1 h2
  rw [div_div, mul_comm]
  exact div_le_div_of_nonneg_left (sub_nonneg.2 (g.t_le_t (Nat.sub_le ℓ 1))) (hψ0 ℓ h2) h1

/-- On a grid with bounded ratios, `log t_{ℓ+2} ≤ X² log t_ℓ` for large `ℓ`. -/
lemma eventually_logEnd_add_two_le {X : ℝ} (hX : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) :
    ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 2) ≤ X ^ 2 * g.logEnd ℓ := by
  have hX0 : 0 ≤ X := by
    obtain ⟨ℓ, hℓ⟩ := hX.exists
    exact zero_le_one.trans ((g.one_le_ratio ℓ).trans hℓ)
  have h := TwoAhead.eventually_logEnd_succ_le_mul hX
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with ℓ h1 h2
  calc g.logEnd (ℓ + 2) ≤ X * g.logEnd (ℓ + 1) := h2
    _ ≤ X * (X * g.logEnd ℓ) := mul_le_mul_of_nonneg_left h1 hX0
    _ = X ^ 2 * g.logEnd ℓ := by ring

/-- On a grid with bounded ratios, `log t_{ℓ+2}` is smaller than every power of `t_ℓ`. -/
lemma eventually_logEnd_le_rpow_of_ratio_le {X : ℝ} (hX : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (p : ℝ)
    (hp : 0 < p) : ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 2) ≤ (g.t ℓ : ℝ) ^ p := by
  have h1 := ((isLittleO_log_rpow_atTop hp).comp_tendsto
    (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop)).def
      (show 0 < 1 / (X ^ 2 + 1) by positivity)
  filter_upwards [h1, eventually_logEnd_add_two_le hX] with ℓ h2 h3
  simp only [Function.comp_apply] at h2
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by positivity),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  have h4 : 0 ≤ g.logEnd ℓ := g.logEnd_nonneg ℓ
  change g.logEnd ℓ * (X ^ 2 + 1) ≤ _ at h2
  linarith

/-- On a grid with eventually `x_ℓ ≥ y > 1`, `B_ℓ / log t_ℓ → ∞`: the ends eventually double. -/
lemma tendsto_length_div_log_of_le_ratio {y : ℝ} (hy : 1 < y) (h : ∀ᶠ ℓ in atTop, y ≤ g.ratio ℓ) :
    Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop := by
  have hL := g.tendsto_logEnd_atTop
  refine tendsto_atTop_mono' _ ?_ (((Real.tendsto_exp_div_pow_atTop 1).comp hL).const_mul_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h, eventually_ge_atTop 2, (hL.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop
    (Real.log 2 / (y - 1))] with ℓ h1 h2 h3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
  simp only [Function.comp_apply, Nat.add_sub_cancel] at h3 ⊢
  rw [div_le_iff₀ (by linarith)] at h3
  have h4 : Real.log 2 + g.logEnd m ≤ g.logEnd (m + 1) := by
    rw [g.logEnd_succ_eq (by omega)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (g.logEnd_nonneg m)]
  have h5 : 2 * (g.t m : ℝ) ≤ g.t (m + 1) := by
    rw [← g.exp_logEnd (show 1 ≤ m by omega), ← g.exp_logEnd (show 1 ≤ m + 1 by omega)]
    calc 2 * Real.exp (g.logEnd m) = Real.exp (Real.log 2 + g.logEnd m) := by
          rw [Real.exp_add, Real.exp_log two_pos]
      _ ≤ _ := Real.exp_le_exp.2 h4
  rw [g.exp_logEnd (by omega), pow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (g.logEnd_nonneg _)

/-- If `x_j ≥ y ≥ 0` for every `j > m ≥ 1`, then `log t_{m+i} ≥ y^i log t_m`. -/
lemma pow_mul_logEnd_le {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 1 ≤ m) (h : ∀ j, m < j → y ≤ g.ratio j)
    (i : ℕ) : y ^ i * g.logEnd m ≤ g.logEnd (m + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, g.logEnd_succ_eq (by omega), pow_succ', mul_assoc]
    exact mul_le_mul (h _ (by omega)) ih (mul_nonneg (pow_nonneg hy i) (g.logEnd_nonneg m))
      (hy.trans (h _ (by omega)))

end Grid

/-- [INC-P014, Corollary `cor:liminf`, the learner] `Prepare` with the plan that hurries the ends of
rank `2^n`, `n ≥ 1`. At such a rank `ℓ` the last hurried end has rank at most `ℓ / 2`, so that its
cost is `o(log t_{ℓ+1})`. The lower bound is `liminf_lower`. -/
theorem liminf_attained {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {x : ℝ}
    (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x)) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) ∧
        ∀ c > x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∃ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) < c := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy1, hyx⟩ := exists_between hx
  have hy := hg.eventually_const_le hyx
  have hX := hg.eventually_le_const (lt_add_one x)
  have hlen := tendsto_length_div_of_le (tendsto_length_div_log_of_le_ratio hy1 hy)
    (fun ℓ _ ↦ g.logEnd_pos (ℓ := ℓ + 2) (by omega)) (eventually_logEnd_add_two_le hX)
  have hϑ : Tendsto (fun j ↦ √(y ^ (j - 2))) atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt hy1).comp (tendsto_sub_atTop_nat 2))
  set E : Set ℕ := {ℓ | ∃ n, 1 ≤ n ∧ ℓ = 2 ^ n}
  obtain ⟨ψ, γ, hplan, hfit, hψE, hψE', hγ⟩ := exists_plan_of_hurried g hlen E hϑ
  have hψle (ℓ : ℕ) : ψ ℓ ≤ g.logEnd (ℓ + 2) := by
    by_cases h : ℓ ∈ E
    · exact (hψE ℓ h).trans_le (g.logEnd_monotone (Nat.le_succ _))
    · exact (hψE' ℓ h).le
  set e := (Fintype.equivFin α).symm
  have hcons := isConsistentAtBatchEnds_prepare hK e hplan hfit (C := 1)
    (Eventually.of_forall fun ℓ ↦ (hψle ℓ).trans_eq (one_mul _).symm)
      (eventually_logEnd_le_rpow_of_ratio_le hX)
  have hb := isBatched_prepare (α := α) e g ψ γ
  refine ⟨prepare e g ψ γ, hb, hcons, fun ν _ hν a ha ↦
    ⟨(liminf_lower hK g hx hg _ hb hcons ν hν ha).1, fun c hc ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 hy
  have hup := eventually_count_prepare_div_lt hK e hplan hfit (J := E) (fun δ hδ ↦ by
    filter_upwards [hγ, hϑ.eventually_ge_atTop (1 / δ), eventually_ge_atTop (m + 2)]
      with j h1 h2 h3 hhur ℓ hℓ hjℓ
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [Nat.add_sub_cancel] at hhur
    have hi : i ∈ E := by
      by_contra hi
      rw [Grid.IsHurried, hψE' i hi] at hhur
      exact lt_irrefl _ hhur
    -- `ℓ ≥ 2 i`, both being powers of 2
    obtain ⟨n, -, rfl⟩ := hi
    have h4 := hψE ℓ hℓ
    obtain ⟨n', -, rfl⟩ := hℓ
    have hn : n < n' := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
    have h5 : 2 ^ (n + 1) ≤ 2 ^ n' := Nat.pow_le_pow_right two_pos hn
    rw [pow_succ] at h5
    refine mul_le_mul_of_le_sqrt (pow_nonneg (by linarith) _) (g.logEnd_nonneg _) hδ h1 h2 ?_
    rw [h4]
    exact (pow_mul_logEnd_le (by linarith) (by omega) (fun j hj ↦ hm j (by omega)) _).trans
      (g.logEnd_monotone (by omega))) ν hν a ha
  have hk := P000.toReal_dInf_pos hν ha
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hx0 : 0 < x := by linarith
  obtain ⟨c', hc1, hc2⟩ := exists_between (show 1 / k < c / x by
    rwa [lt_div_iff₀ hx0, one_div_mul_eq_div])
  have hc0 : 0 < c' := (one_div_pos.2 hk).trans hc1
  have hE : ∃ᶠ ℓ in atTop, ℓ ∈ E := frequently_atTop.2 fun n ↦
    ⟨2 ^ (n + 1), (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ n)),
      n + 1, by omega, rfl⟩
  have hr : ∀ᶠ ℓ in atTop, g.ratio (ℓ + 1) < c / c' :=
    (hg.comp (tendsto_add_atTop_nat 1)).eventually_lt_const (by
      rw [lt_div_iff₀ hx0] at hc2
      rwa [lt_div_iff₀ hc0, mul_comm])
  refine (hE.and_eventually ((hup c' hc1).and (hr.and (eventually_ge_atTop 1)))).mono ?_
  rintro ℓ ⟨h1, h2, h3, h4⟩
  have hL := g.logEnd_pos h4
  have h5 := h2 h1
  rw [hψE ℓ h1, div_lt_iff₀ (g.logEnd_pos (by omega)), g.logEnd_succ_eq h4] at h5
  refine (div_lt_iff₀ hL).2 (h5.trans ?_)
  rw [lt_div_iff₀ hc0] at h3
  calc c' * (g.ratio (ℓ + 1) * g.logEnd ℓ) = g.ratio (ℓ + 1) * c' * g.logEnd ℓ := by ring
    _ < c * g.logEnd ℓ := mul_lt_mul_of_pos_right h3 hL

end Incognita.P014
