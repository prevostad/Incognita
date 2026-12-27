/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.NoiseMoment
public import Incognita.P015.RankConstants
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P015, `lem:noise`(v): the noise truncated at the ceiling

Proof of the frozen statement `Incognita.Statements.P015.noise_ceiling_moment` [INC-P015, Lemma
`lem:noise`(v)], from the second bound of (iv) at `r = R_ℓ`.

* `one_le_log_log`: `log log(16 t_ℓ) ≥ 1` for `ℓ ≥ 1`.
* `exists_rank_le_log_log`: the rank `ℓ` is `O(log log(16 t_ℓ))`, since `log t_ℓ` grows
  geometrically when `x > 1`.
* `exists_ceiling_le_log`: the ceiling `R_ℓ` is `O(log(16 t_ℓ))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-! ### The growth of a grid whose ratios tend to `x > 1` -/

section Growth

variable {K : ℕ} (g : Grid K)

lemma exp_one_le_log {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Real.exp 1 ≤ Real.log (16 * g.t ℓ) := by
  have h2 : (2 : ℝ) ≤ g.t ℓ := by exact_mod_cast g.two_le_t hℓ
  have h1 : Real.log (2 ^ 5) ≤ Real.log (16 * g.t ℓ) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [Real.exp_one_lt_three, Real.log_two_gt_d9]

/-- `log log(16 t_ℓ) ≥ 1` for `ℓ ≥ 1`: this is the reason of the factor `16`. -/
lemma one_le_log_log {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ Real.log (Real.log (16 * g.t ℓ)) :=
  (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le (exp_one_le_log g hℓ))).2
    (exp_one_le_log g hℓ)

lemma log_log_le_log_log {i ℓ : ℕ} (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    Real.log (Real.log (16 * g.t i)) ≤ Real.log (Real.log (16 * g.t ℓ)) := by
  have h := g.t_pos hi
  exact Real.log_le_log ((Real.exp_pos 1).trans_le (exp_one_le_log g hi))
    (Real.log_le_log (by positivity) (by linarith [g.t_le_t hiℓ]))

variable {g} {x : ℝ}

/-- [INC-P015, proof of Lemma `lem:noise`(v)] `ℓ ≤ B log log(16 t_ℓ)`. -/
lemma exists_rank_le_log_log (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ B * Real.log (Real.log (16 * g.t ℓ)) := by
  obtain ⟨q, hq1, hqx⟩ := exists_between hx
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hg.eventually_const_le hqx)
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the geometric growth from the rank `m + 1`
  have hgrow : ∀ n, Real.log 2 * q ^ n ≤ g.logEnd (m + 1 + n) := fun n ↦ by
    induction n with
    | zero => simpa using g.log_two_le_logEnd (ℓ := m + 1) (by omega)
    | succ n ih =>
      rw [← add_assoc, g.logEnd_succ_eq (by omega), pow_succ, ← mul_assoc, mul_comm _ q]
      exact mul_le_mul (hm _ (by omega)) ih (by positivity) (hq0.le.trans (hm _ (by omega)))
  have hB : 0 ≤ (m + 1 : ℝ) + 2 / Real.log q := by positivity
  refine ⟨(m + 1 : ℝ) + 2 / Real.log q, hB, fun ℓ hℓ ↦ ?_⟩
  have hu := one_le_log_log g hℓ
  set u := Real.log (Real.log (16 * g.t ℓ))
  have h2 : 0 ≤ 2 / Real.log q * u := by positivity
  rcases le_total ℓ (m + 1) with h | h
  · have h1 : (ℓ : ℝ) ≤ m + 1 := by exact_mod_cast h
    nlinarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have ht := g.t_pos hℓ
    have h3 : Real.log (Real.log 2 * q ^ n) ≤ u := by
      refine Real.log_le_log (by positivity) ((hgrow n).trans ?_)
      exact Real.log_le_log ht (by linarith)
    rw [Real.log_mul hl2.ne' (by positivity), Real.log_pow] at h3
    have h4 := Real.one_sub_inv_le_log_of_pos hl2
    have h5 : (Real.log 2)⁻¹ ≤ 2 :=
      (inv_le_comm₀ hl2 two_pos).2 (by linarith [Real.log_two_gt_d9])
    have h6 : (n : ℝ) ≤ 2 / Real.log q * u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlq]
      linarith
    push_cast
    nlinarith

/-- [INC-P015, proof of Lemma `lem:noise`(v)] `R_ℓ + 1 ≤ B log(16 t_ℓ)`, for every margin. -/
lemma exists_ceiling_le_log (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w ≤ 1, ∀ ℓ, 1 ≤ ℓ →
      NAP.ceiling g w ℓ + 1 ≤ B * Real.log (16 * g.t ℓ) := by
  obtain ⟨M, hM⟩ := hg.bddAbove_range
  obtain ⟨M', hM'⟩ := (tendsto_log_mul_t_succ_div_log_t hg two_pos).bddAbove_range
  have hM1 : ∀ ℓ, g.ratio ℓ ≤ M := fun ℓ ↦ hM ⟨ℓ, rfl⟩
  have hM0 : 0 ≤ M := zero_le_one.trans ((g.one_le_ratio 0).trans (hM1 0))
  refine ⟨2 * M * max M' 0 + 1, le_add_of_nonneg_left (by positivity), fun w hw ℓ hℓ ↦ ?_⟩
  have hL := g.logEnd_pos hℓ
  have ht := g.t_pos hℓ
  have h1 : 1 ≤ Real.log (16 * g.t ℓ) :=
    (Real.one_le_exp zero_le_one).trans (exp_one_le_log g hℓ)
  have h2 : Real.log (2 * g.t (ℓ + 1)) ≤ max M' 0 * Real.log (16 * g.t ℓ) := by
    have h3 : Real.log (2 * g.t (ℓ + 1)) / Real.log (g.t ℓ) ≤ max M' 0 :=
      (hM' ⟨ℓ, rfl⟩).trans (le_max_left _ _)
    refine ((div_le_iff₀ hL).1 h3).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    exact Real.log_le_log ht (by linarith)
  have h4 : 0 ≤ Real.log (2 * g.t (ℓ + 1)) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ g.t (ℓ + 1) := by exact_mod_cast g.two_le_t (by omega)
    linarith)
  have hr := zero_le_one.trans (g.one_le_ratio ℓ)
  calc NAP.ceiling g w ℓ + 1
      ≤ 2 * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1)) + 1 := by
        rw [NAP.ceiling]
        gcongr
        linarith
    _ ≤ 2 * M * (max M' 0 * Real.log (16 * g.t ℓ)) + Real.log (16 * g.t ℓ) := by
        gcongr
        exact hM1 ℓ
    _ = _ := by ring

end Growth

/-! ### The truncated moment -/

/-- [INC-P015, Lemma `lem:noise`(v)] The noise truncated at the ceiling. -/
theorem noise_ceiling_moment {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x)) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ ℓ, 1 ≤ ℓ →
      ∫ ω', Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g (ω ℓ) ℓ))
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := exists_rank_le_log_log hx hg
  obtain ⟨B', hB'1, hB'⟩ := exists_ceiling_le_log hg
  set k : ℝ := ((Fintype.card α : ℕ) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hlB : 0 ≤ Real.log B' := Real.log_nonneg hB'1
  refine ⟨1 + (Real.log B' + 1) * (k * B / 2 + 1), fun e β ω hs μ hμ ℓ hℓ ↦ ?_⟩
  have hu := one_le_log_log g hℓ
  have hL := (Real.exp_pos 1).trans_le (exp_one_le_log g hℓ)
  have hr0 : 0 ≤ NAP.ceiling g (ω ℓ) ℓ := by
    have h1 := hs.margin_pos ℓ hℓ
    have h2 := zero_le_one.trans (g.one_le_ratio ℓ)
    have h3 : 0 ≤ Real.log (2 * g.t (ℓ + 1)) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ g.t (ℓ + 1) := by exact_mod_cast g.two_le_t (by omega)
      linarith)
    rw [NAP.ceiling]
    positivity
  have hr := hB' (ω ℓ) (hs.margin_le_one ℓ hℓ) ℓ hℓ
  refine ((noise_exp_moment hK hx g hg e hs hμ hℓ).2 _ hr0).trans ?_
  set r := NAP.ceiling g (ω ℓ) ℓ
  set u := Real.log (Real.log (16 * g.t ℓ))
  have hr1 : 0 < r + 1 := by linarith
  have hp : 0 ≤ k * ℓ / 2 := by positivity
  have h1 : 1 ≤ (r + 1) ^ (k * ℓ / 2) := Real.one_le_rpow (by linarith) hp
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hlog : Real.log (r + 1) ≤ (Real.log B' + 1) * u := by
    have h2 := Real.log_le_log hr1 hr
    rw [Real.log_mul (by positivity) hL.ne'] at h2
    nlinarith
  have hexp : k * ℓ / 2 + 1 ≤ (k * B / 2 + 1) * u := by
    have h2 := mul_le_mul_of_nonneg_left (hB ℓ hℓ) hk
    linarith
  calc 1 + Real.exp 1 * r * (r + 1) ^ (k * ℓ / 2)
      ≤ Real.exp 1 * (r + 1) ^ (k * ℓ / 2 + 1) := by
        rw [Real.rpow_add_one hr1.ne']
        nlinarith [one_le_mul_of_one_le_of_one_le he h1]
    _ = Real.exp (1 + Real.log (r + 1) * (k * ℓ / 2 + 1)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hr1]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul hlog hexp (by positivity) (by positivity)
        nlinarith

end Incognita.P015
