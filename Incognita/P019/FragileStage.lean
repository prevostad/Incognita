/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PriceLower
public import Incognita.P019.LowerBound

/-! # P019, `thm:exact`(iii): one stage of the proof

Steps 1 to 4 of the proof of [INC-P019, Theorem `thm:exact`(iii)]. In the instance `ν` the arm `a`
has few pulls at `t_ℓ` and `t_{ℓ+1}`. The instances `κ⁻` and `κ⁺` differ from `ν` at the arm `a`
only.

* `le_measureReal_counts`: Step 2, by Markov's inequality;
* `exists_forall_le_count_or`: Steps 3 and 4. If `log t_{ℓ+2}` is larger than the log-likelihood
  ratios that these counts allow, then at `t_{ℓ+2}` the arm `a` has at least `f(t_{ℓ+2})` expected
  pulls under `κ⁻`, or another arm has as many under `κ⁺`;
* `eventually_forall_le_count_or`: the stage, for a learner of `𝓜_1` and a grid `g'` that leaves `g`
  after the rank `ℓ + 1`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- [INC-P019, proof of Theorem `thm:exact`(iii), Step 2] If `E[N₁] ≤ m₁` and `E[N₂] ≤ m₂`, then
`N₁ ≤ (1 + ε) m₁` and `N₂ ≤ (2 (1 + ε) / ε) m₂` hold together with probability at least
`ε / (2 (1 + ε))`. -/
lemma le_measureReal_counts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : Ω → ℝ} (h₁ : Integrable N₁ P) (h₂ : Integrable N₂ P) (h₁0 : ∀ ω, 0 ≤ N₁ ω)
    (h₂0 : ∀ ω, 0 ≤ N₂ ω) {m₁ m₂ ε : ℝ} (hε : 0 < ε) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hN₁ : ∫ ω, N₁ ω ∂P ≤ m₁) (hN₂ : ∫ ω, N₂ ω ∂P ≤ m₂) :
    ε / (2 * (1 + ε)) ≤
      P.real {ω | N₁ ω ≤ (1 + ε) * m₁ ∧ N₂ ω ≤ 2 * (1 + ε) / ε * m₂} := by
  have h3 : P.real {ω | (1 + ε) * m₁ ≤ N₁ ω} ≤ 1 / (1 + ε) := by
    have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h₁0) h₁ ((1 + ε) * m₁)).trans hN₁
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith) hm₁
  have h4 : P.real {ω | 2 * (1 + ε) / ε * m₂ ≤ N₂ ω} ≤ ε / (2 * (1 + ε)) := by
    have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h₂0) h₂
      (2 * (1 + ε) / ε * m₂)).trans hN₂
    have h' : 2 * (1 + ε) / ε * P.real {ω | 2 * (1 + ε) / ε * m₂ ≤ N₂ ω} ≤ 1 :=
      le_of_mul_le_mul_right (by linarith) hm₂
    rw [le_div_iff₀' (by positivity)]
    rw [div_mul_eq_mul_div, div_le_one hε] at h'
    exact h'
  have h5 : (1 : ℝ) ≤ P.real {ω | N₁ ω ≤ (1 + ε) * m₁ ∧ N₂ ω ≤ 2 * (1 + ε) / ε * m₂} +
      (P.real {ω | (1 + ε) * m₁ ≤ N₁ ω} + P.real {ω | 2 * (1 + ε) / ε * m₂ ≤ N₂ ω}) := by
    refine (probReal_univ (μ := P)).ge.trans ?_
    refine (measureReal_mono fun ω _ ↦ ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    rcases le_total (N₁ ω) ((1 + ε) * m₁) with h | h
    · rcases le_total (N₂ ω) (2 * (1 + ε) / ε * m₂) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
  have h6 : 1 - 1 / (1 + ε) - ε / (2 * (1 + ε)) = ε / (2 * (1 + ε)) := by
    field_simp
    ring
  linarith

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The learner is wrong too often for one of two instances** [INC-P019, proof of Theorem
`thm:exact`(iii), Steps 3 and 4]. Let `κ⁻` and `κ⁺` differ from `ν` at the arm `a` only, and let `G`
be a law such that `KL(ν_a, κ^±_a) ≤ k₁` and `KL(G, κ^±_a) ≤ k₂`. Let
`c (k₁ + 1) + C (k₂ + 1) < A₁`, `ρ > 0` and `log f(t) = o(log t)`. There is `T₀`, which depends
neither on the grid nor on the learner, such that, if `t_{ℓ+2} ≥ T₀`, `log t_{ℓ+2} ≥ A₁ log t_ℓ` and
`P_ν(N_a(t_ℓ) ≤ c log t_ℓ, N_a(t_{ℓ+1}) ≤ C log t_ℓ) ≥ ρ`, then `E[N_a(t_{ℓ+2})] ≥ f(t_{ℓ+2})` under
`κ⁻`, or `E[N_b(t_{ℓ+2})] ≥ f(t_{ℓ+2})` under `κ⁺` for some `b ≠ a`. -/
lemma exists_forall_le_count_or (ν κm κp : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel κm]
    [IsMarkovKernel κp] (a : α) (hκm : ∀ c, c ≠ a → κm c = ν c) (hκp : ∀ c, c ≠ a → κp c = ν c)
    (G : Measure ℝ) [IsProbabilityMeasure G] {k₁ k₂ : ℝ≥0} (hm : klDiv (ν a) (κm a) ≤ k₁)
    (hp : klDiv (ν a) (κp a) ≤ k₁) (hGm : klDiv G (κm a) ≤ k₂) (hGp : klDiv G (κp a) ≤ k₂)
    {c C A₁ ρ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hA : c * (k₁ + 1) + C * (k₂ + 1) < A₁) {f : ℕ → ℝ} (hf : ∀ t, 1 ≤ t → 0 < f t)
    (hflog : (fun t : ℕ ↦ Real.log (f t)) =o[atTop] fun t : ℕ ↦ Real.log t) :
    ∃ T₀ : ℕ, ∀ {K : ℕ} (g : Grid K) {π : Algorithm Unit α ℝ}, IsBatched π g → ∀ ℓ,
      T₀ ≤ g.t (ℓ + 2) → A₁ * g.logEnd ℓ ≤ g.logEnd (ℓ + 2) →
      ρ ≤ (trajMeasure π (Environment.bandit ν)).real
        {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ c * g.logEnd ℓ ∧
          (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ C * g.logEnd ℓ} →
      f (g.t (ℓ + 2)) ≤ ∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)
          ∂(trajMeasure π (Environment.bandit κm)) ∨
        ∃ b, b ≠ a ∧ f (g.t (ℓ + 2)) ≤ ∫ ω, (pullCount IT.action b (g.t (ℓ + 2)) ω : ℝ)
          ∂(trajMeasure π (Environment.bandit κp)) := by
  have := Fintype.ofFinite α
  obtain ⟨p, hp0, hle⟩ := exists_tendsto_forall_measureReal_counts_le ν κm κp a hκm hκp G one_pos
    hm hp hGm hGp
  obtain ⟨β, hβ⟩ := ((tendsto_order.1 hp0).2 (ρ / 2) (by positivity)).exists
  set A₀ := c * (k₁ + 1) + C * (k₂ + 1) with hA₀
  have hA0 : 0 ≤ A₀ := by positivity
  have hA1 : 0 < A₁ := hA0.trans_lt hA
  set r := A₀ / A₁ with hr
  have hr0 : 0 ≤ r := by positivity
  have hs : 0 < (1 - r) / 2 := half_pos (sub_pos.2 ((div_lt_one hA1).2 hA))
  set s := (1 - r) / 2 with hs_def
  set n : ℝ := (Fintype.card α : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hev : ∀ᶠ t : ℕ in atTop, ‖Real.log (f t)‖ ≤ s * ‖Real.log t‖ ∧
      4 * (n + 1) * Real.exp (2 * β) / ρ < Real.exp (s * Real.log t) ∧ 1 ≤ t :=
    (hflog.def hs).and (((Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hs)).eventually_gt_atTop _).and
        (eventually_ge_atTop 1))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨T₀, fun g π hb ℓ hT hL hP ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT₀ _ hT
  by_contra! hnot
  obtain ⟨h4, h5⟩ := hnot
  have h6 := hP.trans (hle g hb ℓ β _ _)
  have hEm := measureReal_le_two_mul_integral_pullCount_div π (Environment.bandit κm) a h3
  have hEp := measureReal_compl_le_two_mul_sub_integral_pullCount_div π (Environment.bandit κp) a h3
  set T := g.t (ℓ + 2)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast h3
  have hf0 := hf T h3
  have hlogT : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hfT : f T ≤ Real.exp (s * Real.log T) := by
    rw [← Real.log_le_iff_le_exp hf0, ← Real.norm_of_nonneg hlogT]
    exact (le_abs_self _).trans h1
  -- the pulls of the other arms under `κ⁺`
  have hsum : (T : ℝ) - ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure π (Environment.bandit κp)) ≤ n * f T := by
    nth_rw 1 [← LMLExplore.sum_integral_pullCount (P := trajMeasure π (Environment.bandit κp))
      (A := IT.action) IT.measurable_action T]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
    refine (Finset.sum_le_card_nsmul _ _ (f T) fun b hb ↦
      (h5 b (Finset.ne_of_mem_erase hb)).le).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hf0.le
  have hE : 2 * (∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure π (Environment.bandit κm))) / T + 2 * (T - ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure π (Environment.bandit κp))) / T ≤
          2 * (n + 1) * Real.exp (s * Real.log T) / T := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hT0.le
    nlinarith
  have hexp : c * g.logEnd ℓ * (k₁ + 1) + C * g.logEnd ℓ * (k₂ + 1) + 2 * β ≤
      r * Real.log T + 2 * β := by
    have h7 : A₀ * g.logEnd ℓ = r * (A₁ * g.logEnd ℓ) := by
      rw [hr]
      field_simp
    have h8 := mul_le_mul_of_nonneg_left hL hr0
    rw [← h7, hA₀] at h8
    have h9 : g.logEnd (ℓ + 2) = Real.log T := rfl
    rw [h9] at h8
    linarith
  have h10 : ρ / 2 ≤ Real.exp (r * Real.log T + 2 * β) *
      (2 * (n + 1) * Real.exp (s * Real.log T) / T) := by
    have h11 := mul_le_mul (Real.exp_le_exp.2 hexp) ((add_le_add hEm hEp).trans hE)
      (by positivity) (Real.exp_pos _).le
    linarith
  have h12 : Real.exp (r * Real.log T + 2 * β) *
      (2 * (n + 1) * Real.exp (s * Real.log T) / T) =
        2 * (n + 1) * Real.exp (2 * β) / Real.exp (s * Real.log T) := by
    have h13 : Real.exp (r * Real.log T + 2 * β) * Real.exp (s * Real.log T) *
        Real.exp (s * Real.log T) = Real.exp (2 * β) * T := by
      nth_rw 4 [← Real.exp_log hT0]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hs_def]
      ring_nf
    rw [mul_div_assoc', div_eq_div_iff hT0.ne' (Real.exp_pos _).ne']
    linear_combination 2 * (n + 1) * h13
  rw [h12, le_div_iff₀ (Real.exp_pos _)] at h10
  rw [div_lt_iff₀ hρ] at h2
  linarith

/-- **A stage** [INC-P019, proof of Theorem `thm:exact`(iii), Steps 1 to 4]. Let `π ∈ 𝓜_1` and let
`g` be a grid with limit `x`, on which `E_ν[N_a(t_ℓ)] ≤ u log t_ℓ` for `ℓ` large. With the constants
of `exists_forall_le_count_or`, `c = (1 + ε) u`, `C = (2 (1 + ε) / ε) u (x + 1)` and
`A₁ < (x + δ) x`, for every `ℓ` large, the conclusion holds on every grid `g'` with the ends of `g`
up to the rank `ℓ + 1` and `log t'_{ℓ+2} ≥ (x + δ) log t'_{ℓ+1}`. -/
lemma eventually_forall_le_count_or {K : ℕ} {π : Grid K → Algorithm Unit α ℝ}
    (hπ : InfoModel (1 : ℕ∞) π) (ν κm κp : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel κm]
    [IsMarkovKernel κp] (a : α) (hκm : ∀ c, c ≠ a → κm c = ν c) (hκp : ∀ c, c ≠ a → κp c = ν c)
    (G : Measure ℝ) [IsProbabilityMeasure G] {k₁ k₂ : ℝ≥0} (hm : klDiv (ν a) (κm a) ≤ k₁)
    (hp : klDiv (ν a) (κp a) ≤ k₁) (hGm : klDiv G (κm a) ≤ k₂) (hGp : klDiv G (κp a) ≤ k₂)
    {x u ε δ A₁ : ℝ} (hx : 1 ≤ x) (hu : 0 < u) (hε : 0 < ε)
    (hA : (1 + ε) * u * (k₁ + 1) + 2 * (1 + ε) / ε * (u * (x + 1)) * (k₂ + 1) < A₁)
    (hA₁ : A₁ < (x + δ) * x) {f : ℕ → ℝ} (hf : ∀ t, 1 ≤ t → 0 < f t)
    (hflog : (fun t : ℕ ↦ Real.log (f t)) =o[atTop] fun t : ℕ ↦ Real.log t) {g : Grid K}
    (hg : Tendsto g.ratio atTop (𝓝 x))
    (hv : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ u * g.logEnd ℓ) :
    ∀ᶠ ℓ in atTop, ∀ g' : Grid K, (∀ j ≤ ℓ + 1, g'.t j = g.t j) →
      (x + δ) * g'.logEnd (ℓ + 1) ≤ g'.logEnd (ℓ + 2) →
      f (g'.t (ℓ + 2)) ≤ ∫ ω, (pullCount IT.action a (g'.t (ℓ + 2)) ω : ℝ)
          ∂(trajMeasure (π g') (Environment.bandit κm)) ∨
        ∃ b, b ≠ a ∧ f (g'.t (ℓ + 2)) ≤ ∫ ω, (pullCount IT.action b (g'.t (ℓ + 2)) ω : ℝ)
          ∂(trajMeasure (π g') (Environment.bandit κp)) := by
  obtain ⟨T₀, hT₀⟩ := exists_forall_le_count_or ν κm κp a hκm hκp G hm hp hGm hGp
    (c := (1 + ε) * u) (C := 2 * (1 + ε) / ε * (u * (x + 1))) (ρ := ε / (2 * (1 + ε)))
    (by positivity) (by positivity) (by positivity) hA hf hflog
  have hg1 := (tendsto_add_atTop_iff_nat 1).2 hg
  filter_upwards [hv, (tendsto_add_atTop_nat 1).eventually hv,
    (hg1.const_mul (x + δ)).eventually_const_lt hA₁, hg1.eventually_lt_const (lt_add_one x),
    eventually_ge_atTop T₀, eventually_ge_atTop 1] with ℓ h1 h2 h3 h4 h5 h6 g' hgg' hjump
  have hπ' : InfoModel ((1 : ℕ) : ℕ∞) π := by exact_mod_cast hπ
  have hL (j : ℕ) (hj : j ≤ ℓ + 1) : g'.logEnd j = g.logEnd j := by
    rw [Grid.logEnd, Grid.logEnd, hgg' j hj]
  have hLpos := g.logEnd_pos h6
  have hsucc := g.logEnd_succ_eq h6
  refine hT₀ g' (hπ.isBatched g') ℓ (h5.trans ((Nat.le_add_right ℓ 2).trans (g'.le_t _))) ?_ ?_
  · refine le_trans ?_ hjump
    rw [hL ℓ (by omega), hL (ℓ + 1) le_rfl, hsucc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3.le hLpos.le
  · rw [mul_assoc (1 + ε), mul_assoc (2 * (1 + ε) / ε), hL ℓ (by omega)]
    refine le_measureReal_counts (integrable_pullCount IT.measurable_action a _)
      (integrable_pullCount IT.measurable_action a _) (fun _ ↦ Nat.cast_nonneg _)
      (fun _ ↦ Nat.cast_nonneg _) hε (by positivity) (by positivity) ?_ ?_
    · exact (P014.integral_pullCount_eq_of_infoModel hπ' ν a fun j hj ↦
        hgg' j (by omega)).trans_le h1
    · refine (P014.integral_pullCount_eq_of_infoModel (ℓ := ℓ + 1) hπ' ν a fun j hj ↦
        hgg' j (by omega)).trans_le (h2.trans ?_)
      rw [hsucc, mul_assoc]
      gcongr

end Incognita.P019
