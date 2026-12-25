/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # Plans and hurried ends

At the end `t_ℓ` of an imposed grid, a learner prepares its counts for a logarithmic horizon `ψ_ℓ`
and explores with a speed `γ_ℓ` [INC-P014, Definition `def:plan` and Assumption `ass:plan`].

## Main definitions

* `IsPlan ψ γ`: `(ψ, γ)` is a plan.
* `Grid.IsHurried g ψ ℓ`: the end `t_ℓ` is hurried, `ψ_ℓ < log t_{ℓ+2}`.
* `Grid.PlanFits g ψ γ k₀`: the plan fits the grid from rank `k₀`.
* `Grid.fullSpeed g`: the largest speed that `Grid.PlanFits` allows, `1 + log t_{max(ℓ-2,1)}`.

## Main statements

* `Grid.not_isHurried_two`, `Grid.isHurried_one`: no end is hurried for `ψ_ℓ = log t_{ℓ+2}`, and
  every end is hurried for `ψ_ℓ = log t_{ℓ+1}`, the two options of [INC-P014, Theorem
  `thm:dichotomy`, Interpretation].
* `Grid.planFits_two`, `Grid.planFits_two_doublyExp`: the first plan fits every grid with
  `B_ℓ / log t_{ℓ+2} → ∞`, for instance the doubly exponential one.
* `Grid.not_planFits_const`: a constant `ψ` fits no grid.
-/

@[expose] public section

open Filter

namespace Incognita.BatchedBandits

/-- A **plan** `(ψ, γ)` [INC-P014, Definition `def:plan`]: two sequences, non-decreasing on the
ranks `ℓ ≥ 1`, with `ψ_ℓ > 0` and `γ_ℓ ≥ 1`. The paper says "a plan on `g`", but the conditions do
not depend on the grid; the values at `ℓ = 0` are not used. -/
structure IsPlan (ψ γ : ℕ → ℝ) : Prop where
  /-- `ψ` is non-decreasing on the ranks `ℓ ≥ 1`. -/
  monotoneOn_horizon : MonotoneOn ψ (Set.Ici 1)
  /-- `γ` is non-decreasing on the ranks `ℓ ≥ 1`. -/
  monotoneOn_speed : MonotoneOn γ (Set.Ici 1)
  /-- `ψ_ℓ > 0`. -/
  horizon_pos : ∀ ℓ, 1 ≤ ℓ → 0 < ψ ℓ
  /-- `γ_ℓ ≥ 1`. -/
  one_le_speed : ∀ ℓ, 1 ≤ ℓ → 1 ≤ γ ℓ

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- The end `t_ℓ`, `ℓ ≥ 1`, is **hurried** for the plan `(ψ, γ)` [INC-P014, Definition `def:plan`]:
`ψ_ℓ < log t_{ℓ+2}`. -/
def IsHurried (ψ : ℕ → ℝ) (ℓ : ℕ) : Prop := ψ ℓ < Real.log (g.t (ℓ + 2))

/-- **The plan fits the grid from rank `k₀`** [INC-P014, Assumption `ass:plan`]:
`ψ_ℓ ≥ log t_{ℓ+1}` and `γ_ℓ ≤ 1 + log t_{max(ℓ-2,1)}` for every `ℓ ≥ k₀`, `B_ℓ / ψ_ℓ → ∞` and
`γ_ℓ → ∞`, with `B_ℓ = t_ℓ - t_{ℓ-1}`. The paper's conditions `k₀ ≥ 1` and `IsPlan ψ γ` are separate
hypotheses. For `ℓ ≤ 2` the subtraction `ℓ - 2` gives `0`, and the maximum is `1` as in the
paper. -/
structure PlanFits (ψ γ : ℕ → ℝ) (k₀ : ℕ) : Prop where
  /-- `ψ_ℓ ≥ log t_{ℓ+1}`. -/
  log_le_horizon : ∀ ℓ, k₀ ≤ ℓ → Real.log (g.t (ℓ + 1)) ≤ ψ ℓ
  /-- `γ_ℓ ≤ 1 + log t_{max(ℓ-2,1)}`. -/
  speed_le : ∀ ℓ, k₀ ≤ ℓ → γ ℓ ≤ 1 + Real.log (g.t (max (ℓ - 2) 1))
  /-- `B_ℓ / ψ_ℓ → ∞`. -/
  tendsto_length_div : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / ψ ℓ) atTop atTop
  /-- `γ_ℓ → ∞`. -/
  tendsto_speed : Tendsto γ atTop atTop

/-- **Known case**: a plan that fits the grid from rank `k₀` fits it from every later rank. -/
lemma PlanFits.mono {g : Grid K} {ψ γ : ℕ → ℝ} {k₀ k₁ : ℕ} (h : g.PlanFits ψ γ k₀) (hk : k₀ ≤ k₁) :
    g.PlanFits ψ γ k₁ :=
  ⟨fun ℓ hℓ ↦ h.log_le_horizon ℓ (hk.trans hℓ), fun ℓ hℓ ↦ h.speed_le ℓ (hk.trans hℓ),
    h.tendsto_length_div, h.tendsto_speed⟩

/-- **Known case** ("it pays now"): for `ψ_ℓ = log t_{ℓ+2}`, no end is hurried. -/
lemma not_isHurried_two (ℓ : ℕ) : ¬ g.IsHurried (fun ℓ ↦ Real.log (g.t (ℓ + 2))) ℓ :=
  lt_irrefl _

/-- **Known case** ("it hurries"): for `ψ_ℓ = log t_{ℓ+1}`, every end is hurried. -/
lemma isHurried_one (ℓ : ℕ) : g.IsHurried (fun ℓ ↦ Real.log (g.t (ℓ + 1))) ℓ :=
  Real.log_lt_log (g.t_pos (by omega)) (by exact_mod_cast g.strictMono (Nat.lt_succ_self (ℓ + 1)))

/-- The speed `1 + log t_{max(ℓ-2,1)}`, the largest one that `Grid.PlanFits` allows. It is the speed
of the learners of [INC-P014, Theorems `thm:allgrids`(ii) and `thm:adapt`(iii)]. -/
noncomputable def fullSpeed (ℓ : ℕ) : ℝ := 1 + Real.log (g.t (max (ℓ - 2) 1))

lemma monotone_fullSpeed : Monotone g.fullSpeed := fun _ _ h ↦
  add_le_add_right (g.logEnd_monotone (max_le_max_right 1 (Nat.sub_le_sub_right h 2))) 1

lemma one_le_fullSpeed (ℓ : ℕ) : 1 ≤ g.fullSpeed ℓ := le_add_of_nonneg_right (g.logEnd_nonneg _)

lemma tendsto_fullSpeed : Tendsto g.fullSpeed atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_atTop_mono
    (fun ℓ ↦ g.logEnd_monotone (le_max_left (ℓ - 2) 1))
    (g.tendsto_logEnd_atTop.comp (tendsto_sub_atTop_nat 2)))

/-- **Witness**: `ψ_ℓ = log t_{ℓ+2}` with the full speed is a plan. -/
lemma isPlan_two : IsPlan (fun ℓ ↦ Real.log (g.t (ℓ + 2))) g.fullSpeed :=
  ⟨fun _ _ _ _ h ↦ g.logEnd_monotone (Nat.add_le_add_right h 2), g.monotone_fullSpeed.monotoneOn _,
    fun ℓ _ ↦ g.logEnd_pos (by omega), fun ℓ _ ↦ g.one_le_fullSpeed ℓ⟩

/-- **Witness**: the plan `ψ_ℓ = log t_{ℓ+2}` with the full speed fits every grid with
`B_ℓ / log t_{ℓ+2} → ∞` from rank `1` [INC-P014, after Theorem `thm:dichotomy`]. -/
lemma planFits_two
    (hg : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop) :
    g.PlanFits (fun ℓ ↦ Real.log (g.t (ℓ + 2))) g.fullSpeed 1 :=
  ⟨fun ℓ _ ↦ g.logEnd_monotone (Nat.le_succ (ℓ + 1)), fun _ _ ↦ le_rfl, hg, g.tendsto_fullSpeed⟩

/-- **Witness**: a grid with a plan that fits it, the doubly exponential grid. -/
lemma planFits_two_doublyExp {s : ℕ} (hs : max 2 K ≤ s) :
    (doublyExp s hs).PlanFits (fun ℓ ↦ Real.log ((doublyExp s hs).t (ℓ + 2)))
      (doublyExp s hs).fullSpeed 1 := by
  refine planFits_two _ (((doublyExp_mem_gridClass hs).2.atTop_div_const
    (show (0 : ℝ) < 4 by norm_num)).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h1 : Real.log ((doublyExp s hs).t (ℓ + 2)) = 4 * Real.log ((doublyExp s hs).t ℓ) := by
    have h2 := logEnd_doublyExp (hs := hs) (show 1 ≤ ℓ + 2 by omega)
    have h3 := logEnd_doublyExp (hs := hs) hℓ
    unfold logEnd at h2 h3
    rw [h2, h3, show ℓ + 2 - 1 = (ℓ - 1) + 2 by omega, pow_add]
    ring
  rw [h1, div_div, mul_comm]

/-- **Exclusion**: a constant horizon fits no grid, since `ψ_ℓ ≥ log t_{ℓ+1} → ∞`. -/
lemma not_planFits_const (b : ℝ) (γ : ℕ → ℝ) (k₀ : ℕ) : ¬ g.PlanFits (fun _ ↦ b) γ k₀ := by
  intro h
  obtain ⟨ℓ, h1, h2⟩ := (((g.tendsto_logEnd_atTop.comp
    (tendsto_add_atTop_nat 1)).eventually_gt_atTop b).and (eventually_ge_atTop k₀)).exists
  exact absurd (h.log_le_horizon ℓ h2) (not_le.mpr h1)

end Grid

end Incognita.BatchedBandits
