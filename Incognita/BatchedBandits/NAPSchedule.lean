/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAP

/-! # The setting and the constants of the analysis of NAP

The objects of the proof of the upper bound of [INC-P015]: the conditions on the sequences of
parameters (Assumption `ass:schedule`), the constants at a rank (Definition `def:rank-constants`),
the capped plans (Definition `def:capped`) and the limiting recursion of the inverse counts
(Definition `def:recursion`). The information `D_ℓ(u)` of Definition `def:noise` is
`NAP.information`, which the learner uses; the noise `Z_ℓ` is its value at the true means.

## Main definitions

* `NAP.IsSchedule x β ω`: the conditions on the sequences.
* `NAP.driftRate x b w = w x² / (8 b)`, `NAP.ceiling g w ℓ = (1 + w/4) x_ℓ log(2 t_{ℓ+1})`.
* `NAP.IsPlanCapped`: the plan computed at `t_ℓ` is its second term at `s = t_{ℓ+1} / 2`.
* `NAP.recMap x b w`, `NAP.recPoint x b w`: the affine map `F` and the number `z⋆`, for a degree
  `b ∈ [0, ∞]`.

## Main statements (checks)

* `NAP.isSchedule_const` (witness), `NAP.not_isSchedule_const` (exclusion), `NAP.IsSchedule.mul_le`:
  the conditions hold at every rank, so that every degree is larger than `x`.
* `NAP.IsPlanCapped.plan_eq`, `NAP.plan_eq_of_not_isPlanCapped`: the value of a plan in both cases.
* `NAP.recMap_recPoint`: `z⋆` is a fixed point of `F`.
-/

@[expose] public section

open Learning

open scoped ENNReal

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace NAP

/-! ### The sequences of parameters -/

/-- The conditions on the parameters of the scheduled `NAP` on a grid whose ratios tend to `x`
[INC-P015, Assumption `ass:schedule`]: from the rank `1` on, `β` is non-decreasing, `ω` is
non-increasing with values in `(0, 1]`, and `(1 + ω 1) x ≤ β 1`. The values at the rank `0` are not
used. -/
structure IsSchedule (x : ℝ) (β ω : ℕ → ℝ) : Prop where
  /-- The degrees are non-decreasing. -/
  degree_mono : ∀ i j, 1 ≤ i → i ≤ j → β i ≤ β j
  /-- The margins are non-increasing. -/
  margin_anti : ∀ i j, 1 ≤ i → i ≤ j → ω j ≤ ω i
  /-- The margins are positive. -/
  margin_pos : ∀ i, 1 ≤ i → 0 < ω i
  /-- The margins are at most `1`. -/
  margin_le_one : ∀ i, 1 ≤ i → ω i ≤ 1
  /-- The first degree is at least `(1 + ω 1) x`. -/
  first_le : (1 + ω 1) * x ≤ β 1

/-- **Witness**: the constant sequences of `NAP(b, w)`, for `w ∈ (0, 1]` and `(1 + w) x ≤ b`, the
hypotheses of Theorem `thm:upper`. -/
lemma isSchedule_const {x b w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hb : (1 + w) * x ≤ b) :
    IsSchedule x (fun _ ↦ b) (fun _ ↦ w) where
  degree_mono _ _ _ _ := le_rfl
  margin_anti _ _ _ _ := le_rfl
  margin_pos _ _ := hw
  margin_le_one _ _ := hw1
  first_le := hb

/-- **Known case**: the condition `(1 + ω ℓ) x ≤ β ℓ` holds at every rank. -/
lemma IsSchedule.mul_le {x : ℝ} {β ω : ℕ → ℝ} (h : IsSchedule x β ω) (hx : 0 ≤ x) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) : (1 + ω ℓ) * x ≤ β ℓ := by
  have h1 := h.margin_anti 1 ℓ le_rfl hℓ
  calc (1 + ω ℓ) * x ≤ (1 + ω 1) * x := by gcongr
    _ ≤ β 1 := h.first_le
    _ ≤ β ℓ := h.degree_mono 1 ℓ le_rfl hℓ

/-- **Exclusion**: no constant degree `b ≤ x` satisfies the conditions, for `x > 0`. -/
lemma not_isSchedule_const {x b : ℝ} (hx : 0 < x) (hb : b ≤ x) (ω : ℕ → ℝ) :
    ¬ IsSchedule x (fun _ ↦ b) ω := fun h ↦ by
  have := mul_pos (h.margin_pos 1 le_rfl) hx
  linarith [h.first_le]

/-! ### The constants at a rank -/

/-- The rate `γ = w x² / (8 b)` for the pair `(b, w)` [INC-P015, Definition
`def:rank-constants`]. -/
noncomputable def driftRate (x b w : ℝ) : ℝ := w * x ^ 2 / (8 * b)

/-- The **ceiling** `R_ℓ = κ x_ℓ log(2 t_{ℓ+1})`, `κ = 1 + w / 4` [INC-P015, Definition
`def:rank-constants`]: the noise is truncated at this level. -/
noncomputable def ceiling (g : Grid K) (w : ℝ) (ℓ : ℕ) : ℝ :=
  (1 + w / 4) * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1))

/-- **Known case** ("the logarithm of a net is `(R_ℓ - I_ℓ(a)) / b`", proof of Lemma `lem:net`):
the ceiling is the budget of the net of degree `b` at `s = 2 t_{ℓ+1}`. -/
lemma net_two_mul_t_succ {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (g : Grid K) (b w : ℝ)
    (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    net g ℓ h a (2 * g.t (ℓ + 1)) b ((1 + w / 4) * g.ratio ℓ) =
      Real.exp (1 / b * max (ceiling g w ℓ - evidence g ℓ h a) 0) := rfl

/-! ### Capped plans -/

section Capped

variable {α : Type*} [DecidableEq α] [Nonempty α] [Fintype α] {n : ℕ} (e : Fin K ≃ α) (g : Grid K)
  (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) (r lam : ℝ)

/-- The plan of degree `r` and level `lam` of the arm `a` is **capped** at `t_ℓ` [INC-P015,
Definition `def:capped`, at the rank `ℓ + 1`]: for `s = t_{ℓ+1} / 2`, the minimum that defines it
is its second term `planCap` and not the first one, that is, `planCap` is smaller than the first
term. With the paper's conventions the first term is `0` when `planNum = 0` (so the plan is not
capped, since `planCap ≥ 0`) and `+∞` when `planDen = 0 < planNum`. -/
def IsPlanCapped : Prop :=
  planNum e g ℓ h a (g.t (ℓ + 1) / 2) r lam ≠ 0 ∧
    (planDen e g ℓ h a (g.t (ℓ + 1) / 2) r lam = 0 ∨
      planCap g ℓ h a (g.t (ℓ + 1) / 2) <
        planNum e g ℓ h a (g.t (ℓ + 1) / 2) r lam / planDen e g ℓ h a (g.t (ℓ + 1) / 2) r lam)

variable {e g ℓ h a r lam}

/-- **Known case**: a capped plan is its second term. -/
lemma IsPlanCapped.plan_eq (hc : IsPlanCapped e g ℓ h a r lam) :
    plan e g ℓ h a (g.t (ℓ + 1) / 2) r lam = planCap g ℓ h a (g.t (ℓ + 1) / 2) := by
  rw [plan, ite_eq_right hc.1]
  split_ifs with h0
  · rfl
  · exact min_eq_right (hc.2.resolve_left h0).le

/-- **Known case**: a plan that is not capped is its first term. When `planNum = 0` the first term
is `0`, which is also the value of the quotient in Lean. -/
lemma plan_eq_of_not_isPlanCapped (hc : ¬ IsPlanCapped e g ℓ h a r lam) :
    plan e g ℓ h a (g.t (ℓ + 1) / 2) r lam =
      planNum e g ℓ h a (g.t (ℓ + 1) / 2) r lam / planDen e g ℓ h a (g.t (ℓ + 1) / 2) r lam := by
  unfold plan
  by_cases h0 : planNum e g ℓ h a (g.t (ℓ + 1) / 2) r lam = 0
  · simp [h0]
  · simp only [IsPlanCapped, h0, ne_eq, not_false_eq_true, true_and, not_or, not_lt] at hc
    rw [ite_eq_right h0, ite_eq_right hc.1, min_eq_left hc.2]

end Capped

/-! ### The limiting recursion -/

/-- The map `F(z) = (1/b) ((1 + b) / ((1 + w) x²) - x z)` of the limiting recursion [INC-P015,
Definition `def:recursion`], for a degree `b ∈ [0, ∞]`; for `b = ∞` it is the constant
`1 / ((1 + w) x²)`. -/
noncomputable def recMap (x : ℝ) (b : ℝ≥0∞) (w z : ℝ) : ℝ :=
  if b = ∞ then 1 / ((1 + w) * x ^ 2)
  else 1 / b.toReal * ((1 + b.toReal) / ((1 + w) * x ^ 2) - x * z)

/-- The number `z⋆ = (1 + b) / ((1 + w) x² (x + b))` [INC-P015, Definition `def:recursion`], for a
degree `b ∈ [0, ∞]`; for `b = ∞` it is `1 / ((1 + w) x²)`. Its inverse is the constant of the upper
bound, up to the factor `2 / Δ²`. -/
noncomputable def recPoint (x : ℝ) (b : ℝ≥0∞) (w : ℝ) : ℝ :=
  if b = ∞ then 1 / ((1 + w) * x ^ 2)
  else (1 + b.toReal) / ((1 + w) * x ^ 2 * (x + b.toReal))

/-- **Known case** (the title of Lemma `lem:fixed-point`): `z⋆` is a fixed point of `F`. -/
lemma recMap_recPoint {x w : ℝ} {b : ℝ≥0∞} (hx : 0 < x) (hw : 0 ≤ w) (hb : b ≠ 0) :
    recMap x b w (recPoint x b w) = recPoint x b w := by
  unfold recMap recPoint
  split_ifs with h
  · rfl
  · have hb' : 0 < b.toReal := ENNReal.toReal_pos hb h
    field_simp
    ring

end NAP

end Incognita.BatchedBandits
