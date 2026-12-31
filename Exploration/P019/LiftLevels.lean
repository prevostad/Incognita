/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P019.Lift
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # The schedules of `Lift` for imposed grids

**Draft** of `Incognita/BatchedBandits/LiftLevels.lean`, for the next statements pull request of
P019 (`papers/P019-sequential-to-batched/blueprint.md`).

The six versions of the learner `Lift` in [INC-P019, Definitions `def:levels` and
`def:guardlevels`]. They differ by their schedule, a function of the grid `g`, and by the use of a
guard. A learner for imposed grids is a family `g ↦ …` of LML algorithms.

## Conventions

The levels are functions of the paper's round `t ≥ 1`, which is in batch `g.batchOf (t - 1)`. The
levels `log t_{ℓ+2}` and `X log t_{ℓ+1}` are those of [INC-P014] (`Grid.levelThree`,
`Grid.levelTwo`), rounded up. The learners without future ends keep the ends `r_k` of the doubled
grid `Grid.doubling`; their factor `x̂_k` is the ratio `Grid.ratio` of this grid.

## Main definitions

* `Grid.doublingEnd`, `Grid.doubling`: `r_1 = t_1`, `r_{k+1} = min {t_ℓ : t_ℓ ≥ 2 r_k}`.
* `LiftSchedule.threeEnds`, `LiftSchedule.twoEnds`, `LiftSchedule.forecast`,
  `LiftSchedule.uninformed`: the schedules.
* `liftThree` (`Lift_3`), `liftZero` (`Lift_0^ε`), `liftZeroGuard` (`Lift_0^Ψ`), `liftTwoGuard`
  (`Lift_2^Ψ`), `liftZeroFactor` (`Lift_0^{X,ε}`), `liftTwoFactor` (`Lift_2^{X,ε}`).

## Main statements

* `LiftSchedule.uninformedLevel_doubling`: the recursion of the paper for the levels at the ends
  `r_k` is the one that defines them.
* `LiftSchedule.isSchedule_threeEnds` (witness), `isBatched_liftThree`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

namespace Incognita.BatchedBandits

variable {K : ℕ}

/-! ### The doubled grid -/

namespace Grid

variable (g : Grid K)

/-- The ends `r_k` kept by the learners without future ends [INC-P019, Definition `def:levels`(b)]:
`r_1 = t_1` and `r_{k+1} = min {t_ℓ : t_ℓ ≥ 2 r_k}`; here `r_0 = 0`, for which the recursion gives
`r_1 = t_1` (`doublingEnd_one`). -/
noncomputable def doublingEnd : ℕ → ℕ
  | 0 => 0
  | k + 1 => g.endFrom (2 * doublingEnd k)

/-- **Known case**: `r_1 = t_1`. -/
lemma doublingEnd_one : g.doublingEnd 1 = g.t 1 := by
  simp only [doublingEnd, Nat.mul_zero, endFrom]
  congr 1
  rw [Nat.find_eq_iff]
  exact ⟨⟨le_rfl, by simp⟩, fun j hj h ↦ by omega⟩

lemma two_mul_doublingEnd_le (k : ℕ) : 2 * g.doublingEnd k ≤ g.doublingEnd (k + 1) :=
  g.le_endFrom _

lemma doublingEnd_strictMono : StrictMono g.doublingEnd := by
  have hpos (k : ℕ) : 0 < g.doublingEnd (k + 1) := by
    induction k with
    | zero => rw [zero_add, doublingEnd_one]; have := g.two_le_t_one; omega
    | succ k ih => have := g.two_mul_doublingEnd_le (k + 1); omega
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  · exact hpos 0
  · have := g.two_mul_doublingEnd_le (k + 1)
    have := hpos k
    omega

/-- The **doubled grid** `(r_k)`, the thinning of `g` by the factor `2` [INC-P019, Definition
`def:levels`(b)]. The thinned grids `Grid.thinSeq` and `Grid.factorThin` of [INC-P011] and
[INC-P014] have another lower bound for the next end. -/
noncomputable def doubling : Grid K where
  t := g.doublingEnd
  t_zero := rfl
  strictMono := g.doublingEnd_strictMono
  le_t_one := by rw [doublingEnd_one]; exact g.le_t_one

/-- The doubled grid keeps ends of `g` only. -/
lemma isFiner_doubling : g.IsFiner g.doubling := by
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨0, g.t_zero⟩
  · exact ⟨_, rfl⟩

end Grid

/-! ### The schedules -/

namespace LiftSchedule

variable (g : Grid K)

/-- The schedule of **`Lift_3`** [INC-P019, Definition `def:levels`(a)]: every end is a decision
end, `λ_t = ⌈log t_{ℓ+2}⌉` for `t` in batch `ℓ`, and `i_ℓ = λ_{t_ℓ}`. No guard. -/
noncomputable def threeEnds : LiftSchedule where
  stop := g.t
  level t := ⌈g.levelThree t⌉₊
  testLevel ℓ := ⌈g.levelThree (g.t ℓ)⌉₊
  conf _ := 0

/-- The schedule of **`Lift_2^{X,ε}`** [INC-P019, Definition `def:guardlevels`(d)]: that of `Lift_3`
with `λ_t = ⌈(1 + ε) X log t_{ℓ+1}⌉` for `t` in batch `ℓ`. No guard. -/
noncomputable def twoEnds (X ε : ℝ) : LiftSchedule where
  stop := g.t
  level t := ⌈g.levelTwo ((1 + ε) * X) t⌉₊
  testLevel ℓ := ⌈g.levelTwo ((1 + ε) * X) (g.t ℓ)⌉₊
  conf _ := 0

/-- The forecast of `log t_{ℓ+2}` in the schedule of `Lift_2^Ψ` [INC-P019, Definition
`def:guardlevels`(b)]: `i_ℓ = max_{1 ≤ n ≤ ℓ} ⌈(log t_{n+1})² / log t_n⌉`, for `ℓ ≥ 1`. -/
noncomputable def forecastLevel (ℓ : ℕ) : ℕ :=
  (Icc 1 ℓ).sup fun n ↦ ⌈Real.log (g.t (n + 1)) ^ 2 / Real.log (g.t n)⌉₊

/-- The schedule of **`Lift_2^Ψ`** [INC-P019, Definition `def:guardlevels`(b)]: every end is a
decision end, `λ_t = i_ℓ` for `t` in batch `ℓ`, and the confidence is
`φ_ℓ = min(1, √(max(0, log t_{ℓ+2} / i_ℓ - 1)))`. -/
noncomputable def forecast : LiftSchedule where
  stop := g.t
  level t := forecastLevel g (g.batchOf (t - 1))
  testLevel := forecastLevel g
  conf ℓ := min 1 √(max 0 (Real.log (g.t (ℓ + 2)) / forecastLevel g ℓ - 1))

/-- The levels `λ_{r_k}` at the ends of the doubled grid, for factors `y` in place of the paper's
`x̂` [INC-P019, Definition `def:levels`(b)]: `λ_{r_1} = 1` and
`λ_{r_{k+1}} = max(λ_{r_k}, ⌈(1 + ε) y_k² log r_{k+1}⌉)`. -/
noncomputable def doublingLevel (y : ℕ → ℝ) (ε : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => max (doublingLevel y ε (k + 1))
      ⌈(1 + ε) * y (k + 1) ^ 2 * Real.log (g.doubling.t (k + 2))⌉₊

/-- The **levels of the rounds** of the learners without future ends [INC-P019, (eq:level)], for
factors `y` in place of the paper's `x̂`: `λ_t = 1` for `t ≤ r_1`, and
`λ_t = max(λ_{r_k}, ⌈(1 + ε) y_k² log t⌉)` for `r_k < t ≤ r_{k+1}`, that is for `t` in batch `k + 1`
of the doubled grid. -/
noncomputable def uninformedLevel (y : ℕ → ℝ) (ε : ℝ) (t : ℕ) : ℕ :=
  if t ≤ g.doubling.t 1 then 1
  else max (doublingLevel g y ε (g.doubling.batchOf (t - 1) - 1))
    ⌈(1 + ε) * y (g.doubling.batchOf (t - 1) - 1) ^ 2 * Real.log t⌉₊

/-- The schedule of the learners **without future ends** [INC-P019, Definitions `def:levels`(b) and
`def:guardlevels`(a), (c)], for the factors `y` and the constant confidence `φ`: the decision ends
are the `r_k`, the levels of the rounds are `uninformedLevel`, `i_1 = 1` and
`i_k = λ_{⌊r_k/2⌋+1}` for `k ≥ 2`. -/
noncomputable def uninformed (y : ℕ → ℝ) (ε φ : ℝ) : LiftSchedule where
  stop := g.doubling.t
  level := uninformedLevel g y ε
  testLevel k := if k ≤ 1 then 1 else uninformedLevel g y ε (g.doubling.t k / 2 + 1)
  conf _ := φ

/-- **Known case**: the level `λ_{r_k}` in the recursion (eq:level) is the level of the round
`r_k`. -/
lemma uninformedLevel_doubling (y : ℕ → ℝ) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    uninformedLevel g y ε (g.doubling.t k) = doublingLevel g y ε k := by
  rcases k with _ | _ | k
  · omega
  · simp [uninformedLevel, doublingLevel]
  · have h := g.doubling.strictMono (show 1 < k + 1 + 1 by omega)
    rw [uninformedLevel, ite_eq_right (not_le.mpr h), g.doubling.batchOf_t_sub_one (by omega)]
    rfl

/-- **Known case**: the tests of `Lift_3` at `t_ℓ` have the level `⌈log t_{ℓ+2}⌉`. -/
lemma threeEnds_testLevel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (threeEnds g).testLevel ℓ = ⌈Real.log (g.t (ℓ + 2))⌉₊ := by
  simp only [threeEnds, g.levelThree_t hℓ]

/-- **Witness**: the schedule of `Lift_3` is a schedule on its grid. -/
lemma isSchedule_threeEnds : (threeEnds g).IsSchedule g := by
  have hmono (s t : ℕ) (hst : s ≤ t) : (threeEnds g).level s ≤ (threeEnds g).level t := by
    refine Nat.ceil_mono (g.logEnd_monotone (Nat.add_le_add_right ?_ 2))
    exact Nat.find_min' _ ⟨g.one_le_batchOf _,
      (Nat.sub_le_sub_right hst 1).trans_lt (g.lt_t_batchOf (t - 1))⟩
  have hone (t : ℕ) : 1 ≤ (threeEnds g).level t :=
    Nat.one_le_ceil_iff.mpr (g.logEnd_pos (by omega))
  exact
    { stop_one := rfl
      stop_lt := fun k _ ↦ g.strictMono (Nat.lt_succ_self k)
      stop_mem := fun k _ ↦ ⟨k, rfl⟩
      one_le_level := fun t _ ↦ hone t
      level_mono := fun s t _ ↦ hmono s t
      one_le_testLevel := fun k _ ↦ hone _
      testLevel_mono := fun j k _ hjk ↦ hmono _ _ (g.strictMono.monotone hjk)
      testLevel_le := fun k _ ↦ le_rfl
      conf_mem := fun k _ ↦ ⟨le_rfl, zero_le_one⟩ }

end LiftSchedule

/-! ### The learners -/

section Learners

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The learner **`Lift_3`** [INC-P019, Definition `def:levels`(a)], made from the box `box`. The
learner for imposed grids is the family `g ↦ liftThree e box β₀ g`. -/
noncomputable def liftThree (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ 0 (LiftSchedule.threeEnds g)

/-- The learner **`Lift_0^ε`** [INC-P019, Definition `def:levels`(b)]: the factor `x̂_k` is the last
ratio of logarithms `log r_k / log r_{k-1}` of the doubled grid, and `x̂_1 = 1`. The paper takes
`ε ≥ 0`. -/
noncomputable def liftZero (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ ε : ℝ)
    (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ 0 (LiftSchedule.uninformed g g.doubling.ratio ε 0)

/-- The learner **`Lift_0^Ψ`** [INC-P019, Definition `def:guardlevels`(a)]: the schedule of
`Lift_0^ε` with `ε = 0`, the guard `Ψ` and the confidences `1`. -/
noncomputable def liftZeroGuard (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ Ψ (LiftSchedule.uninformed g g.doubling.ratio 0 1)

/-- The learner **`Lift_2^Ψ`** [INC-P019, Definition `def:guardlevels`(b)]. -/
noncomputable def liftTwoGuard (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ Ψ (LiftSchedule.forecast g)

/-- The learner **`Lift_0^{X,ε}`** [INC-P019, Definition `def:guardlevels`(c)]: `Lift_0^ε` with the
factor `X` in place of `x̂_k`. The paper takes `X ≥ 1`. -/
noncomputable def liftZeroFactor (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ X ε : ℝ)
    (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ 0 (LiftSchedule.uninformed g (fun _ ↦ X) ε 0)

/-- The learner **`Lift_2^{X,ε}`** [INC-P019, Definition `def:guardlevels`(d)]. The paper takes
`X ≥ 1`. -/
noncomputable def liftTwoFactor (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ X ε : ℝ)
    (g : Grid K) : Algorithm Unit α ℝ :=
  lift e box β₀ 0 (LiftSchedule.twoEnds g X ε)

/-- **Witness**: `Lift_3` is batched on every grid. -/
lemma isBatched_liftThree (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (g : Grid K) :
    IsBatched (liftThree e box β₀ g) g :=
  isBatched_lift e box β₀ 0 (LiftSchedule.isSchedule_threeEnds g)

end Learners

end Incognita.BatchedBandits
