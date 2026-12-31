/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # The schedules of `Lift` for imposed grids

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
* `LiftSchedule.uninformedLevel_eq_levelOn`: after `r_1`, these levels are the levels `levelOn` of
  [INC-P014] on the doubled grid, rounded up.
* `LiftSchedule.isSchedule_threeEnds`, `LiftSchedule.isSchedule_twoEnds`,
  `LiftSchedule.isSchedule_forecast`, `LiftSchedule.isSchedule_uninformed` (witnesses): they are
  schedules on every grid; so the six learners are batched (`isBatched_liftThree`, …).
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
`λ_{r_{k+1}} = max(λ_{r_k}, ⌈(1 + ε) y_k² log r_{k+1}⌉)`. For `k ≥ 2`, `λ_{r_k}` is the level
`levelOn` of [INC-P014] at `r_k`, rounded up (`uninformedLevel_doubling`,
`uninformedLevel_eq_levelOn`). -/
noncomputable def doublingLevel (y : ℕ → ℝ) (ε : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => max (doublingLevel y ε (k + 1))
      ⌈(1 + ε) * y (k + 1) ^ 2 * Real.log (g.doubling.t (k + 2))⌉₊

/-- The **levels of the rounds** of the learners without future ends [INC-P019, (eq:level)], for
factors `y` in place of the paper's `x̂`: `λ_t = 1` for `t ≤ r_1`, and
`λ_t = max(λ_{r_k}, ⌈(1 + ε) y_k² log t⌉)` for `r_k < t ≤ r_{k+1}`, that is for `t` in batch `k + 1`
of the doubled grid. For `t > r_1` it is the level `levelOn` of [INC-P014], for the factors
`√(1 + ε) y_k` and the ends `r_k`, rounded up (`uninformedLevel_eq_levelOn`); for `t ≤ r_1` it is
`1`, where `levelOn` is `max(1, (1 + ε) y_1² log r_1)`. `Grid.factorLevel` is `levelOn` on another
thinned grid, `Grid.factorThin`. -/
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

/-- The levels at the ends `r_{k+1}` as one maximum, rounded up: the terms are those of `levelOn`,
and `t` is any round from `r_{k+1}` on. -/
private lemma doublingLevel_succ_eq_ceil_fold (y : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) {t : ℕ}
    (ht : g.doubling.t (k + 1) ≤ t) :
    doublingLevel g y ε (k + 1) = ⌈(Icc 1 k).fold max 1 fun j ↦
      (√(1 + ε) * y j) ^ 2 * Real.log (min t (g.doubling.t (j + 1)) : ℕ)⌉₊ := by
  induction k with
  | zero => simp [doublingLevel]
  | succ k ih =>
    have h := g.doubling.strictMono.monotone (show k + 1 ≤ k + 1 + 1 by omega)
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), fold_insert (by simp), max_comm,
      Nat.ceil_mono.map_max, ← ih (h.trans ht), min_eq_right ht, mul_pow,
      Real.sq_sqrt (by linarith)]
    rfl

/-- **Relation to an existing notion**: after `r_1`, the level of a round is the level `levelOn` of
[INC-P014, Definition `def:thinned`] on the doubled grid, for the factors `√(1 + ε) y_k`, rounded
up. -/
lemma uninformedLevel_eq_levelOn (y : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {t : ℕ}
    (ht : g.doubling.t 1 < t) :
    uninformedLevel g y ε t = ⌈levelOn (fun k _ ↦ √(1 + ε) * y k) g.doubling.t
      (g.doubling.batchOf (t - 1) - 1) t⌉₊ := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (g.doubling.one_le_batchOf (t - 1))
  obtain ⟨h1, h2⟩ := g.doubling.batchOf_eq_iff.mp hb
  rcases b with _ | k
  · rw [zero_add] at h2; omega
  rw [uninformedLevel, ite_eq_right (not_le.mpr ht), hb, Nat.add_sub_cancel, levelOn,
    ite_eq_right (by omega), ← insert_Icc_right_eq_Icc_add_one (by omega), fold_insert (by simp),
    max_comm (_ * _), Nat.ceil_mono.map_max,
    ← doublingLevel_succ_eq_ceil_fold g y hε k (by omega), min_eq_left (by omega), mul_pow,
    Real.sq_sqrt (by linarith)]

/-- **Known case**: the tests of `Lift_3` at `t_ℓ` have the level `⌈log t_{ℓ+2}⌉`. -/
lemma threeEnds_testLevel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (threeEnds g).testLevel ℓ = ⌈Real.log (g.t (ℓ + 2))⌉₊ := by
  simp only [threeEnds, g.levelThree_t hℓ]

/-- Levels that are a non-decreasing function `f ≥ 1` of the batch, with every end as a decision end
and confidences in `[0, 1]`, form a schedule. -/
lemma isSchedule_of_batch {D : LiftSchedule} {f : ℕ → ℕ} (hs : D.stop = g.t)
    (hl : ∀ t, D.level t = f (g.batchOf (t - 1))) (hi : ∀ ℓ, 1 ≤ ℓ → D.testLevel ℓ = f ℓ)
    (h1 : ∀ ℓ, 1 ≤ ℓ → 1 ≤ f ℓ) (hf : ∀ i j, i ≤ j → f i ≤ f j)
    (hc : ∀ k, D.conf k ∈ Set.Icc (0 : ℝ) 1) : D.IsSchedule g where
  stop_one := by rw [hs]
  stop_lt k _ := by rw [hs]; exact g.strictMono k.lt_succ_self
  stop_mem k _ := ⟨k, by rw [hs]⟩
  one_le_level t _ := by rw [hl]; exact h1 _ (g.one_le_batchOf _)
  level_mono s t _ hst := by
    rw [hl, hl]
    exact hf _ _ (Nat.find_min' _ ⟨g.one_le_batchOf _,
      (Nat.sub_le_sub_right hst 1).trans_lt (g.lt_t_batchOf (t - 1))⟩)
  one_le_testLevel k hk := by rw [hi k hk]; exact h1 k hk
  testLevel_mono j k hj hjk := by rw [hi j hj, hi k (hj.trans hjk)]; exact hf j k hjk
  testLevel_le k hk := by rw [hi k hk, hs, hl, g.batchOf_t_sub_one hk]
  conf_mem k _ := hc k

/-- **Witness**: the schedule of `Lift_3` is a schedule on its grid. -/
lemma isSchedule_threeEnds : (threeEnds g).IsSchedule g :=
  isSchedule_of_batch g (f := fun ℓ ↦ ⌈g.logEnd (ℓ + 2)⌉₊) rfl (fun _ ↦ rfl)
    (fun _ hℓ ↦ threeEnds_testLevel g hℓ)
    (fun _ _ ↦ Nat.one_le_ceil_iff.mpr (g.logEnd_pos (by omega)))
    (fun _ _ h ↦ Nat.ceil_mono (g.logEnd_monotone (by omega))) fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- **Witness**: the schedule of `Lift_2^{X,ε}` is a schedule on its grid. -/
lemma isSchedule_twoEnds {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) : (twoEnds g X ε).IsSchedule g := by
  have h0 : 0 < (1 + ε) * X := by positivity
  exact isSchedule_of_batch g (f := fun ℓ ↦ ⌈(1 + ε) * X * g.logEnd (ℓ + 1)⌉₊) rfl (fun _ ↦ rfl)
    (fun _ hℓ ↦ by simp only [twoEnds, g.levelTwo_t _ hℓ]; rfl)
    (fun _ _ ↦ Nat.one_le_ceil_iff.mpr (mul_pos h0 (g.logEnd_pos (by omega))))
    (fun _ _ h ↦ Nat.ceil_mono (mul_le_mul_of_nonneg_left (g.logEnd_monotone (by omega)) h0.le))
    fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- **Witness**: the schedule of `Lift_2^Ψ` is a schedule on its grid. -/
lemma isSchedule_forecast : (forecast g).IsSchedule g := by
  refine isSchedule_of_batch g (f := forecastLevel g) rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ℓ hℓ ↦ ?_) (fun i j h ↦ sup_mono (Icc_subset_Icc_right h))
    fun _ ↦ ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩
  refine le_trans ?_ (le_sup (f := fun n ↦ ⌈Real.log (g.t (n + 1)) ^ 2 / Real.log (g.t n)⌉₊)
    (mem_Icc.mpr ⟨le_rfl, hℓ⟩))
  exact Nat.one_le_ceil_iff.mpr
    (div_pos (pow_pos (g.logEnd_pos (by omega)) 2) (g.logEnd_pos le_rfl))

/-- The levels at the ends of the doubled grid are positive. -/
lemma one_le_doublingLevel (y : ℕ → ℝ) (ε : ℝ) (k : ℕ) : 1 ≤ doublingLevel g y ε k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rcases k with _ | k
    · exact le_rfl
    · exact ih.trans (le_max_left _ _)

/-- The levels (eq:level) are non-decreasing: inside a period, and from one period to the next. -/
lemma uninformedLevel_mono (y : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) : Monotone (uninformedLevel g y ε) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  by_cases h1 : t + 1 ≤ g.doubling.t 1
  · simp [uninformedLevel, h1, (Nat.le_succ t).trans h1]
  by_cases h2 : t ≤ g.doubling.t 1
  · rw [uninformedLevel, ite_eq_left h2, uninformedLevel, ite_eq_right h1]
    exact (one_le_doublingLevel g y ε _).trans (le_max_left _ _)
  have hb : g.doubling.batchOf (t - 1) = g.doubling.batchOf (t - 1) - 1 + 1 := by
    have := g.doubling.one_le_batchOf (t - 1)
    omega
  obtain ⟨h3, h4⟩ := g.doubling.batchOf_eq_iff.mp hb
  rcases (show t ≤ g.doubling.t (g.doubling.batchOf (t - 1) - 1 + 1) by omega).lt_or_eq with h5 | h5
  · -- the rounds `t` and `t + 1` are in the same period
    have h6 : g.doubling.batchOf (t + 1 - 1) = g.doubling.batchOf (t - 1) :=
      (g.doubling.batchOf_eq_iff.mpr ⟨by omega, by omega⟩).trans hb.symm
    rw [uninformedLevel, ite_eq_right h2, uninformedLevel, ite_eq_right h1, h6]
    refine max_le_max le_rfl (Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast t.le_succ)
  · -- `t` is the last round of its period
    rw [← hb] at h5
    have h6 : g.doubling.batchOf (t + 1 - 1) = g.doubling.batchOf (t - 1) + 1 := by
      have := g.doubling.strictMono
        (show g.doubling.batchOf (t - 1) < g.doubling.batchOf (t - 1) + 1 by omega)
      exact g.doubling.batchOf_eq_iff.mpr ⟨by omega, by omega⟩
    have h7 : uninformedLevel g y ε t = doublingLevel g y ε (g.doubling.batchOf (t - 1)) := by
      conv_lhs => rw [h5]
      exact uninformedLevel_doubling g y ε (g.doubling.one_le_batchOf _)
    rw [h7, uninformedLevel, ite_eq_right h1, h6, Nat.add_sub_cancel]
    exact le_max_left _ _

/-- **Witness**: the schedules without future ends are schedules on `g`, for all factors `y`. -/
lemma isSchedule_uninformed (y : ℕ → ℝ) {ε φ : ℝ} (hε : 0 ≤ ε) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    (uninformed g y ε φ).IsSchedule g := by
  have hmono := uninformedLevel_mono g y hε
  have hone (t : ℕ) : 1 ≤ uninformedLevel g y ε t :=
    le_trans (by simp [uninformedLevel]) (hmono t.zero_le)
  have hr (k : ℕ) (hk : 1 ≤ k) : 2 ≤ g.doubling.t k := g.doubling.two_le_t hk
  exact
    { stop_one := g.doublingEnd_one
      stop_lt := fun k _ ↦ g.doubling.strictMono k.lt_succ_self
      stop_mem := fun k _ ↦ g.isFiner_doubling ⟨k, rfl⟩
      one_le_level := fun t _ ↦ hone t
      level_mono := fun s t _ hst ↦ hmono hst
      one_le_testLevel := fun k _ ↦ by
        simp only [uninformed]
        split_ifs
        exacts [le_rfl, hone _]
      testLevel_mono := fun j k _ hjk ↦ by
        simp only [uninformed]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact hone _
        · omega
        · have := g.doubling.strictMono.monotone hjk
          exact hmono (by omega)
      testLevel_le := fun k hk ↦ by
        simp only [uninformed]
        split_ifs
        · exact hone _
        · have := hr k hk
          exact hmono (by omega)
      conf_mem := fun _ _ ↦ hφ }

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

/-- **Witness**: `Lift_3`, and below the five other learners, are batched on every grid. -/
lemma isBatched_liftThree (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (g : Grid K) :
    IsBatched (liftThree e box β₀ g) g :=
  isBatched_lift e box β₀ 0 (LiftSchedule.isSchedule_threeEnds g)

lemma isBatched_liftZero (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (g : Grid K) : IsBatched (liftZero e box β₀ ε g) g :=
  isBatched_lift e box β₀ 0 (LiftSchedule.isSchedule_uninformed g _ hε ⟨le_rfl, zero_le_one⟩)

lemma isBatched_liftZeroGuard (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (g : Grid K) : IsBatched (liftZeroGuard e box β₀ Ψ g) g :=
  isBatched_lift e box β₀ Ψ (LiftSchedule.isSchedule_uninformed g _ le_rfl ⟨zero_le_one, le_rfl⟩)

lemma isBatched_liftTwoGuard (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (g : Grid K) : IsBatched (liftTwoGuard e box β₀ Ψ g) g :=
  isBatched_lift e box β₀ Ψ (LiftSchedule.isSchedule_forecast g)

lemma isBatched_liftZeroFactor (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ X : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (g : Grid K) : IsBatched (liftZeroFactor e box β₀ X ε g) g :=
  isBatched_lift e box β₀ 0 (LiftSchedule.isSchedule_uninformed g _ hε ⟨le_rfl, zero_le_one⟩)

lemma isBatched_liftTwoFactor (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) {X ε : ℝ}
    (hX : 1 ≤ X) (hε : 0 ≤ ε) (g : Grid K) : IsBatched (liftTwoFactor e box β₀ X ε g) g :=
  isBatched_lift e box β₀ 0 (LiftSchedule.isSchedule_twoEnds g hX hε)

end Learners

end Incognita.BatchedBandits
