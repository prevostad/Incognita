/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Relations
public import Incognita.BatchedBandits.Thinned
public import Incognita.BatchedBandits.TwoAhead

/-! # The informed and the uninformed learners

Four families of learners for imposed grids that run `TwoAhead` [INC-P014, Definition `def:algo`]:
* the **informed** learners `TA₃` and `TA₂^X` [INC-P014, Definition `def:informed`], whose levels
  and nets read the next ends of the grid;
* the **uninformed** learners `TA₀^X` and `TA₀` [INC-P014, Definition `def:thinned`], which run
  `TwoAhead` on a thinned grid computed from the past ends only.

The levels are functions of the paper's round `t` (`t = n + 1` for the round `n` numbered from `0`):
the paper's round `t` is in batch `g.batchOf (t - 1)`.

## Main definitions

* `Grid.informedNet g lev`: the nets `U_{ℓ+1} = max(1, min(⌈h_ℓ²⌉, ⌊B_{ℓ+1} / (2K)⌋))`.
* `Grid.levelThree g`, `Grid.levelTwo g X`, `ta3 e g`, `ta2 e X g`: the levels and the learners.
* `Grid.endFrom g m`: the first end of `g` that is at least `m`.
* `levelOn y s k t`: the level at a round `t` of batch `k + 1` of the thinned grid `s`, for the
  factors `y`.
* `Grid.factorSeq`, `Grid.factorThin`: the thinned grid `(s_k)` of a grid, for the factors `y`.
* `Grid.factorLevel`, `Grid.factorNet`, `taThinned e y g`: the levels, the nets and the learner.
* `ta0 e X g`, `lastRatio`, `ta0Adaptive e g`: the learners `TA₀^X` and `TA₀`.

## Main statements

* `Grid.levelThree_t`, `Grid.levelTwo_t`: `h_ℓ = log t_{ℓ+2}` and `h_ℓ = X log t_{ℓ+1}`.
* `Grid.factorSeq_one`, `Grid.factorSeq_succ`: the recursion of Definition `def:thinned`.
* `Grid.thinSeq_succ_succ_eq_endFrom`: P011's thinned grid `Grid.thinSeq` makes the same search.
* `Grid.informedNet_log`, `Grid.factorNet_one`, `lastRatio_eq_ratio`: relations of the nets and of
  the factors of `TA₀` with `Grid.netSize` and `Grid.ratio`.
* `Grid.isFiner_factorThin`, `isBatched_taThinned`: the thinned grid keeps ends of `g`, so the
  uninformed learners are batched on `g`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace Grid

/-! ### The informed levels and nets -/

/-- The **nets of the informed learners** [INC-P014, Definition `def:informed`]: `U_1 = 1` and
`U_{ℓ+1} = max(1, min(⌈h_ℓ²⌉, ⌊B_{ℓ+1} / (2K)⌋))` for `ℓ ≥ 1`, with `h_ℓ = lev (t ℓ)` and
`B_{ℓ+1} = t (ℓ + 1) - t ℓ`; the floor is the division of natural numbers. At the level `log t`
it is `Grid.netSize 2` cut to the batch length (`Grid.informedNet_log`). -/
noncomputable def informedNet (g : Grid K) (lev : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 1
  else max 1 (min ⌈lev (g.t (ℓ - 1)) ^ 2⌉₊ ((g.t ℓ - g.t (ℓ - 1)) / (2 * K)))

/-- **Relation to an existing notion**: at the level `log t`, the informed net is the net size
`U_ℓ = ⌈(log t_{ℓ-1})²⌉` of HY and BSP (`Grid.netSize 2`), cut to `⌊B_ℓ / (2K)⌋`. -/
lemma informedNet_log (g : Grid K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    g.informedNet (fun t ↦ Real.log t) ℓ =
      max 1 (min (g.netSize 2 ℓ) ((g.t ℓ - g.t (ℓ - 1)) / (2 * K))) := by
  simp [informedNet, netSize, logEnd, show ¬ ℓ ≤ 1 by omega]

/-- The **level of `TA₃`** [INC-P014, Definition `def:informed`]: `log t_{j+2}` at the paper's
rounds `t` of batch `j`. -/
noncomputable def levelThree (g : Grid K) (t : ℕ) : ℝ := Real.log (g.t (g.batchOf (t - 1) + 2))

/-- The **level of `TA₂^X`** [INC-P014, Definition `def:informed`]: `X log t_{j+1}` at the paper's
rounds `t` of batch `j`. -/
noncomputable def levelTwo (g : Grid K) (X : ℝ) (t : ℕ) : ℝ :=
  X * Real.log (g.t (g.batchOf (t - 1) + 1))

/-- The paper's round `t_ℓ`, `ℓ ≥ 1`, is in batch `ℓ` (a part of `Incognita.P006.grid_batchOf`). -/
lemma batchOf_t_sub_one (g : Grid K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : g.batchOf (g.t ℓ - 1) = ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have := g.strictMono (show m < m + 1 by omega)
  exact g.batchOf_eq_iff.mpr ⟨by omega, by omega⟩

/-- **Known case**: for `TA₃`, `h_ℓ = log t_{ℓ+2}`. -/
lemma levelThree_t (g : Grid K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    g.levelThree (g.t ℓ) = Real.log (g.t (ℓ + 2)) := by
  rw [levelThree, g.batchOf_t_sub_one hℓ]

/-- **Known case**: for `TA₂^X`, `h_ℓ = X log t_{ℓ+1}`. -/
lemma levelTwo_t (g : Grid K) (X : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    g.levelTwo X (g.t ℓ) = X * Real.log (g.t (ℓ + 1)) := by
  rw [levelTwo, g.batchOf_t_sub_one hℓ]

end Grid

/-! ### The thinned grid of the uninformed learners -/

/-- The first end `t_ℓ`, `ℓ ≥ 1`, of the grid that is at least `m`: `min {t_ℓ : t_ℓ ≥ m}`. It is the
search of the recursion of P011's `Grid.thinSeq` (`Grid.thinSeq_succ_succ_eq_endFrom`). -/
noncomputable def Grid.endFrom (g : Grid K) (m : ℕ) : ℕ := g.t (Nat.find (g.exists_le_t (m : ℝ)))

lemma Grid.le_endFrom (g : Grid K) (m : ℕ) : m ≤ g.endFrom m :=
  Nat.cast_le.mp (Nat.find_spec (g.exists_le_t (m : ℝ))).2

/-- **Known case**: for `t_k < m ≤ t_{k+1}`, the first end at least `m` is `t_{k+1}`. -/
lemma Grid.endFrom_eq (g : Grid K) {k m : ℕ} (h1 : g.t k < m) (h2 : m ≤ g.t (k + 1)) :
    g.endFrom m = g.t (k + 1) := by
  unfold Grid.endFrom
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨⟨by omega, Nat.cast_le.mpr h2⟩, fun j hj ⟨_, hj2⟩ ↦ ?_⟩
  have h3 : g.t j ≤ g.t k := g.strictMono.monotone (by omega)
  have h4 := Nat.cast_le.mp hj2
  omega

/-- **Relation to an existing notion**: a step of P011's thinned grid `Grid.thinSeq` is the first
end at least `⌈t̃_k ^ y⌉`. A step of `Grid.factorSeq` is the first end at least `s_k + 2 K U_{k+1}`
(`Grid.factorSeq_succ`): the two recursions differ by this lower bound only. -/
lemma Grid.thinSeq_succ_succ_eq_endFrom (g : Grid K) (y : ℝ) (k : ℕ) :
    g.thinSeq y (k + 2) = g.endFrom ⌈(g.thinSeq y (k + 1) : ℝ) ^ y⌉₊ := by
  simp only [Grid.thinSeq_succ_succ, Grid.endFrom, Nat.cast_le, Nat.ceil_le]

/-- The **level** of [INC-P014, Definition `def:thinned`] at the paper's round `t` of batch `k + 1`
of a sequence of ends `s` (`s_k < t ≤ s_{k+1}`), for the factors `y`:
`max(1, max_{1 ≤ j ≤ k} y_j² log min(t, s_{j+1}))` if `k ≥ 1`, and `max(1, y_1² log s_1)` if `k = 0`
(the paper's level at `t = s_1`). **Factors**: `y_k` is a function of `s_1, …, s_k`, given as
`y k : (Fin k → ℕ) → ℝ`, whose argument `i` is `s_{i+1}`. -/
noncomputable def levelOn (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (s : ℕ → ℕ) (k t : ℕ) : ℝ :=
  if k = 0 then max 1 (y 1 (fun i ↦ s (i + 1)) ^ 2 * Real.log (s 1))
  else (Finset.Icc 1 k).fold max 1
    fun j ↦ y j (fun i ↦ s (i + 1)) ^ 2 * Real.log (min t (s (j + 1)) : ℕ)

lemma one_le_levelOn (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (s : ℕ → ℕ) (k t : ℕ) :
    1 ≤ levelOn y s k t := by
  unfold levelOn
  split_ifs
  · exact le_max_left _ _
  · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- The level in batch `k + 1` depends on the ends `s_1, …, s_{k+1}` only. -/
lemma levelOn_congr (y : (k : ℕ) → (Fin k → ℕ) → ℝ) {s s' : ℕ → ℕ} {k : ℕ}
    (hs : ∀ j, 1 ≤ j → j ≤ k + 1 → s j = s' j) (t : ℕ) : levelOn y s k t = levelOn y s' k t := by
  have hy (j : ℕ) (hj : j ≤ k + 1) :
      y j (fun i ↦ s (i + 1)) = y j (fun i ↦ s' (i + 1)) :=
    congrArg _ (funext fun i ↦ hs _ (by omega) (by omega))
  unfold levelOn
  split_ifs with hk
  · rw [hy 1 (by omega), hs 1 le_rfl (by omega)]
  · refine Finset.fold_congr fun j hj ↦ ?_
    have := Finset.mem_Icc.mp hj
    rw [hy j (by omega), hs (j + 1) (by omega) (by omega)]

namespace Grid

variable (g : Grid K) (y : (k : ℕ) → (Fin k → ℕ) → ℝ)

/-- One step of the recursion of [INC-P014, Definition `def:thinned`]: from the ends
`s_1, …, s_k`, `k ≥ 1`, the next end `min {t_ℓ : t_ℓ ≥ s_k + 2 K U_{k+1}}`, with
`U_{k+1} = ⌈lev_{s_k}²⌉`; the paper's round `s_k` is in batch `k = (k - 1) + 1` of `s`. -/
noncomputable def factorStep (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  g.endFrom (s k + 2 * K * ⌈levelOn y s (k - 1) (s k) ^ 2⌉₊)

/-- The first `k + 1` ends `s_1, …, s_{k+1}` of the thinned grid, as a function of the index, equal
to `0` elsewhere: the thinned grid, the levels and the nets of [INC-P014, Definition `def:thinned`]
are defined together, by recursion on this finite sequence. -/
noncomputable def factorPrefix : ℕ → ℕ → ℕ
  | 0 => fun j ↦ if j = 1 then g.t 1 else 0
  | k + 1 => Function.update (factorPrefix k) (k + 2) (g.factorStep y (factorPrefix k) (k + 1))

/-- The ends `s_k` of the **thinned grid** for the factors `y` [INC-P014, Definition `def:thinned`]:
`s_0 = 0`, `s_1 = t_1` and `s_{k+1} = min {t_ℓ : t_ℓ ≥ s_k + 2 K U_{k+1}}`, `U_{k+1} = ⌈lev_{s_k}²⌉`
(`factorSeq_succ`). -/
noncomputable def factorSeq (k : ℕ) : ℕ := g.factorPrefix y (k - 1) k

lemma factorPrefix_apply {j k : ℕ} (hj : j ≤ k + 1) : g.factorPrefix y k j = g.factorSeq y j := by
  induction k with
  | zero => rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 2) with h | h
    · rw [factorPrefix, Function.update_of_ne (by omega), ih (by omega)]
    · obtain rfl : j = k + 2 := by omega
      rfl

@[simp]
lemma factorSeq_zero : g.factorSeq y 0 = 0 := rfl

/-- **Known case**: `s_1 = t_1`. -/
@[simp]
lemma factorSeq_one : g.factorSeq y 1 = g.t 1 := rfl

/-- **Known case** (the recursion of Definition `def:thinned`): for `k ≥ 1`,
`s_{k+1} = min {t_ℓ : t_ℓ ≥ s_k + 2 K ⌈lev_{s_k}²⌉}`, the level being that of the sequence `s`. -/
lemma factorSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    g.factorSeq y (k + 1) = g.factorStep y (g.factorSeq y) k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h (j : ℕ) (hj : j ≤ k + 1) := g.factorPrefix_apply y hj
  have h1 : g.factorSeq y (k + 1 + 1) = g.factorStep y (g.factorPrefix y k) (k + 1) := by
    simp [factorSeq, factorPrefix]
  rw [h1, factorStep, factorStep, h _ le_rfl,
    levelOn_congr y (s' := g.factorSeq y) (fun j _ hj ↦ h j (by omega))]

/-- `s_{k+1} ≥ s_k + 2 K ⌈lev_{s_k}²⌉` for `k ≥ 1`. -/
lemma le_factorSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    g.factorSeq y k + 2 * K * ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ ≤
      g.factorSeq y (k + 1) := by
  rw [factorSeq_succ g y hk]
  exact g.le_endFrom _

/-- Every `s_k` is an end of `g`. -/
lemma factorSeq_mem_range (k : ℕ) : g.factorSeq y k ∈ Set.range g.t := by
  rcases k with _ | _ | k
  · exact ⟨0, g.t_zero⟩
  · exact ⟨1, rfl⟩
  · exact ⟨_, (g.factorSeq_succ y (by omega : 1 ≤ k + 1)).symm⟩

lemma factorSeq_strictMono (hK : 0 < K) : StrictMono (g.factorSeq y) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  · simpa using (show 0 < g.t 1 by have := g.two_le_t_one; omega)
  · refine lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) ?_))
      (g.le_factorSeq_succ y (by omega : 1 ≤ k + 1))
    have := one_le_levelOn y (g.factorSeq y) (k + 1 - 1) (g.factorSeq y (k + 1))
    exact Nat.ceil_pos.mpr (by positivity)

/-- The **thinned grid** `(s_k)`, completed by `s_0 = 0`, for the factors `y` [INC-P014, Definition
`def:thinned`]. -/
noncomputable def factorThin (hK : 0 < K) : Grid K where
  t := g.factorSeq y
  t_zero := rfl
  strictMono := g.factorSeq_strictMono y hK
  le_t_one := g.le_t_one

/-- The thinned grid keeps ends of `g` only. -/
lemma isFiner_factorThin (hK : 0 < K) : g.IsFiner (g.factorThin y hK) := by
  rintro _ ⟨k, rfl⟩
  exact g.factorSeq_mem_range y k

/-- The **levels** `lev_t` of [INC-P014, Definition `def:thinned`], at every paper's round `t`: the
round `t` is in batch `(factorThin g y hK).batchOf (t - 1)` of the thinned grid. For `t < s_1`,
where the paper defines no level, it is the level at `s_1`. -/
noncomputable def factorLevel (hK : 0 < K) (t : ℕ) : ℝ :=
  levelOn y (g.factorSeq y) ((g.factorThin y hK).batchOf (t - 1) - 1) t

/-- The **nets** of [INC-P014, Definition `def:thinned`]: `U_1 = 1` and `U_{k+1} = ⌈lev_{s_k}²⌉`.
For factors equal to `1` it is `Grid.netSize 2` of the thinned grid (`Grid.factorNet_one`). -/
noncomputable def factorNet (hK : 0 < K) (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else ⌈g.factorLevel y hK (g.factorSeq y (k - 1)) ^ 2⌉₊

/-- **Relation to an existing notion**: if all the factors are `1`, the nets are the net sizes
`⌈(log s_k)²⌉` of HY and BSP (`Grid.netSize 2`) on the thinned grid. -/
lemma factorNet_one (hK : 0 < K) (k : ℕ) :
    g.factorNet (fun _ _ ↦ 1) hK k = (g.factorThin (fun _ _ ↦ 1) hK).netSize 2 k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · simp [factorNet, netSize, show k ≤ 1 by omega]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set z : (k : ℕ) → (Fin k → ℕ) → ℝ := fun _ _ ↦ 1 with hz
  set s := g.factorSeq z with hs
  have hmono : StrictMono s := g.factorSeq_strictMono z hK
  have hb : (g.factorThin z hK).batchOf (s (m + 1) - 1) = m + 1 :=
    (g.factorThin z hK).batchOf_t_sub_one (by omega)
  have h2 : 2 ≤ s (m + 1) := (g.factorThin z hK).two_le_t (ℓ := m + 1) (by omega)
  have hx : 0 < Real.log (s (m + 1)) := Real.log_pos (by exact_mod_cast h2)
  -- the maximum that defines the level at `s_{m+1}` is reached at its last term
  have hlev : g.factorLevel z hK (s (m + 1)) = max 1 (Real.log (s (m + 1))) := by
    rw [factorLevel, hb, Nat.add_sub_cancel, levelOn]
    split_ifs with hm
    · subst hm; simp [hz, hs]
    · refine le_antisymm (Finset.fold_max_le _ |>.mpr ⟨le_max_left _ _, fun j hj ↦ ?_⟩)
        (max_le ((Finset.le_fold_max _).mpr (Or.inl le_rfl)) ((Finset.le_fold_max _).mpr
          (Or.inr ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩)))
      · have h1 : 0 < min (s (m + 1)) (s (j + 1)) :=
          lt_min (by omega) ((Nat.zero_le _).trans_lt (hmono (Nat.lt_succ_self j)))
        refine le_max_of_le_right ?_
        simp only [hz, one_pow, one_mul]
        exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast min_le_left _ _)
      · simp [hz, hs]
  have hceil (x : ℝ) (hx : 0 < x) : ⌈(max 1 x) ^ 2⌉₊ = ⌈x ^ (2 : ℝ)⌉₊ := by
    rw [Real.rpow_two]
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, one_pow, Nat.ceil_one, eq_comm, Nat.ceil_eq_iff one_ne_zero]
      constructor
      · simpa using by positivity
      · rw [Nat.cast_one]; exact pow_le_one₀ hx.le h
  rw [factorNet, netSize, ite_eq_right (by omega), ite_eq_right (by omega),
    show m + 2 - 1 = m + 1 by omega, ← hs, hlev, hceil _ hx]
  rfl

/-- **Known case**: if every batch of `g` after the first is long enough, the thinned grid is `g`
itself. -/
lemma factorThin_eq_self (hK : 0 < K)
    (hg : ∀ k, 1 ≤ k → g.t k + 2 * K * ⌈levelOn y g.t (k - 1) (g.t k) ^ 2⌉₊ ≤ g.t (k + 1)) :
    g.factorThin y hK = g := by
  have key : ∀ k, ∀ j ≤ k + 1, g.factorSeq y j = g.t j := by
    intro k
    induction k with
    | zero => intro j hj; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j (k + 2) with h | h
      · exact ih j (by omega)
      obtain rfl : j = k + 1 + 1 := by omega
      rw [factorSeq_succ g y (by omega), factorStep, ih _ le_rfl,
        levelOn_congr y (s' := g.t) fun j _ hj ↦ ih j (by omega)]
      refine g.endFrom_eq (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) ?_))
        (hg (k + 1) (by omega))
      have := one_le_levelOn y g.t (k + 1 - 1) (g.t (k + 1))
      exact Nat.ceil_pos.mpr (by positivity)
  exact eq_of_forall_one_le_t_eq fun j _ ↦ key j j (by omega)

end Grid

/-! ### The learners -/

section Learners

variable {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The learner **`TA₃`** [INC-P014, Definition `def:informed`]: `TwoAhead` with the level
`log t_{j+2}` in batch `j` and the nets `Grid.informedNet`. The learner for imposed grids is the
family `g ↦ ta3 e g`. -/
noncomputable def ta3 (e : Fin K ≃ α) (g : Grid K) : Algorithm Unit α ℝ :=
  twoAhead e g g.levelThree (g.informedNet g.levelThree)

/-- The learner **`TA₂^X`** [INC-P014, Definition `def:informed`]: `TwoAhead` with the level
`X log t_{j+1}` in batch `j` and the nets `Grid.informedNet`; the paper takes `X ≥ 1`. -/
noncomputable def ta2 (e : Fin K ≃ α) (X : ℝ) (g : Grid K) : Algorithm Unit α ℝ :=
  twoAhead e g (g.levelTwo X) (g.informedNet (g.levelTwo X))

/-- The **uninformed learner** with the factors `y` [INC-P014, Definition `def:thinned`]: `TwoAhead`
on the thinned grid `(s_k)`, with the levels and the nets defined with it. -/
noncomputable def taThinned (e : Fin K ≃ α) (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (g : Grid K) :
    Algorithm Unit α ℝ :=
  twoAhead e (g.factorThin y (pos_of_equiv e)) (g.factorLevel y (pos_of_equiv e))
    (g.factorNet y (pos_of_equiv e))

/-- The learner **`TA₀^X`** [INC-P014, Definition `def:thinned`]: the factors are `y_k = X`; the
paper takes `X ≥ 1`. -/
noncomputable def ta0 (e : Fin K ≃ α) (X : ℝ) (g : Grid K) : Algorithm Unit α ℝ :=
  taThinned e (fun _ _ ↦ X) g

/-- The factors of `TA₀` [INC-P014, Definition `def:thinned`]: `y_1 = 1` and
`y_k = log s_k / log s_{k-1}`, the last ratio observed on the thinned grid, for `k ≥ 2`. It is the
growth ratio `Grid.ratio` (`lastRatio_eq_ratio`) as a function of the finite sequence `s_1, …, s_k`,
since the thinned grid is still being built when the factor is read. -/
noncomputable def lastRatio (k : ℕ) (s : Fin k → ℕ) : ℝ :=
  if hk : 2 ≤ k then Real.log (s ⟨k - 1, by omega⟩) / Real.log (s ⟨k - 2, by omega⟩) else 1

/-- **Relation to an existing notion**: on the ends of a grid, `lastRatio` is the growth ratio
`x_k` (`Grid.ratio`). For the grid `g.factorThin lastRatio hK`, the factors of `TA₀` are the ratios
of its own thinned grid. -/
lemma lastRatio_eq_ratio (g : Grid K) (k : ℕ) :
    lastRatio k (fun i ↦ g.t (i + 1)) = g.ratio k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · simp [lastRatio, Grid.ratio, show ¬ 2 ≤ k by omega, show k ≤ 1 by omega]
  · simp only [lastRatio, Grid.ratio, hk, dite_true, show ¬ k ≤ 1 by omega, ite_false,
      Grid.logEnd]
    rw [show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega]

/-- The learner **`TA₀`** [INC-P014, Definition `def:thinned`]: the factors are the last ratios
`lastRatio` of the thinned grid. It depends on `K` only. -/
noncomputable def ta0Adaptive (e : Fin K ≃ α) (g : Grid K) : Algorithm Unit α ℝ :=
  taThinned e lastRatio g

/-- **Witness**: the uninformed learners are batched on the grid `g`, not only on the thinned
grid [INC-P014, proof of Lemma `lem:member`]. -/
lemma isBatched_taThinned (e : Fin K ≃ α) (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (g : Grid K) :
    IsBatched (taThinned e y g) g :=
  (isBatched_twoAhead e _ _ _).of_isFiner (g.isFiner_factorThin y _)

end Learners

end Incognita.BatchedBandits
