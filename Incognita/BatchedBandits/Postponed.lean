/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched
public import Incognita.BatchedBandits.Thinned
public import LMLExplore.Bandits.LinearBandit.Basic
public import Mathlib.Data.Fin.Tuple.Take

/-! # The postponed learner

[INC-P011, Definition `def:postponed`]. Let `π` be a deterministic learner and `κ` a grid (the
thinned grid `g̃` of a grid `g`, or `g` itself). After the first batch of `κ`, the **postponed
learner** replays, in each batch `k + 1` of `κ`, the actions that `π` would play there, computed at
the start `κ.t k` of the batch from a **virtual history**; in the **window** of the batch (the
rounds `κ.t k ≤ n < T k`, rounds from `0`) it plays them in another order: the rounds whose arm is
**frequent** first, then the others, each group in increasing order. It reads its own history in
the order of `π` (the virtual history `Φ_k`).

Rounds are numbered from `0` (LML): the paper's round `t` is the round `n = t - 1`, its rounds
`t̃_k < t ≤ T_k` of the window `W_k` are the `n` with `κ.t k ≤ n < T k`, and its history
`H_(t̃_k)` of the rounds `1, …, t̃_k` is a history of the `κ.t k` rounds `0, …, κ.t k - 1`
(`Learning.Hist Unit α ℝ (κ.t k)`).

## Main definitions

* `Incognita.BatchedBandits.batchActions alg hdet v n`: the action `σ_t(v)` of the deterministic
  learner `alg` at the round `n` after the history `v`, when it receives the dummy reward `0` at
  each round after `v` [INC-P011, proof of Lemma `lem:batchfn`, Step 1]. For a learner batched on
  `κ` and `v` of length `κ.t k`, these are the functions `σ_t` of Lemma `lem:batchfn` for the
  batch `k + 1`.
* The window of a batch, for the actions `σ` of the batch (`Postponed.windowCount`, `scale`,
  `frequent`, `rareCount`, `order`, `reorder`, `reorderInv`, `arm`): the counts `m_c(v)`, the scale
  `r(v)`, the frequent arms `F(v)`, the number `m̄(v)` of rounds of the window with a rare arm, the
  list of the window in the new order, the bijection `ρ_v` and its inverse, and the actions
  `a'_t(v)`.
* `Postponed.virtual alg hdet κ T k`: the virtual history `Φ_k`.
* `Postponed.action alg hdet κ T n`: the action of the postponed learner at the round `n`.
* `Incognita.BatchedBandits.postponedAlg alg hdet κ T`: the postponed learner, with the grid `κ`
  and the window ends `T k`.
* `Incognita.BatchedBandits.postponement π hdet hy`: the **postponement** `Π^y` of a family `π`:
  for each grid `g`, the postponed learner of `π g̃` on the thinned grid `g̃ = g.thin hy`, with the
  window ends `T_k = ⌈t̃_k ^ y⌉`.
* `Incognita.BatchedBandits.fullPostponement π hdet`: the **full postponement** `Π^(∞)`: for each
  grid `g`, the postponed learner of `π g` on `g`, with the window ends `T_k = t_(k+1)` (the window
  is the whole batch `k + 1`).

## Main statements

* `batchActions_deterministic_const` (**known case**): for a learner that ignores the history,
  `σ n v` is its action at the round `n`.
* The frozen statements of Lemmas `lem:virtual`, `lem:window`, `lem:limits` and of Proposition
  `prop:postpone` (`Incognita.Statements.P011.virtual`, `window`, `postpone`, `limits` and their
  `_full` variants) are about these objects.

## Conventions

* The paper defines the postponed learner as a deterministic learner, whose kernels are measurable
  (Lemma `lem:virtual`(i), Step 1 of its proof). `postponedAlg` plays the Dirac mass at
  `Postponed.action … n` when this function is measurable, and the policy of `alg` otherwise; the
  measurability of `Postponed.action … n` is part of the frozen statements of Lemma `lem:virtual`
  (`Incognita.Statements.P011.virtual`, `virtual_full`), so that the second branch is never taken.
* The scale `r(v)` is the least `r ∈ {1, …, K + 1}` such that no arm has
  `Δ / L ^ (2r + 2) ≤ m_c(v) < Δ / L ^ (2r)` (`Δ = T k - κ.t k`, `L = 1 + log (κ.t k)`); it exists
  (the paper's pigeonhole argument), and `Postponed.scale` is the `sInf` of this set (`0` would be
  its value if the set were empty).
* The window data are defined for any `σ : ℕ → α`, window start `s`, window end `T` and real `L`;
  the postponed learner uses `σ = batchActions alg hdet v`, `s = κ.t k`, `T = T k` and
  `L = 1 + log (κ.t k)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {α : Type*} [MeasurableSpace α]

namespace Postponed

/-- The history of `n` rounds that starts with the history `v` of `m` rounds and continues, at
the rounds `m ≤ i < n`, with the action `a i` and the dummy reward `0`. -/
def dummyHist {m n : ℕ} (v : Hist Unit α ℝ m) (a : Fin n → α) : Hist Unit α ℝ n :=
  fun i ↦ if hi : (i : ℕ) < m then v ⟨i, hi⟩ else ((), a i, 0)

end Postponed

/-- The action `σ_t(v)` of a deterministic learner `alg` at the round `n` (rounds from `0`) after
the history `v` of `m` rounds, when every round after `v` gets the dummy reward `0`
[INC-P011, proof of Lemma `lem:batchfn`, Step 1]:
`σ n v = f_n(v, (σ i v, 0)_(m ≤ i < n))`, with `f_n = alg.nextAction n` the action function of
`alg` (LML). For `n < m` it is the action of `alg` after the first `n` rounds of `v`. For a learner
batched on a grid `κ` and `v` of length `κ.t k`, the functions `σ n`, `κ.t k ≤ n < κ.t (k + 1)`,
are the functions `σ_t` of Lemma `lem:batchfn` (the dummy rewards are not read). -/
noncomputable def batchActions (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) {m : ℕ}
    (v : Hist Unit α ℝ m) (n : ℕ) : α :=
  @Algorithm.nextAction _ _ _ _ _ _ alg hdet n
    (Postponed.dummyHist v (fun i : Fin n ↦ batchActions alg hdet v i), ())
termination_by n
decreasing_by exact i.isLt

/-- **Known case** of `batchActions`: for a learner that ignores the history (the deterministic
learner that plays `a n` at the round `n`), `σ n v` is its action `a n`, whatever the history
`v`. -/
lemma batchActions_deterministic_const [MeasurableSingletonClass α] (a : ℕ → α) {m : ℕ}
    (v : Hist Unit α ℝ m) (n : ℕ) :
    batchActions (Algorithm.deterministic (fun n _ ↦ a n) fun _ ↦ measurable_const)
      inferInstance v n = a n := by
  rw [batchActions]
  simp

namespace Postponed

variable [DecidableEq α]

/-- The number of rounds `s ≤ n < T` (rounds from `0`) with `σ n = c`. With `T = T_k` the window
end and `σ = σ(v)`, it is the paper's `m_c(v)` [INC-P011, Definition `def:postponed`]; with `T = t`
it is the count `n_c(t)` of Lemma `lem:window`. -/
def windowCount (σ : ℕ → α) (s T : ℕ) (c : α) : ℕ :=
  ((Finset.Ico s T).filter fun n ↦ σ n = c).card

omit [MeasurableSpace α] in
/-- `windowCount` through LML's `pullCount`: the count over the rounds `s ≤ n < T` is the
difference of the counts over the rounds `n < T` and `n < s`. -/
lemma windowCount_eq_pullCount_sub (σ : ℕ → α) {s T : ℕ} (hsT : s ≤ T) (c : α) :
    windowCount σ s T c =
      pullCount (fun n (_ : Unit) ↦ σ n) c T () - pullCount (fun n (_ : Unit) ↦ σ n) c s () := by
  have h := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (p := fun n ↦ σ n = c)
    (q := fun n ↦ σ n = c) (Finset.Ico_disjoint_Ico_consecutive 0 s T))
  rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) hsT] at h
  simp only [windowCount, pullCount, Finset.range_eq_Ico]
  omega

variable [Fintype α]

/-- The scale `r(v)` [INC-P011, Definition `def:postponed`, frequent and rare arms]: the least
`r ∈ {1, …, K + 1}` such that no arm `c` has `Δ / L ^ (2r + 2) ≤ m_c < Δ / L ^ (2r)`, where
`Δ = T - s` is the length of the window and `m_c = windowCount σ s T c`. -/
noncomputable def scale (σ : ℕ → α) (s T : ℕ) (L : ℝ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ r ≤ Fintype.card α + 1 ∧ ∀ c : α,
    ¬ (((T - s : ℕ) : ℝ) / L ^ (2 * r + 2) ≤ windowCount σ s T c ∧
      (windowCount σ s T c : ℝ) < ((T - s : ℕ) : ℝ) / L ^ (2 * r))}

/-- The frequent arms `F(v)`: the arms with `m_c ≥ Δ / L ^ (2 r)`, `r` the scale; the others are
rare [INC-P011, Definition `def:postponed`]. -/
noncomputable def frequent (σ : ℕ → α) (s T : ℕ) (L : ℝ) : Finset α :=
  Finset.univ.filter fun c ↦
    ((T - s : ℕ) : ℝ) / L ^ (2 * scale σ s T L) ≤ windowCount σ s T c

/-- `m̄(v)`: the number of rounds of the window whose arm is rare. -/
noncomputable def rareCount (σ : ℕ → α) (s T : ℕ) (L : ℝ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ c ∉ frequent σ s T L), windowCount σ s T c

/-- The rounds `s ≤ n < T` of the window in the order of the postponed learner: the rounds whose
arm `σ n` is frequent, in increasing order, then the rounds whose arm is rare, in increasing
order. -/
noncomputable def order (σ : ℕ → α) (s T : ℕ) (L : ℝ) : List ℕ :=
  (List.range' s (T - s)).filter (fun n ↦ σ n ∈ frequent σ s T L) ++
    (List.range' s (T - s)).filter (fun n ↦ σ n ∉ frequent σ s T L)

/-- The bijection `ρ_v` of the window [INC-P011, Definition `def:postponed`, order]: the round
`s + i` of the window goes to the `i`-th round of `order` (from `0`); the rounds outside the window
are fixed. -/
noncomputable def reorder (σ : ℕ → α) (s T : ℕ) (L : ℝ) (n : ℕ) : ℕ :=
  if s ≤ n ∧ n < T then (order σ s T L).getD (n - s) n else n

/-- The inverse `ρ_v⁻¹`: a round `n` of the window goes to `s + i`, where `i` is the position of
`n` in `order`; the rounds outside the window are fixed. -/
noncomputable def reorderInv (σ : ℕ → α) (s T : ℕ) (L : ℝ) (n : ℕ) : ℕ :=
  if s ≤ n ∧ n < T then s + (order σ s T L).idxOf n else n

/-- The actions `a'_t(v)` of the postponed learner in a batch [INC-P011, Definition
`def:postponed`, actions]: `σ (ρ_v n)` in the window, and `σ n` after it. -/
noncomputable def arm (σ : ℕ → α) (s T : ℕ) (L : ℝ) (n : ℕ) : α :=
  σ (reorder σ s T L n)

variable {K : ℕ}

/-- The virtual histories `Φ_k : Hist (κ.t k) → Hist (κ.t k)` [INC-P011, Definition
`def:postponed`]: `Φ_0` and `Φ_1` are the identity; for `k ≥ 1` and a history `h` of the
`κ.t (k + 1)` rounds, with `v = Φ_k(h_0)` for its first `κ.t k` rounds `h_0`, `Φ_(k+1)(h)` is `v`
followed, at the rounds `κ.t k ≤ i < κ.t (k + 1)`, by the action `σ i v` and the reward of `h` at
the round `ρ_v⁻¹ i` (`ρ_v⁻¹ i = i` after the window). -/
noncomputable def virtual (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    (T : ℕ → ℕ) : (k : ℕ) → Hist Unit α ℝ (κ.t k) → Hist Unit α ℝ (κ.t k)
  | 0 => id
  | 1 => id
  | k + 2 => fun h ↦
    let v := virtual alg hdet κ T (k + 1) (Fin.take _ (κ.strictMono.monotone (by omega)) h)
    let σ := batchActions alg hdet v
    fun i ↦ if hi : (i : ℕ) < κ.t (k + 1) then v ⟨i, hi⟩ else
      ((), σ i, LMLExplore.Bandits.histReward h
        (reorderInv σ (κ.t (k + 1)) (T (k + 1)) (1 + Real.log (κ.t (k + 1))) i))

/-- The action of the postponed learner at the round `n` (rounds from `0`) after the history `h`
[INC-P011, Definition `def:postponed`]: in the first batch of `κ` (`n < κ.t 1`), the action of
`alg`; in the batch `k + 1` of `κ`, `k ≥ 1` (`κ.t k ≤ n < κ.t (k + 1)`), the action `a'_n(v)` for
the virtual history `v = Φ_k(h_0)` of the first `κ.t k` rounds `h_0` of `h`, the window being the
rounds `κ.t k ≤ n < T k` and `L_k = 1 + log (κ.t k)`. -/
noncomputable def action (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    (T : ℕ → ℕ) (n : ℕ) (h : Hist Unit α ℝ n × Unit) : α :=
  if n < κ.t 1 then @Algorithm.nextAction _ _ _ _ _ _ alg hdet n h
  else
    let k := κ.batchOf n - 1
    let v := virtual alg hdet κ T k (Fin.take _ (κ.t_batchOf_sub_one_le n) h.1)
    arm (batchActions alg hdet v) (κ.t k) (T k) (1 + Real.log (κ.t k)) n

end Postponed

variable [DecidableEq α] [Fintype α] {K : ℕ}

open Classical in
/-- The **postponed learner** of a deterministic learner `alg` on the grid `κ`, with the window
ends `T k` [INC-P011, Definition `def:postponed`]: the deterministic learner that plays
`Postponed.action alg hdet κ T n` at the round `n`. Its policy is the Dirac mass at this action
when the action function is measurable (Lemma `lem:virtual`(i) says that it is), and the policy of
`alg` otherwise (module docstring, Conventions). -/
noncomputable def postponedAlg (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic)
    (κ : Grid K) (T : ℕ → ℕ) : Algorithm Unit α ℝ where
  policy n := if hm : Measurable (Postponed.action alg hdet κ T n) then
    Kernel.deterministic _ hm else alg.policy n
  isMarkovKernel_policy n := by
    split <;> infer_instance

/-- The **postponement** `Π^y = (π^(y),g)_g` of a family `π` of deterministic learners, with
exponent `y > 1` [INC-P011, Definition `def:postponed`]: on the grid `g`, the postponed learner of
`π g̃` on the thinned grid `g̃ = g.thin hy`, with the windows `t̃_k ≤ n < T_k`, `T_k = ⌈t̃_k ^ y⌉`
(rounds from `0`). -/
noncomputable def postponement (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) {y : ℝ} (hy : 1 < y) : Grid K → Algorithm Unit α ℝ :=
  fun g ↦ postponedAlg (π (g.thin hy)) (hdet _) (g.thin hy)
    (fun k ↦ ⌈((g.thin hy).t k : ℝ) ^ y⌉₊)

/-- The **full postponement** `Π^(∞) = (π^(∞),g)_g` of a family `π` of deterministic learners
[INC-P011, Definition `def:postponed`, variant with known batch ends]: on the grid `g`, the
postponed learner of `π g` on `g` itself, whose window in the batch `k + 1` is the whole batch
(`T_k = t (k + 1)`). -/
noncomputable def fullPostponement (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) : Grid K → Algorithm Unit α ℝ :=
  fun g ↦ postponedAlg (π g) (hdet g) g (fun k ↦ g.t (k + 1))

end Incognita.BatchedBandits
