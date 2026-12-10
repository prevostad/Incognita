/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.TransferBandits.Examples

/-! # The learner `BC-UCB` (block-capped UCB) and the stack model

The objects of [INC-P010, Section `sec:main` and Appendix `sec:proofs`] (paper
`P010-deterministic-vs-adaptive-sources`).

`BC-UCB` is UCB1 [ACF02] whose index of each arm `k` is capped by a bound built on the last
`b_t = ⌈log t / w²⌉` values of the source sample of `k`, with the margin `w = (1 - max_k L_k) / 4`:
`U_k(t) = min (UCB_k(t), Γ_k(t))`, where `Γ_k(t) = β_k(t) + L_k + w` if `n_k ≥ b_t` and `+∞`
otherwise, `β_k(t)` being the mean of the last `b_t` source values of `k`.

## Conventions

* Arms are enumerated as `c_1 = e 0, …, c_K = e (K - 1)` by `e : Fin K ≃ α` (the paper's `[K]` and
  its order, used for the first `K` rounds and for the tie rule "`min argmax`"), as for `UCB` in
  `Incognita.BatchedBandits.ExampleLearners`.
* Rounds are numbered from `0`: the paper's round `t + 1` is the round `t`, whose policy sees the
  history of the rounds `0, …, t - 1` (the paper's first `t` rounds). So the arm of the round
  `t ≥ K` is `min argmax_k U_k(t)`, with `U_k(t)` computed on the history of length `t`.
* Source values are indexed from `0` (`Incognita.TransferBandits.Setting`): the last `b` values of
  a sample of size `n_k` are `x_{k,j}`, `n_k - b ≤ j < n_k`.
* The UCB1 index `UCB_k(t) = μ̂_k(t) + √(2 log t / N_k(t))` is `Incognita.BatchedBandits.ucbIndex`
  (which divides by `max (N_k(t), 1)`; the two agree for `t ≥ K`, where `N_k(t) ≥ 1`).
* The cap `Γ_k(t)` takes values in `EReal` (it is `⊤` when `n_k < b_t`); the index `U_k(t)` is
  real (the minimum with `+∞` is `UCB_k(t)`).

## Main definitions

* `bcucbMargin L` (`w`), `bcucbBlock L t` (`b_t`), `blockMean s b k` (`β_k(t)` for `b = b_t`),
  `bcucbCap L s t k` (`Γ_k(t)`), `bcucbIndex L s h k` (`U_k(t)`), `bcucbArm e L t p` (the arm of
  the round `t`), `TransferAlgorithm.bcucb e L` (`BC-UCB`, Definition `def:bcucb`).
* `stackHist f X n`: the history of the first `n` rounds of the deterministic bandit algorithm
  with choice functions `f` in the stack model with reward stacks `X` (Definition `def:stack`).
* `onlineTerm`, `capTerm`, `subTerm`: the counting terms `E_on`, `E_cap`, `E_sub` of
  Definition `def:terms`.

## Main statements

* `measurable_blockMean`, `measurable_bcucbIndex`, `measurable_bcucbArm`.
* `coe_bcucbIndex` (known case): `U_k(t) = min (UCB_k(t), Γ_k(t))` in `EReal`.
* `bcucb_policy`: `BC-UCB` is deterministic.
* `stackHist_succ`: the recursion of the stack model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.TransferBandits

variable {α : Type*}

/-! ### The cap and the index -/

/-- The margin `w = (1 - max_k L_k) / 4` of `BC-UCB` [INC-P010, Section `sec:main`]; it lies in
`(0, 1/4)` when `L ∈ (0,1)^K`. The maximum is the supremum `⨆ k, L k` over the finite set of
arms. -/
noncomputable def bcucbMargin (L : α → ℝ) : ℝ := (1 - ⨆ k, L k) / 4

/-- The block length `b_t = ⌈log t / w²⌉` of `BC-UCB` at the round `t` [INC-P010, Section
`sec:main`], with `w = bcucbMargin L`; it is at least `1` for `t ≥ 2`. -/
noncomputable def bcucbBlock (L : α → ℝ) (t : ℕ) : ℕ :=
  ⌈Real.log t / bcucbMargin L ^ 2⌉₊

/-- The **block mean** `β_k(t)` [INC-P010, (`eq:cap`)] for the block length `b = b_t`: the mean of
the last `b` source values `x_{k,j}`, `n_k - b ≤ j < n_k` (0-based) of the arm `k` in the source
data `s = (n, x)`. It is used only when `n_k ≥ b`. -/
noncomputable def blockMean (s : Source α) (b : ℕ) (k : α) : ℝ :=
  (∑ j ∈ Finset.Ico (s.1 k - b) (s.1 k), s.2 k j) / b

/-- The **cap** `Γ_k(t)` of `BC-UCB` [INC-P010, (`eq:cap`)]: `β_k(t) + L_k + w` if `n_k ≥ b_t`, and
`+∞` otherwise. -/
noncomputable def bcucbCap (L : α → ℝ) (s : Source α) (t : ℕ) (k : α) : EReal :=
  if bcucbBlock L t ≤ s.1 k then
    ((blockMean s (bcucbBlock L t) k + L k + bcucbMargin L : ℝ) : EReal)
  else ⊤

variable [DecidableEq α]

/-- The **index** `U_k(t) = min (UCB_k(t), Γ_k(t))` of `BC-UCB` [INC-P010, (`eq:index`)], at the
round `t` (0-based) after the online history `h` of the rounds `0, …, t - 1`, with the source data
`s`; `UCB_k(t)` is the UCB1 index `Incognita.BatchedBandits.ucbIndex` of the history. When the cap
is `+∞` the index is `UCB_k(t)`. -/
noncomputable def bcucbIndex (L : α → ℝ) (s : Source α) {t : ℕ} (h : Fin t → α × ℝ) (k : α) :
    ℝ :=
  if bcucbBlock L t ≤ s.1 k then
    min (BatchedBandits.ucbIndex (pairsHist h) k)
      (blockMean s (bcucbBlock L t) k + L k + bcucbMargin L)
  else BatchedBandits.ucbIndex (pairsHist h) k

/-- Known case: in `EReal`, `U_k(t)` is the minimum of `UCB_k(t)` and the cap `Γ_k(t)`. -/
lemma coe_bcucbIndex (L : α → ℝ) (s : Source α) {t : ℕ} (h : Fin t → α × ℝ) (k : α) :
    (bcucbIndex L s h k : EReal) =
      min (BatchedBandits.ucbIndex (pairsHist h) k : EReal) (bcucbCap L s t k) := by
  unfold bcucbIndex bcucbCap
  split_ifs
  · exact EReal.coe_strictMono.monotone.map_min
  · simp

/-- The arm of `BC-UCB` at the round `t` (0-based) after the source data and the history
`p = (s, h)`: `c_{t+1} = e t` if `t < K`, and otherwise the first maximiser, in the order
`c_1, …, c_K`, of `U_k(t)` (`min argmax`). -/
noncomputable def bcucbArm [Nonempty α] {K : ℕ} (e : Fin K ≃ α) (L : α → ℝ) (t : ℕ)
    (p : Source α × (Fin t → α × ℝ)) : α :=
  if ht : t < K then e ⟨t, ht⟩ else BatchedBandits.firstArgmax e (bcucbIndex L p.1 p.2)

variable [MeasurableSpace α]

omit [DecidableEq α] [MeasurableSpace α] in
lemma measurable_blockMean (b : ℕ) (k : α) : Measurable fun s : Source α ↦ blockMean s b k := by
  have hn : Measurable fun s : Source α ↦ s.1 k := (measurable_pi_apply k).comp measurable_fst
  have hx : ∀ j, Measurable fun s : Source α ↦ s.2 k j := fun j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd)
  have h : (fun s : Source α ↦ blockMean s b k) = fun s : Source α ↦
      ((∑ j ∈ Finset.range (s.1 k), s.2 k j) - ∑ j ∈ Finset.range (s.1 k - b), s.2 k j) / b := by
    funext s
    rw [blockMean, Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _)]
  rw [h]
  exact ((measurable_sum_range hx hn).sub (measurable_sum_range hx
    (hn.sub measurable_const))).div_const _

lemma measurable_bcucbIndex [MeasurableSingletonClass α] (L : α → ℝ) (t : ℕ) (k : α) :
    Measurable fun p : Source α × (Fin t → α × ℝ) ↦ bcucbIndex L p.1 p.2 k := by
  have hucb : Measurable fun p : Source α × (Fin t → α × ℝ) ↦
      BatchedBandits.ucbIndex (pairsHist p.2) k :=
    (BatchedBandits.measurable_ucbIndex k).comp ((measurable_pairsHist t).comp measurable_snd)
  have hcap : Measurable fun p : Source α × (Fin t → α × ℝ) ↦
      blockMean p.1 (bcucbBlock L t) k + L k + bcucbMargin L :=
    (((measurable_blockMean _ k).comp measurable_fst).add_const _).add_const _
  unfold bcucbIndex
  refine Measurable.ite ?_ (hucb.min hcap) hucb
  exact measurableSet_le measurable_const
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))

lemma measurable_bcucbArm [Countable α] [Nonempty α] [MeasurableSingletonClass α] {K : ℕ}
    (e : Fin K ≃ α) (L : α → ℝ) (t : ℕ) : Measurable (bcucbArm e L t) := by
  unfold bcucbArm
  by_cases ht : t < K
  · simp only [ht, ↓reduceDIte]
    exact measurable_const
  · simp only [ht, ↓reduceDIte]
    exact BatchedBandits.measurable_firstArgmax e fun k ↦ measurable_bcucbIndex L t k

/-- The learner **`BC-UCB`** [INC-P010, Definition `def:bcucb` and Algorithm `alg:bcucb`], for
`L ∈ (0,1)^K` and the enumeration `e` of the arms: deterministic, it pulls `c_{t+1} = e t` at the
rounds `t < K` (the paper's rounds `1, …, K`), and at the round `t ≥ K` (the paper's round `t + 1`)
the first arm, in the order `c_1, …, c_K`, that maximises `U_k(t)` (`bcucbArm`). -/
noncomputable def TransferAlgorithm.bcucb [Countable α] [Nonempty α] [MeasurableSingletonClass α]
    {K : ℕ} (e : Fin K ≃ α) (L : α → ℝ) : TransferAlgorithm α where
  policy t := Kernel.deterministic (bcucbArm e L t) (measurable_bcucbArm e L t)

/-- `BC-UCB` is deterministic: its action at the round `t` is the Dirac mass at `bcucbArm`. -/
lemma bcucb_policy [Countable α] [Nonempty α] [MeasurableSingletonClass α] {K : ℕ}
    (e : Fin K ≃ α) (L : α → ℝ) (t : ℕ) (p : Source α × (Fin t → α × ℝ)) :
    (TransferAlgorithm.bcucb e L).policy t p = Measure.dirac (bcucbArm e L t p) := by
  simp [TransferAlgorithm.bcucb, Kernel.deterministic_apply]

omit [MeasurableSpace α]

/-! ### The stack model -/

omit [DecidableEq α] in
/-- The **stack model** [INC-P010, Definition `def:stack`]: the history of the first `n` rounds
of the deterministic bandit algorithm with choice functions `f` (the arm of the round `i` is
`f i` of the history of the rounds `< i`) when the rewards of the arm `k` are the successive values
`X k 0, X k 1, …` of its stack: the pull of `k` that follows `u` earlier pulls of `k` returns
`X k u` (the paper's `u + 1`-th pull returns `X_{k,u+1}`; indices from `0`). -/
noncomputable def stackHist (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) :
    (n : ℕ) → Fin n → α × ℝ
  | 0 => Fin.elim0
  | n + 1 =>
    Fin.snoc (α := fun _ ↦ α × ℝ) (stackHist f X n)
      (f n (stackHist f X n), X (f n (stackHist f X n)) (onlineCount (f n (stackHist f X n))
        (stackHist f X n)))

omit [DecidableEq α] in
/-- One round of the stack model: the arm `a = f n h` is pulled and receives the value of its stack
at the number of its earlier pulls. -/
lemma stackHist_succ (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) (n : ℕ) :
    stackHist f X (n + 1) = Fin.snoc (α := fun _ ↦ α × ℝ) (stackHist f X n)
      (f n (stackHist f X n), X (f n (stackHist f X n)) (onlineCount (f n (stackHist f X n))
        (stackHist f X n))) := rfl

/-! ### The counting terms of the proof of `thm:main`(b) -/

section Terms

variable [Fintype α]

open Classical in
/-- The term `E_on = ∑_{t=K}^{T-1} 1(UCB_k(t) < m)` [INC-P010, Definition `def:terms`] of an online
history `h` of `T` rounds, for the arm `k` (the paper's optimal arm `k⋆`) and the level `m` (the
paper's `μ⋆`): the number of rounds `t ∈ [K, T)` (0-based; `t` indexes the history of the first
`t` rounds) at which the UCB1 index of `k` on the first `t` rounds is below `m`. -/
noncomputable def onlineTerm (k : α) (m : ℝ) {T : ℕ} (h : Fin T → α × ℝ) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
    BatchedBandits.ucbIndex (pairsHist (Fin.take t t.isLt.le h)) k < m).card

open Classical in
/-- The term `E_cap = ∑_{t=K}^{T-1} 1(Γ_k(t) < m)` [INC-P010, Definition `def:terms`]: the number
of rounds `t ∈ [K, T)` at which the cap of the arm `k` (the paper's `k⋆`) for the source data `s` is
below the level `m` (the paper's `μ⋆`). It depends on the source data only. -/
noncomputable def capTerm (L : α → ℝ) (s : Source α) (k : α) (m : ℝ) (T : ℕ) : ℕ :=
  ((Finset.Ico (Fintype.card α) T).filter fun t ↦ bcucbCap L s t k < (m : EReal)).card

open Classical in
/-- The term `E_sub = ∑_{t=K}^{T-1} 1(A_{t+1} = a, N_a(t) ≥ ℓ, UCB_a(t) ≥ m)`
[INC-P010, Definition `def:terms`] of an online history `h` of `T` rounds: the number of rounds
`t ∈ [K, T)` (0-based; the paper's round `t + 1`) at which the arm `a` is pulled, had been pulled at
least `ℓ` times in the rounds `< t`, and has a UCB1 index on the first `t` rounds at least `m`. -/
noncomputable def subTerm (a : α) (m : ℝ) (ℓ : ℕ) {T : ℕ} (h : Fin T → α × ℝ) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (h t).1 = a ∧
    ℓ ≤ onlineCount a (Fin.take t t.isLt.le h) ∧
    m ≤ BatchedBandits.ucbIndex (pairsHist (Fin.take t t.isLt.le h)) a).card

end Terms

end Incognita.TransferBandits
