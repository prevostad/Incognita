/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStaircase

/-! # P001, `lem:staircase`: the properties of the staircase paths

The proof of the frozen statement `Incognita.Statements.P001.staircase_properties`.

With `s_n = ∑_{r < n} ℓ_r` and `G_n(t) = max(t - s_n, 0)` (the time spent by the path in the rounds
`n, n + 1, …` up to time `t`), the staircase path is, for `t ≥ 0` and `ℓ ≥ 0`,
`Γ(a, ℓ)(t) = ∑_{r < T} (G_r(t) - G_{r+1}(t)) e_{a r} + G_T(t) e_{a T}`
(`staircase_eq_formula`). Each coefficient is a nondecreasing continuous function of `t`, and
the coefficients telescope to `G_0(t) = t`: continuity, monotonicity, `∑_k Γ_k(t) = t` and the
allocation follow.

The bound `‖Γ(a, ℓ)(t) - Γ(a, ℓ')(t)‖₁ ≤ 2 ‖ℓ - ℓ'‖₁` follows from the bound on the coefficients
`abs_coeff_sub_le` (with `t = t'`):
`∑_{r < T} |Δ(G_r - G_{r+1})| + |ΔG_T| ≤ |t - t'| + 2 ‖ℓ - ℓ'‖₁`, proved by induction on `T`,
removing the first round (after it, the path restarts at time `max(t - ℓ_0, 0)`). The paper
changes the round lengths one at a time instead; both are the triangle inequality.

The round lengths are indexed by `ℕ` in the lemmas on the coefficients (`L : ℕ → ℝ`, with
`L r = ℓ r` for `r < T`), so that the induction on `T` removes the first round by
`Finset.sum_range_succ'`.

## Main statements

* `Incognita.P001.staircase_properties` [INC-P001, Lemma `lem:staircase`].
-/

@[expose] public section

open Finset

namespace Incognita.P001

/-- `x ↦ max(x, 0) - max(x - a, 0)` (the time spent in a round of length `a ≥ 0`) is
nondecreasing. -/
lemma max_sub_max_sub_mono {a x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) :
    max x 0 - max (x - a) 0 ≤ max y 0 - max (y - a) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- The step of the induction of `abs_coeff_sub_le`: the first round of lengths `a`, `b`, started
at the times `t`, `t'`; the rest of the path restarts at `max(t - a, 0)`, `max(t' - b, 0)`. -/
lemma abs_first_round_le {a b : ℝ} (ha : 0 ≤ a) (t t' : ℝ) :
    |(max t 0 - max (t - a) 0) - (max t' 0 - max (t' - b) 0)| +
        |max (t - a) 0 - max (t' - b) 0| ≤ |t - t'| + 2 * |a - b| := by
  have h1 : |max (t' - a) 0 - max (t' - b) 0| ≤ |a - b| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [abs_sub_comm]
    ring_nf
  have h2 : |(max t 0 - max (t - a) 0) - (max t' 0 - max (t' - a) 0)| +
      |max (t - a) 0 - max (t' - a) 0| ≤ |t - t'| := by
    have h0 := abs_max_sub_max_le_abs t t' 0
    rcases le_total t t' with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 (max_sub_max_sub_mono ha h)),
        abs_of_nonpos (sub_nonpos.2 (max_le_max (by linarith) le_rfl))]
      linarith [le_abs_self (max t 0 - max t' 0), neg_abs_le (max t 0 - max t' 0)]
    · rw [abs_of_nonneg (sub_nonneg.2 (max_sub_max_sub_mono ha h)),
        abs_of_nonneg (sub_nonneg.2 (max_le_max (by linarith) le_rfl))]
      linarith [le_abs_self (max t 0 - max t' 0), neg_abs_le (max t 0 - max t' 0)]
  have h3 := abs_sub_le ((max t 0 - max (t - a) 0)) (max t' 0 - max (t' - a) 0)
    (max t' 0 - max (t' - b) 0)
  have h4 := abs_sub_le (max (t - a) 0) (max (t' - a) 0) (max (t' - b) 0)
  have h5 : |(max t' 0 - max (t' - a) 0) - (max t' 0 - max (t' - b) 0)| =
      |max (t' - a) 0 - max (t' - b) 0| := by
    rw [← abs_neg]
    ring_nf
  linarith

/-- After the first round, the path restarts at time `max(t - L_0, 0)` with the round lengths
`L_1, L_2, …`: `G_{n+1}(t) = G'_n(max(t - L_0, 0))`. -/
lemma max_sub_sum_range_succ {L : ℕ → ℝ} (hL : ∀ r, 0 ≤ L r) (t : ℝ) (n : ℕ) :
    max (t - ∑ i ∈ range (n + 1), L i) 0 =
      max (max (t - L 0) 0 - ∑ i ∈ range n, L (i + 1)) 0 := by
  have hS : 0 ≤ ∑ i ∈ range n, L (i + 1) := sum_nonneg fun i _ ↦ hL _
  rw [sum_range_succ']
  simp only [max_def]
  split_ifs <;> linarith

/-- The bound on the coefficients of two staircase paths, at the times `t` and `t'`:
`∑_{r < T} |Δ(G_r - G_{r+1})| + |ΔG_T| ≤ |t - t'| + 2 ∑_{r < T} |L_r - L'_r|`, with
`G_n(t) = max(t - ∑_{i < n} L_i, 0)`. By induction on `T`, removing the first round. Only the
nonnegativity of `L` is used. -/
lemma abs_coeff_sub_le (T : ℕ) :
    ∀ (L L' : ℕ → ℝ), (∀ r, 0 ≤ L r) → (∀ r, 0 ≤ L' r) → ∀ t t' : ℝ,
      ∑ r ∈ range T,
          |(max (t - ∑ i ∈ range r, L i) 0 - max (t - ∑ i ∈ range (r + 1), L i) 0) -
            (max (t' - ∑ i ∈ range r, L' i) 0 - max (t' - ∑ i ∈ range (r + 1), L' i) 0)| +
        |max (t - ∑ i ∈ range T, L i) 0 - max (t' - ∑ i ∈ range T, L' i) 0| ≤
      |t - t'| + 2 * ∑ r ∈ range T, |L r - L' r| := by
  induction T with
  | zero =>
    intro L L' _ _ t t'
    simpa using abs_max_sub_max_le_abs t t' 0
  | succ T ih =>
    intro L L' hL hL' t t'
    have h := ih (fun i ↦ L (i + 1)) (fun i ↦ L' (i + 1)) (fun _ ↦ hL _) (fun _ ↦ hL' _)
      (max (t - L 0) 0) (max (t' - L' 0) 0)
    have h0 := abs_first_round_le (hL 0) t t' (b := L' 0)
    rw [sum_range_succ' _ T, sum_range_succ' (fun r ↦ |L r - L' r|) T]
    simp only [max_sub_sum_range_succ hL, max_sub_sum_range_succ hL', range_zero, sum_empty,
      sub_zero, max_eq_left (le_max_right (t - L 0) 0), max_eq_left (le_max_right (t' - L' 0) 0)]
    linarith

/-- The partial sums of the round lengths, `s_n = ∑_{r < n} ℓ_r` (`n ≤ T`), as sums over
`range n` of an extension `L : ℕ → ℝ` of `ℓ`. -/
lemma sum_filter_lt_eq_sum_range {T : ℕ} {ℓ : Fin T → ℝ} {L : ℕ → ℝ}
    (hL : ∀ r : Fin T, L r = ℓ r) {n : ℕ} (hn : n ≤ T) :
    ∑ r : Fin T with r.val < n, ℓ r = ∑ i ∈ range n, L i := by
  rw [sum_filter]
  simp_rw [← hL]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < n then L i else 0), ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- For `t ≥ 0` and `ℓ ≥ 0`, the staircase path is
`Γ(a, ℓ)(t) = ∑_{r < T} (G_r(t) - G_{r+1}(t)) e_{a r} + G_T(t) e_{a T}` with
`G_n(t) = max(t - s_n, 0)`: with `n` the round in progress at time `t`, the coefficient of
round `r` is `ℓ_r` for `r < n`, `t - s_n` for `r = n`, and `0` after. -/
lemma staircase_eq_formula {α : Type*} [DecidableEq α] {T : ℕ} (a : Fin (T + 1) → α)
    {ℓ : Fin T → ℝ} {L : ℕ → ℝ} (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) {t : ℝ}
    (ht : 0 ≤ t) :
    Incognita.StochasticBandits.LimitGame.staircase a ℓ t =
      ∑ r : Fin T, (max (t - ∑ i ∈ range r, L i) 0 - max (t - ∑ i ∈ range (r + 1), L i) 0) •
          Pi.single (a r.castSucc) 1 +
        max (t - ∑ i ∈ range T, L i) 0 • Pi.single (a (Fin.last T)) 1 := by
  set m := Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ t) T with hm_def
  have hmT : m ≤ T := Nat.findGreatest_le T
  have hmono : ∀ n n', n ≤ n' → ∑ i ∈ range n, L i ≤ ∑ i ∈ range n', L i := fun n n' h ↦
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun i _ _ ↦ hL0 i
  have hSm : ∑ i ∈ range m, L i ≤ t := by
    have h : ∑ r : Fin T with r.val < m, ℓ r ≤ t :=
      Nat.findGreatest_spec (P := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ t) (Nat.zero_le T)
        (by simp [ht])
    rwa [sum_filter_lt_eq_sum_range hL hmT] at h
  have hgt : ∀ n, m < n → n ≤ T → t < ∑ i ∈ range n, L i := fun n h1 h2 ↦ by
    have h : ¬ ∑ r : Fin T with r.val < n, ℓ r ≤ t := Nat.findGreatest_is_greatest h1 h2
    rw [sum_filter_lt_eq_sum_range hL h2] at h
    exact lt_of_not_ge h
  have hG_le : ∀ n ≤ m, max (t - ∑ i ∈ range n, L i) 0 = t - ∑ i ∈ range n, L i := fun n h ↦
    max_eq_left (by linarith [hmono n m h])
  have hG_gt : ∀ n, m < n → n ≤ T → max (t - ∑ i ∈ range n, L i) 0 = 0 := fun n h1 h2 ↦
    max_eq_right (by linarith [hgt n h1 h2])
  have hstep : ∀ r : Fin T, max (t - ∑ i ∈ range r, L i) 0 -
      max (t - ∑ i ∈ range (r + 1), L i) 0 =
        (if r.val < m then ℓ r else 0) +
          (if r.val = m then t - ∑ i ∈ range m, L i else 0) := fun r ↦ by
    rcases lt_trichotomy r.val m with h | h | h
    · rw [hG_le r h.le, hG_le (r + 1) h, sum_range_succ, hL]
      simp only [h, h.ne, ↓reduceIte]
      ring
    · rw [hG_le r h.le, hG_gt (r + 1) (by omega) r.isLt]
      simp only [h, lt_irrefl, ↓reduceIte]
      ring
    · rw [hG_gt r h r.isLt.le, hG_gt (r + 1) (by omega) r.isLt]
      simp only [h.ne', (lt_asymm h), ↓reduceIte]
      ring
  change (∑ r : Fin T with r.val < m, ℓ r • Pi.single (a r.castSucc) 1) +
      (t - ∑ r : Fin T with r.val < m, ℓ r) • Pi.single (a ⟨m, Nat.lt_succ_of_le hmT⟩) 1 = _
  rw [sum_filter_lt_eq_sum_range hL hmT, sum_filter]
  simp_rw [hstep, add_smul, sum_add_distrib, ite_smul, zero_smul, add_assoc]
  congr 1
  rcases hmT.lt_or_eq with h | h
  · have hr : ∀ r : Fin T, r.val = m ↔ r = ⟨m, h⟩ := fun r ↦ by simp [Fin.ext_iff]
    simp only [hr, sum_ite_eq', mem_univ, ↓reduceIte, hG_gt T h le_rfl, zero_smul, add_zero]
    rfl
  · have hr : ∀ r : Fin T, ¬ r.val = m := fun r ↦ by omega
    simp only [hr, ↓reduceIte, sum_const_zero, zero_add]
    have hlast : (⟨m, Nat.lt_succ_of_le hmT⟩ : Fin (T + 1)) = Fin.last T := Fin.ext h
    rw [hlast, hG_le T h.ge, h]

section Properties

variable {α : Type*} [DecidableEq α] {T : ℕ} (a : Fin (T + 1) → α) {ℓ : Fin T → ℝ}
  {L : ℕ → ℝ}

/-- The staircase path is continuous on `[0, ∞)`. -/
lemma staircase_continuousOn (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) :
    ContinuousOn (Incognita.StochasticBandits.LimitGame.staircase a ℓ) (Set.Ici 0) := by
  have hc : Continuous fun t : ℝ ↦
      ∑ r : Fin T, (max (t - ∑ i ∈ range r, L i) 0 - max (t - ∑ i ∈ range (r + 1), L i) 0) •
          Pi.single (a r.castSucc) (1 : ℝ) +
        max (t - ∑ i ∈ range T, L i) 0 • Pi.single (a (Fin.last T)) 1 := by
    fun_prop
  exact hc.continuousOn.congr fun t ht ↦ staircase_eq_formula a hL hL0 ht

/-- Each coordinate of the staircase path is nondecreasing on `[0, ∞)`. -/
lemma staircase_monotoneOn (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) (k : α) :
    MonotoneOn (fun t ↦ Incognita.StochasticBandits.LimitGame.staircase a ℓ t k)
      (Set.Ici 0) := by
  have he : ∀ i k : α, 0 ≤ (Pi.single i 1 : α → ℝ) k := fun _ ↦ Pi.single_nonneg.2 zero_le_one
  intro s hs t ht hst
  simp only [staircase_eq_formula a hL hL0 hs, staircase_eq_formula a hL hL0 ht, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine add_le_add (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_
    (he _ _)) (mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl)
    (he _ _))
  simp only [sum_range_succ, ← sub_sub]
  exact max_sub_max_sub_mono (hL0 r) (by linarith)

/-- The coordinates of the staircase path sum to the time: `∑_k Γ_k(a, ℓ)(t) = t`. -/
lemma sum_staircase [Fintype α] (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ k, Incognita.StochasticBandits.LimitGame.staircase a ℓ t k = t := by
  simp only [staircase_eq_formula a hL hL0 ht, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, sum_add_distrib]
  rw [sum_comm]
  simp only [← mul_sum, sum_pi_single', mem_univ, ↓reduceIte, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ max (t - ∑ i ∈ range r, L i) 0 -
    max (t - ∑ i ∈ range (r + 1), L i) 0) T, sum_range_sub']
  simp [ht]

/-- The staircase path starts at `0`. -/
lemma staircase_zero (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) :
    Incognita.StochasticBandits.LimitGame.staircase a ℓ 0 = 0 := by
  have hG : ∀ n, max (0 - ∑ i ∈ range n, L i) 0 = 0 := fun n ↦
    max_eq_right (by linarith [sum_nonneg fun i (_ : i ∈ range n) ↦ hL0 i])
  rw [staircase_eq_formula a hL hL0 le_rfl]
  simp only [hG, sub_self, zero_smul, sum_const_zero, add_zero]

/-- Two staircase paths with the same arms are at `ℓ¹` distance at most `2 ‖ℓ - ℓ'‖₁`, from the
bound on the coefficients `abs_coeff_sub_le`. -/
lemma sum_abs_staircase_sub_le [Fintype α] {ℓ' : Fin T → ℝ} {L' : ℕ → ℝ}
    (hL : ∀ r : Fin T, L r = ℓ r) (hL0 : ∀ i, 0 ≤ L i) (hL' : ∀ r : Fin T, L' r = ℓ' r)
    (hL0' : ∀ i, 0 ≤ L' i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k, |Incognita.StochasticBandits.LimitGame.staircase a ℓ t k -
        Incognita.StochasticBandits.LimitGame.staircase a ℓ' t k| ≤
      2 * ∑ r, |ℓ r - ℓ' r| := by
  have he : ∀ i k : α, 0 ≤ (Pi.single i 1 : α → ℝ) k := fun _ ↦ Pi.single_nonneg.2 zero_le_one
  have h := abs_coeff_sub_le T L L' hL0 hL0' t t
  rw [sub_self, abs_zero, zero_add, ← Fin.sum_univ_eq_sum_range (fun r ↦ |L r - L' r|) T,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ |(max (t - ∑ i ∈ range r, L i) 0 -
      max (t - ∑ i ∈ range (r + 1), L i) 0) - (max (t - ∑ i ∈ range r, L' i) 0 -
      max (t - ∑ i ∈ range (r + 1), L' i) 0)|) T] at h
  simp only [hL, hL'] at h
  refine le_trans ?_ h
  simp only [staircase_eq_formula a hL hL0 ht, staircase_eq_formula a hL' hL0' ht, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc _ ≤ ∑ k, (∑ r : Fin T, |(max (t - ∑ i ∈ range r, L i) 0 -
          max (t - ∑ i ∈ range (r + 1), L i) 0) - (max (t - ∑ i ∈ range r, L' i) 0 -
          max (t - ∑ i ∈ range (r + 1), L' i) 0)| * (Pi.single (a r.castSucc) 1 : α → ℝ) k +
        |max (t - ∑ i ∈ range T, L i) 0 - max (t - ∑ i ∈ range T, L' i) 0| *
          (Pi.single (a (Fin.last T)) 1 : α → ℝ) k) := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [add_sub_add_comm, ← sum_sub_distrib]
        exact (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun r _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_nonneg (he _ _)]))
          (by rw [← sub_mul, abs_mul, abs_of_nonneg (he _ _)]))
    _ = _ := by
        rw [sum_add_distrib, sum_comm]
        simp only [← mul_sum, sum_pi_single', mem_univ, ↓reduceIte, mul_one]

end Properties

/-- Nonnegative round lengths `ℓ : Fin T → ℝ` extend to nonnegative round lengths `L : ℕ → ℝ`
(by `0` after the round `T`), the form of the lemmas on the coefficients. -/
lemma exists_nat_extension {T : ℕ} {ℓ : Fin T → ℝ} (hℓ : ∀ r, 0 ≤ ℓ r) :
    ∃ L : ℕ → ℝ, (∀ r : Fin T, L r = ℓ r) ∧ ∀ i, 0 ≤ L i :=
  ⟨fun i ↦ if h : i < T then ℓ ⟨i, h⟩ else 0, fun r ↦ by simp, fun i ↦ by
    dsimp only
    split_ifs
    exacts [hℓ _, le_rfl]⟩

/-- [INC-P001, Lemma `lem:staircase`] Let `T ≥ 1`, `α = (α_1, …, α_{T+1}) ∈ [K]^{T+1}` and
`ℓ = (ℓ_0, …, ℓ_{T-1}) ∈ [0, ∞)^T`, and let `Γ(α, ℓ) : [0, ∞) → ℝ^K` be the staircase path. Then
`Γ(α, ℓ)` is continuous, each coordinate is nondecreasing, `∑_k Γ_k(α, ℓ)(t) = t` (so
`Γ(α, ℓ)|_{[0,1]} ∈ 𝒜`), and for every `ℓ' ∈ [0, ∞)^T`,
`sup_{t ≥ 0} ‖Γ(α, ℓ)(t) - Γ(α, ℓ')(t)‖₁ ≤ 2 ‖ℓ - ℓ'‖₁`.

The proof does not use `T ≥ 1` (`_hT`) nor `K ≥ 2` (`Nontrivial α`; `nolint unusedArguments`:
the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem staircase_properties
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (T : ℕ) (_hT : 1 ≤ T) (a : Fin (T + 1) → α) (ℓ : Fin T → ℝ) (hℓ : ∀ r, 0 ≤ ℓ r) :
    ContinuousOn (Incognita.StochasticBandits.LimitGame.staircase a ℓ) (Set.Ici 0) ∧
    (∀ k : α, MonotoneOn (fun t ↦ Incognita.StochasticBandits.LimitGame.staircase a ℓ t k)
      (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∑ k, Incognita.StochasticBandits.LimitGame.staircase a ℓ t k = t) ∧
    (∃ τ ∈ Incognita.StochasticBandits.LimitGame.allocations α,
      ∀ t : unitInterval, τ t = Incognita.StochasticBandits.LimitGame.staircase a ℓ t) ∧
    ∀ ℓ' : Fin T → ℝ, (∀ r, 0 ≤ ℓ' r) → ∀ t : ℝ, 0 ≤ t →
      ∑ k, |Incognita.StochasticBandits.LimitGame.staircase a ℓ t k -
          Incognita.StochasticBandits.LimitGame.staircase a ℓ' t k| ≤
        2 * ∑ r, |ℓ r - ℓ' r| := by
  obtain ⟨L, hL, hL0⟩ := exists_nat_extension hℓ
  have hc := staircase_continuousOn a hL hL0
  refine ⟨hc, fun k ↦ staircase_monotoneOn a hL hL0 k, fun t ht ↦ sum_staircase a hL hL0 ht,
    ⟨⟨fun t ↦ Incognita.StochasticBandits.LimitGame.staircase a ℓ t,
      hc.comp_continuous continuous_subtype_val fun t ↦ t.property.1⟩,
      ⟨fun k s t hst ↦ staircase_monotoneOn a hL hL0 k s.property.1 t.property.1 hst, ?_,
        fun t ↦ sum_staircase a hL hL0 t.property.1⟩, fun t ↦ rfl⟩, fun ℓ' hℓ' t ht ↦ ?_⟩
  · ext k
    simp [staircase_zero a hL hL0]
  · obtain ⟨L', hL', hL0'⟩ := exists_nat_extension hℓ'
    exact sum_abs_staircase_sub_le a hL hL0 hL' hL0' ht

end Incognita.P001
