/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.FixedAccuracy
public import Incognita.P007.UCB
public import Incognita.P012.BSP.Leader
public import Incognita.P014.TwoAheadTail

/-! # P014, `thm:explicit`: the explicit bound for TwoAhead at every round

* `TwoAhead.pullCount_le_level_add`: the decomposition of the count with the bound of the targets
  put in, on a run; the wrong estimates enter through a bound `W` of `h_e²` at their ranks `e`.
* `TwoAhead.sum_subopt_leader_le`, `TwoAhead.sum_mean_dev_le`, `TwoAhead.sum_kinf_dev_le`,
  `TwoAhead.sum_mean_over_le`: the expected cost of the four causes of a wrong estimate.
* `TwoAhead.integral_pullCount_le`: [INC-P014, Theorem `thm:explicit`].

The proof does not integrate the tail functions `P_i(y)` of [INC-P014, Lemma `lem:tail`]: on every
run, `h_e²` at a wrong estimate is at most the sum of the squares of the levels at the sub-optimal
leaders and of the squares of the counts at which a statistic is inaccurate, and the expectations of
these sums are the series of the remainder. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset LMLExplore.Bandits
open Incognita.BatchedBandits Incognita.BatchedBandits.TwoAhead

open scoped ENNReal

namespace Incognita.P014.TwoAhead

section Run

variable {K : ℕ} {α Ω : Type*} [DecidableEq α] [Nonempty α] [Finite α]
  {e : Fin K ≃ α} {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ} {Δ X : ℝ} {i₀ : ℕ}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- [INC-P014, proof of Theorem `thm:explicit`, the bound before the expectation] Let `t` be at most
`t_{j+1}`, `j ≥ i₀ + 3`, and let `W` be at least `h_i²` for every rank `i₀ + 2 ≤ i ≤ j` at which `a`
does not lead and its estimate is wrong. Then `N_a(t)` is at most the main term at the level
`lev_t`, plus `t_{i₀+3} + 3`, the batches that `a` leads and `2 X² W`. -/
lemma pullCount_le_level_add (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))
    (hin : IsInput g lev U) (hfit : LevelFits g lev U Δ X i₀) (hΔ : 0 < Δ) (hX : 1 ≤ X)
    {k : ℝ} (hk : 2 * Δ ^ 2 ≤ k) {a : α} {j : ℕ} (hj : i₀ + 3 ≤ j) {t : ℕ} (ht1 : g.t 1 ≤ t)
    (ht : t ≤ g.t (j + 1)) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ i, i₀ + 2 ≤ i → i ≤ j → a ≠ leader e g U i (history O A Y (g.t i) ω) →
      ¬ (kinfHat e g U i (history O A Y (g.t i) ω) a ≠ ⊤ ∧
        |(kinfHat e g U i (history O A Y (g.t i) ω) a).toReal - k| ≤ margin g lev i / 4 * k) →
      lev (g.t i) ^ 2 ≤ W) :
    (pullCount A a t ω : ℝ) ≤ lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 +
      g.t (i₀ + 3) + ∑ i ∈ Finset.Ico (i₀ + 3) (j + 1),
        (if leader e g U i (history O A Y (g.t i) ω) = a then (g.t (i + 1) : ℝ) - g.t i else 0) +
      2 * X ^ 2 * W := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hlt := hin.one_le_level t ht1
  set R := lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 + 2 * X ^ 2 * W with hR
  have hR1 : 0 ≤ lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hM : ∀ i, i₀ + 3 ≤ i → a ≠ leader e g U i (history O A Y (g.t i) ω) →
      ∀ u, g.t i < u → u ≤ g.t (i + 1) → u ≤ t →
        target e g lev U i (history O A Y (g.t i) ω) u a ≤ ⌊R⌋₊ := by
    intro i hi hne u hu1 hu2 hut
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, i = ℓ + 1 := ⟨i - 1, by omega⟩
    have hg1 : g.t 1 ≤ g.t ℓ := g.strictMono.monotone (by omega)
    have hℓj : ℓ + 1 < j + 1 := g.strictMono.lt_iff_lt.mp (hu1.trans_le (hut.trans ht))
    refine Nat.le_floor ?_
    by_cases hG : ∀ i, i = ℓ ∨ i = ℓ + 1 → a ≠ leader e g U i (history O A Y (g.t i) ω) →
        kinfHat e g U i (history O A Y (g.t i) ω) a ≠ ⊤ ∧
        |(kinfHat e g U i (history O A Y (g.t i) ω) a).toReal - k| ≤ margin g lev i / 4 * k
    · -- the estimates are right: the main term
      have hgl : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone ℓ.le_succ
      have h1 := target_le hrun hfit hin hΔ hk (by omega) (by omega) hne hG hu1 hu2
      have h2 : lev u ≤ lev t := hin.level_mono _ _ (by omega) hut
      have h3 := hin.one_le_level u (by omega)
      refine h1.trans ?_
      have h4 : lev u / k + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / k + 3 ≤
          lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 := by gcongr
      have h5 : 0 ≤ 2 * X ^ 2 * W := by positivity
      linarith
    · -- a wrong estimate: the net
      push Not at hG
      obtain ⟨i, hi', hne', hbad⟩ := hG
      have h1 := hW i (by omega) (by omega) hne' fun h ↦ absurd (hbad h.1) (not_lt.mpr h.2)
      have hl := hin.one_le_level _ (hg1.trans (g.strictMono.monotone ℓ.le_succ))
      have hli := hin.one_le_level (g.t i) (g.strictMono.monotone (by omega))
      have h2 : lev (g.t (ℓ + 1)) ≤ X * lev (g.t i) := by
        rcases hi' with rfl | rfl
        · exact hfit.level_succ_le _ (by omega)
        · exact le_mul_of_one_le_left (by linarith) hX
      have h3 : (target e g lev U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) u a : ℝ) ≤
          ⌈lev (g.t (ℓ + 1)) ^ 2⌉₊ := by
        exact Nat.cast_le.mpr ((target_le_net _ _ _ _).trans (hin.net_succ_le (ℓ + 1) (by omega)))
      have h4 := (Nat.ceil_lt_add_one (sq_nonneg (lev (g.t (ℓ + 1))))).le
      have h5 : 1 ≤ lev (g.t (ℓ + 1)) ^ 2 := one_le_pow₀ hl
      have h6 : lev (g.t (ℓ + 1)) ^ 2 ≤ X ^ 2 * W := by
        calc lev (g.t (ℓ + 1)) ^ 2 ≤ (X * lev (g.t i)) ^ 2 := by gcongr
          _ = X ^ 2 * lev (g.t i) ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
  have h := (Nat.cast_le (α := ℝ)).mpr
    (pullCount_le_add_sum_add hrun (by omega) (by omega : i₀ + 3 ≤ j + 1) hM t le_rfl ht)
  push_cast at h
  have h1 : ∀ i, ((if leader e g U i (history O A Y (g.t i) ω) = a then
      g.t (i + 1) - g.t i else 0 : ℕ) : ℝ) =
      if leader e g U i (history O A Y (g.t i) ω) = a then (g.t (i + 1) : ℝ) - g.t i else 0 :=
    fun i ↦ by
      split_ifs
      · rw [Nat.cast_sub (g.strictMono.monotone i.le_succ)]
      · simp
  simp only [Nat.cast_ite, Nat.cast_zero] at h h1
  simp only [h1] at h
  linarith [Nat.floor_le hR0]

end Run

/-! ### The expected cost of the four causes -/

/-- The partial sums of the series `Σ(p, c, q)`. -/
lemma sum_Icc_le_series (p : ℝ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ (1 / q)) ≤ series p c q := by
  have h := (summable_series p hc hq).sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
  refine le_trans (le_of_eq ?_) h
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n : ℕ ↦ (n : ℝ) ^ p *
    Real.exp (-c * (n : ℝ) ^ (1 / q))) 0 N 1]
  rfl

/-- A weighted sum of probabilities, from real bounds of the probabilities. -/
private lemma sum_ofReal_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ℕ}
    {S : ℕ → Set Ω} {b p : ℕ → ℝ} (hb : ∀ n ∈ s, 0 ≤ b n) (hp : ∀ n ∈ s, 0 ≤ p n)
    (hP : ∀ n ∈ s, P (S n) ≤ ENNReal.ofReal (p n)) {C : ℝ} (hC : ∑ n ∈ s, b n * p n ≤ C) :
    ∑ n ∈ s, ENNReal.ofReal (b n) * P (S n) ≤ ENNReal.ofReal C := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hC)
  rw [ENNReal.ofReal_sum_of_nonneg fun n hn ↦ mul_nonneg (hb n hn) (hp n hn)]
  refine sum_le_sum fun n hn ↦ ?_
  rw [ENNReal.ofReal_mul (hb n hn)]
  gcongr
  exact hP n hn

/-- The union bound over the arms. -/
lemma measure_exists_arm_le {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : α → Ω → Prop} {x : ℝ} (h : ∀ c, P {ω | Φ c ω} ≤ ENNReal.ofReal x) :
    P {ω | ∃ c, Φ c ω} ≤ ENNReal.ofReal (Fintype.card α * x) := by
  rw [Set.ofPred_exists, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun c _ ↦ h c).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

section Law

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- [INC-P014, proof of Lemma `lem:tail`, Step 2] The probability that, at some cutoff with `n`
pulls of an arm, its empirical mean is wrong by more than `ρ n^(-1/3)`. -/
lemma measure_exists_mean_dev_le [Fintype α] (hν : ν ∈ unitBandits α) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ}
    (hn : 1 ≤ n) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧
        ρ * (n : ℝ) ^ (-(1 / 3 : ℝ)) <
          |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)|} ≤
    ENNReal.ofReal (Fintype.card α * (2 * Real.exp (-(2 * ρ ^ 2) * (n : ℝ) ^ (1 / 3 : ℝ)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * n = (n : ℝ) ^ (1 / 3 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  rw [← h, show -(2 * ρ ^ 2) * (((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * n) =
    -(2 * (ρ * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * n) by ring]
  exact measure_exists_arm_le fun c ↦
    measure_exists_pullCount_eq_lt_abs_sub_le hν c hn (by positivity)

/-- [INC-P014, proof of Lemma `lem:tail`, Step 4] The probability that, at some cutoff with `n`
pulls of an arm, its empirical mean is too large by more than `(1 - μ) / 2`. -/
lemma measure_exists_mean_over_le [Fintype α] [Nonempty α] (hν : ν ∈ unitBandits α) {μ : ℝ}
    (hμ : μ < 1) {n : ℕ} (hn : 1 ≤ n) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧
        ∫ y, id y ∂(ν c) + (1 - μ) / 2 <
          HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c} ≤
    ENNReal.ofReal (Fintype.card α * Real.exp (-((1 - μ) ^ 2 / 2) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1μ : 0 < 1 - μ := by linarith
  refine measure_exists_arm_le fun c ↦ (measure_mono fun ω hω ↦ ?_).trans
    ((P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le (hν.1 c) n
      (y := n * ((1 - μ) / 2)) (by positivity)).trans_eq ?_)
  · obtain ⟨s, hs, h⟩ := hω
    refine ⟨s, hs, ?_⟩
    rw [P012.BSP.pseudoMean_zero_history, empMean, hs, lt_div_iff₀ hn0] at h
    linarith
  · rw [show -2 * (n * ((1 - μ) / 2)) ^ 2 / n = -((1 - μ) ^ 2 / 2) * n by field_simp]

/-- [INC-P014, proof of Theorem `thm:explicit`, the term of `P_2`] The cost of the empirical means
that are wrong by more than `ρ n^(-1/3)`. -/
lemma sum_mean_dev_le [Fintype α] (hν : ν ∈ unitBandits α) {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 ≤ w)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (w * (n : ℝ) ^ 2) *
      trajMeasure alg (Environment.bandit ν) {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧
        ρ * (n : ℝ) ^ (-(1 / 3 : ℝ)) <
          |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)|} ≤
    ENNReal.ofReal (w * (2 * Fintype.card α * series 2 (2 * ρ ^ 2) 3)) := by
  refine sum_ofReal_mul_le (fun n _ ↦ by positivity) (fun n _ ↦ by positivity)
    (fun n hn ↦ measure_exists_mean_dev_le hν hρ (mem_Icc.mp hn).1) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_Icc_le_series 2 (by positivity : 0 < 2 * ρ ^ 2) three_pos N) (by positivity)) hw)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.rpow_two]
  ring

/-- [INC-P014, proof of Theorem `thm:explicit`, the term of `P_3`] The cost of the empirical
divergences of `c` that are wrong by more than `ζ (κ̄ n)^(-1/3) / 8`. -/
lemma sum_kinf_dev_le [Countable α] (hν : ν ∈ unitBandits α) (c : α) {μ k w : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1) (hk : 0 < k) (hkd : k = (dInf unitLaws (ν c) μ).toReal) (hw : 0 ≤ w) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (w * (n : ℝ) ^ 2) *
      trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
        zetaBar k / 8 * (kappaBar μ * n) ^ (-(1 / 3 : ℝ)) <
          |(HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s c μ).toReal - k|} ≤
    ENNReal.ofReal (w * (devConst μ k * series (8 / 3) (devRate μ k) 4)) := by
  have hD : 0 ≤ devConst μ k := by
    have := kappaBar_pos hμ0 hμ
    have : 0 < 1 - μ := by linarith
    unfold devConst
    positivity
  refine sum_ofReal_mul_le (fun n _ ↦ by positivity) (fun n _ ↦ by positivity) (fun n hn ↦
    measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le hν c (mem_Icc.mp hn).1 hμ0 hμ hk hkd) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_Icc_le_series (8 / 3) (rates_pos hμ0 hμ hk).2.1 four_pos N) hD) hw)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [show (8 / 3 : ℝ) = (2 : ℕ) + 2 / 3 by norm_num, Real.rpow_add hn0, Real.rpow_natCast]
  ring

/-- [INC-P014, proof of Theorem `thm:explicit`, the term of `P_4`] The cost of the empirical means
that are too large by more than `(1 - μ) / 2`. -/
lemma sum_mean_over_le [Fintype α] [Nonempty α] (hν : ν ∈ unitBandits α) {μ w : ℝ} (hμ : μ < 1)
    (hw : 0 ≤ w) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (w * (n : ℝ) ^ 2) *
      trajMeasure alg (Environment.bandit ν) {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧
        ∫ y, id y ∂(ν c) + (1 - μ) / 2 <
          HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c} ≤
    ENNReal.ofReal (w * (Fintype.card α * series 2 ((1 - μ) ^ 2 / 2) 1)) := by
  have h1μ : 0 < 1 - μ := by linarith
  refine sum_ofReal_mul_le (fun n _ ↦ by positivity) (fun n _ ↦ by positivity)
    (fun n hn ↦ measure_exists_mean_over_le hν hμ (mem_Icc.mp hn).1) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_Icc_le_series 2 (by positivity : 0 < (1 - μ) ^ 2 / 2) one_pos N) (Nat.cast_nonneg _)) hw)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [div_one, Real.rpow_one, Real.rpow_two]
  ring

/-- [INC-P014, proof of Theorem `thm:explicit`, Step 1 and the term of `P_1`] The cost of the
sub-optimal leaders: the batches that they lead, and `2 X²` times the squares of the levels. -/
lemma sum_subopt_leader_le [Fintype α] [Nonempty α] (hν : ν ∈ unitBandits α)
    (hsub : ∃ c, 0 < gap ν c) (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)}
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : IsInput g lev U) {X : ℝ} {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : LevelFits g lev U (minGap ν) X i₀) (j : ℕ) :
    ∑ i ∈ Finset.Ico (i₀ + 2) (j + 1),
      ENNReal.ofReal ((g.t (i + 1) : ℝ) - g.t i + 2 * X ^ 2 * lev (g.t i) ^ 2) *
      trajMeasure (twoAhead e g lev U) (Environment.bandit ν) {ω | 0 < gap ν
        (leader e g U i (history IT.obs IT.action IT.feedback (g.t i) ω))} ≤
    ENNReal.ofReal (6 * leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) /
      minGap ν + 2 * X ^ 2 * (1728 * X ^ 2 *
        leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) / minGap ν ^ 3)) := by
  obtain ⟨hΔ, hΔ1⟩ := minGap_pos_le_one hν hsub
  have hC0 : 0 ≤ leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) := by
    obtain ⟨c, -⟩ := hsub
    obtain ⟨-, h1, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν c
    have := kappaBar_pos (h1.1.trans
      (le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c)) hν.2
    unfold leaderConst
    positivity
  set C := leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν)
  set Δ := minGap ν
  have hB (i : ℕ) : 1 ≤ (g.t (i + 1) : ℝ) - g.t i := by
    have : g.t i + 1 ≤ g.t (i + 1) := g.strictMono i.lt_succ_self
    have : (g.t i : ℝ) + 1 ≤ g.t (i + 1) := by exact_mod_cast this
    linarith
  refine sum_ofReal_mul_le (p := fun i ↦ C * Real.exp (-(Δ * lev (g.t (i - 1)) / 12)) *
    (g.t (i + 1) : ℝ) ^ (-(1 + Δ / 6))) (fun i _ ↦ by have := hB i; positivity)
    (fun i _ ↦ by positivity) (fun i hi ↦ ?_) ?_
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, i = ℓ + 2 := ⟨i - 2, by have := mem_Ico.mp hi; omega⟩
    have hi' := (mem_Ico.mp hi).1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_subopt_leader_le hν hsub e hin hfit (by omega) (by omega))
  have hterm : ∀ i ∈ Finset.Ico (i₀ + 2) (j + 1),
      ((g.t (i + 1) : ℝ) - g.t i + 2 * X ^ 2 * lev (g.t i) ^ 2) *
        (C * Real.exp (-(Δ * lev (g.t (i - 1)) / 12)) * (g.t (i + 1) : ℝ) ^ (-(1 + Δ / 6))) ≤
      (C + 2 * X ^ 2 * (X ^ 2 * (288 / Δ ^ 2) * C)) *
        (((g.t (i + 1) : ℝ) - g.t i) * (g.t (i + 1) : ℝ) ^ (-(1 + Δ / 6))) := by
    intro i hi
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, i = ℓ + 1 := ⟨i - 1, by have := mem_Ico.mp hi; omega⟩
    have hi' := (mem_Ico.mp hi).1
    rw [Nat.add_sub_cancel]
    have hl := hin.one_le_level (g.t ℓ) (g.strictMono.monotone (by omega))
    have hl' := hin.one_le_level (g.t (ℓ + 1)) (g.strictMono.monotone (by omega))
    have hs := hfit.level_succ_le ℓ (by omega)
    set h := lev (g.t ℓ)
    set E := Real.exp (-(Δ * h / 12)) with hE
    set T := (g.t (ℓ + 1 + 1) : ℝ) ^ (-(1 + Δ / 6))
    have hT : 0 ≤ T := by positivity
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hhE : h ^ 2 * E ≤ 288 / Δ ^ 2 := by
      have h1 := rpow_mul_exp_neg_mul_le (s := h) (c := Δ / 12) (p := (2 : ℕ)) (by linarith)
        (by positivity) (by norm_num)
      rw [Real.rpow_natCast, Real.rpow_natCast, show Δ / 12 * h = Δ * h / 12 by ring] at h1
      refine h1.trans ?_
      rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
      push_cast
      nlinarith [sq_nonneg Δ, mul_nonneg (sq_nonneg Δ) (sub_nonneg.mpr h2)]
    have h3 : lev (g.t (ℓ + 1)) ^ 2 * E ≤ X ^ 2 * (288 / Δ ^ 2) := by
      calc _ ≤ (X * h) ^ 2 * E := by gcongr
        _ = X ^ 2 * (h ^ 2 * E) := by ring
        _ ≤ _ := by gcongr
    have hBi := hB (ℓ + 1)
    set B := (g.t (ℓ + 1 + 1) : ℝ) - g.t (ℓ + 1)
    calc (B + 2 * X ^ 2 * lev (g.t (ℓ + 1)) ^ 2) * (C * E * T)
        = C * E * (B * T) + 2 * X ^ 2 * (lev (g.t (ℓ + 1)) ^ 2 * E * C) * (1 * T) := by ring
      _ ≤ C * 1 * (B * T) + 2 * X ^ 2 * (X ^ 2 * (288 / Δ ^ 2) * C) * (B * T) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hsum : ∑ i ∈ Finset.Ico (i₀ + 2) (j + 1),
      ((g.t (i + 1) : ℝ) - g.t i) * (g.t (i + 1) : ℝ) ^ (-(1 + Δ / 6)) ≤ 6 / Δ := by
    have h1 := (g.sum_mul_rpow_le (θ := Δ / 6) (by positivity) (j + 2)).trans
      (g.rpow_neg_div_le (θ := Δ / 6) (by positivity))
    rw [one_div_div] at h1
    refine le_trans ?_ h1
    rw [show j + 2 = j + 1 + 1 by ring, ← Finset.sum_Ico_add' (fun i ↦
      ((g.t i : ℝ) - g.t (i - 1)) * (g.t i : ℝ) ^ (-(1 + Δ / 6))) 1 (j + 1) 1]
    simp only [Nat.add_sub_cancel]
    refine sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun i _ _ ↦ ?_
    have := hB i
    positivity
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **The explicit bound at every round** [INC-P014, Theorem `thm:explicit`]. If the levels and the
nets fit the grid from rank `i₀ ≥ 1` with `X ≥ 1`, then for every sub-optimal arm `a` of `ν ∈ 𝒫` and
every `t ≥ t_1`,
`E_ν[N_a(t)] ≤ lev_t / 𝒦_a + 2 X^(1/3) lev_t^(2/3) / 𝒦_a + t_{i₀+3} + 𝓡(ν, a, X)`. -/
lemma integral_pullCount_le [Fintype α] [Nonempty α] (hν : ν ∈ unitBandits α) {a : α}
    (ha : 0 < gap ν a) (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)}
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : IsInput g lev U) {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : LevelFits g lev U (minGap ν) X i₀) {t : ℕ} (ht : g.t 1 ≤ t) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)) ≤
      lev t / (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) /
          (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        g.t (i₀ + 3) + instanceRemainder ν a X := by
  obtain ⟨hΔ, hΔ1⟩ := minGap_pos_le_one hν ⟨a, ha⟩
  obtain ⟨hgap, hma, hka, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν a
  have hleader := fun j ↦ sum_subopt_leader_le hν ⟨a, ha⟩ e hin hi₀ hfit j
  rw [instanceRemainder, remainder]
  set P := trajMeasure (twoAhead e g lev U) (Environment.bandit ν)
  set k := (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal with hkd
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  have hm (c : α) : ∫ y, id y ∂(ν c) ≤ ms :=
    le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  have hk : 2 * minGap ν ^ 2 ≤ k := by
    refine le_trans ?_ hka
    rw [← hgap]
    have := minGap_le ha
    gcongr
  set Δ := minGap ν
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hms0 : 0 ≤ ms := hma.1.trans (hm a)
  have hms1 : ms < 1 := hν.2
  have hκ := kappaBar_pos hms0 hms1
  have hρ : 0 < rhoBar ms k := by
    have : 0 < zetaBar k := lt_min hk0 one_pos
    have : 0 < 1 - ms := by linarith
    unfold rhoBar
    positivity
  have hlt := hin.one_le_level t ht
  set C := leaderConst (Fintype.card α) ms Δ
  have hs (p c q : ℝ) : 0 ≤ series p c q := tsum_nonneg fun n ↦ by positivity
  have hC0 : 0 ≤ C := by unfold C leaderConst; positivity
  have hD : 0 ≤ devConst ms k := by
    have : 0 < 1 - ms := by linarith
    unfold devConst
    positivity
  set c₀ := 6 * C / Δ + 2 * X ^ 2 * (1728 * X ^ 2 * C / Δ ^ 3)
  set c₁ := 2 * X ^ 2 * (2 * Fintype.card α * series 2 (2 * rhoBar ms k ^ 2) 3)
  set c₂ := 2 * X ^ 2 * kappaBar ms ^ 2 * (devConst ms k * series (8 / 3) (devRate ms k) 4)
  set c₃ := 2 * X ^ 2 * X ^ 2 * (Fintype.card α * series 2 ((1 - ms) ^ 2 / 2) 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := mul_nonneg (by positivity) (mul_nonneg (by positivity) (hs _ _ _))
  have hc₂ : 0 ≤ c₂ := mul_nonneg (by positivity) (mul_nonneg hD (hs _ _ _))
  have hc₃ : 0 ≤ c₃ := mul_nonneg (by positivity) (mul_nonneg (by positivity) (hs _ _ _))
  have hmain : 0 ≤ lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k := by positivity
  suffices h : ∫ ω, (pullCount IT.action a t ω : ℝ) ∂P ≤
      lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 + g.t (i₀ + 3) +
        (c₀ + c₁ + c₂ + c₃) by
    refine h.trans_eq ?_
    simp only [c₀, c₁, c₂, c₃]
    ring
  -- the first batches
  rcases le_or_gt t (g.t (i₀ + 3)) with htl | htl
  · have h1 : ∫ ω, (pullCount IT.action a t ω : ℝ) ∂P ≤ ∫ _, (g.t (i₀ + 3) : ℝ) ∂P :=
      integral_mono (integrable_pullCount IT.measurable_action a _) (integrable_const _) fun ω ↦
        Nat.cast_le.mpr ((pullCount_le _ _ _).trans htl)
    rw [integral_const, probReal_univ, one_smul] at h1
    linarith
  -- `t` is in batch `j + 1`
  obtain ⟨j, hj1, hj2⟩ : ∃ j, g.t j < t ∧ t ≤ g.t (j + 1) := by
    refine ⟨g.batchOf (t - 1) - 1, ?_, ?_⟩
    · have := g.t_batchOf_sub_one_le (t - 1)
      omega
    · have := g.lt_t_batchOf (t - 1)
      rw [Nat.sub_add_cancel (g.one_le_batchOf _)]
      omega
  have hj : i₀ + 3 ≤ j := Nat.lt_succ_iff.mp (g.strictMono.lt_iff_lt.mp (htl.trans_le hj2))
  -- the events: a sub-optimal leader, and the three inaccurate statistics at a count
  let S : Fin 4 → ℕ → Set (ℕ → Round Unit α ℝ) := ![
    fun i ↦ {ω | 0 < gap ν (leader e g U i (history IT.obs IT.action IT.feedback (g.t i) ω))},
    fun n ↦ {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧ rhoBar ms k * (n : ℝ) ^ (-(1 / 3 : ℝ)) <
      |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)|},
    fun n ↦ {ω | ∃ s, pullCount IT.action a s ω = n ∧
      zetaBar k / 8 * (kappaBar ms * n) ^ (-(1 / 3 : ℝ)) <
        |(HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a ms).toReal - k|},
    fun n ↦ {ω | ∃ c, ∃ s, pullCount IT.action c s ω = n ∧ ∫ y, id y ∂(ν c) + (1 - ms) / 2 <
      HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c}]
  let b : Fin 4 → ℕ → ℝ := ![fun i ↦ (g.t (i + 1) : ℝ) - g.t i + 2 * X ^ 2 * lev (g.t i) ^ 2,
    fun n ↦ 2 * X ^ 2 * (n : ℝ) ^ 2, fun n ↦ 2 * X ^ 2 * kappaBar ms ^ 2 * (n : ℝ) ^ 2,
    fun n ↦ 2 * X ^ 2 * X ^ 2 * (n : ℝ) ^ 2]
  let s : Fin 4 → Finset ℕ := ![Finset.Ico (i₀ + 2) (j + 1), Finset.Icc 1 (g.t j),
    Finset.Icc 1 (g.t j), Finset.Icc 1 (g.t j)]
  have hB (i : ℕ) : 0 ≤ (g.t (i + 1) : ℝ) - g.t i := sub_nonneg.mpr (g.t_le_t i.le_succ)
  have hb : ∀ i n, 0 ≤ b i n := by
    intro i n
    have := hB n
    fin_cases i <;> simp only [b, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
      positivity
  refine (P000.integral_le_add_toReal_of_ae_le_sum (P := P) (fun ω ↦ Nat.cast_nonneg _)
    (M := lev t / k + 2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) / k + 3 + g.t (i₀ + 3))
    (by positivity) s S hb ?_ (B := ENNReal.ofReal (c₀ + c₁ + c₂ + c₃)) ENNReal.ofReal_ne_top
    ?_).trans_eq (by rw [ENNReal.toReal_ofReal (by positivity)])
  · filter_upwards [ae_run e g lev U hν] with ω ⟨hrun, hY⟩
    have hind (i : Fin 4) (n : ℕ) (w : ℝ) (hw : 0 ≤ w) :
        0 ≤ (S i n).indicator (fun _ ↦ w) ω := Set.indicator_nonneg (fun _ _ ↦ hw) ω
    set W₀ := ∑ i ∈ s 0, (S 0 i).indicator (fun _ ↦ lev (g.t i) ^ 2) ω with hW₀
    set W₁ := ∑ n ∈ s 1, (S 1 n).indicator (fun _ ↦ (n : ℝ) ^ 2) ω with hW₁
    set W₂ := ∑ n ∈ s 2, (S 2 n).indicator (fun _ ↦ (n : ℝ) ^ 2) ω with hW₂
    set W₃ := ∑ n ∈ s 3, (S 3 n).indicator (fun _ ↦ (n : ℝ) ^ 2) ω with hW₃
    have h0 : 0 ≤ W₀ := sum_nonneg fun i _ ↦ hind _ _ _ (sq_nonneg _)
    have h1 : 0 ≤ W₁ := sum_nonneg fun i _ ↦ hind _ _ _ (sq_nonneg _)
    have h2 : 0 ≤ W₂ := sum_nonneg fun i _ ↦ hind _ _ _ (sq_nonneg _)
    have h3 : 0 ≤ W₃ := sum_nonneg fun i _ ↦ hind _ _ _ (sq_nonneg _)
    have hpay (i : Fin 4) {n : ℕ} (hn : n ∈ s i) (hω : ω ∈ S i n) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
        w n ≤ ∑ n ∈ s i, (S i n).indicator (fun _ ↦ w n) ω :=
      (Set.indicator_of_mem hω (fun _ ↦ w n)).symm.le.trans
        (single_le_sum (f := fun n ↦ (S i n).indicator (fun _ ↦ w n) ω)
          (fun n _ ↦ hind i n _ (hw n)) hn)
    have h := pullCount_le_level_add (j := j) (a := a) hrun hin hfit hΔ hX hk hj ht hj2
      (W := W₀ + W₁ + kappaBar ms ^ 2 * W₂ + X ^ 2 * W₃) (by positivity) ?_
    · refine h.trans ?_
      have h4 : ∑ i ∈ Finset.Ico (i₀ + 3) (j + 1),
          (if leader e g U i (history IT.obs IT.action IT.feedback (g.t i) ω) = a
            then (g.t (i + 1) : ℝ) - g.t i else 0) ≤
          ∑ i ∈ s 0, (S 0 i).indicator (fun _ ↦ (g.t (i + 1) : ℝ) - g.t i) ω := by
        refine (sum_le_sum fun i _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (by omega) le_rfl) fun i _ _ ↦ hind 0 i _ (hB i))
        split_ifs with hL
        · exact (Set.indicator_of_mem (s := S 0 i) (show 0 < gap ν _ from hL ▸ ha)
            fun _ ↦ (g.t (i + 1) : ℝ) - g.t i).symm.le
        · exact hind 0 i _ (hB i)
      have h5 : ∑ i, ∑ n ∈ s i, (S i n).indicator (fun _ ↦ b i n) ω =
          ∑ i ∈ s 0, (S 0 i).indicator (fun _ ↦ (g.t (i + 1) : ℝ) - g.t i) ω +
            2 * X ^ 2 * (W₀ + W₁ + kappaBar ms ^ 2 * W₂ + X ^ 2 * W₃) := by
        have hmul (i : Fin 4) (n : ℕ) (w x : ℝ) : (S i n).indicator (fun _ ↦ w * x) ω =
            w * (S i n).indicator (fun _ ↦ x) ω := by
          by_cases hω : ω ∈ S i n <;> simp [hω]
        have hadd (n : ℕ) (w x : ℝ) : (S 0 n).indicator (fun _ ↦ w + x) ω =
            (S 0 n).indicator (fun _ ↦ w) ω + (S 0 n).indicator (fun _ ↦ x) ω := by
          by_cases hω : ω ∈ S 0 n <;> simp [hω]
        rw [Fin.sum_univ_four]
        simp only [b, Matrix.cons_val, hadd, hmul, sum_add_distrib, ← mul_sum]
        ring
      rw [h5]
      linarith
    · -- the causes of a wrong estimate
      intro i hi hij hne hbad
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ, i = ℓ + 2 := ⟨i - 2, by omega⟩
      have hli := hin.one_le_level (g.t (ℓ + 2)) (g.strictMono.monotone (by omega))
      rcases wrong_estimate_cases (k := k) hrun hY hin hfit hΔ hΔ1 hX hms0 hms1 hm hk0 (by omega)
        (by omega : i₀ ≤ ℓ) hbad with hc | ⟨n, hn, hc⟩
      · have := hpay 0 (n := ℓ + 2) (mem_Ico.mpr ⟨hi, by omega⟩) (sub_pos.mpr hc)
          (fun i ↦ lev (g.t i) ^ 2) fun _ ↦ sq_nonneg _
        have : 0 ≤ W₁ + kappaBar ms ^ 2 * W₂ + X ^ 2 * W₃ := by positivity
        linarith
      have hn' : n ∈ Finset.Icc 1 (g.t j) :=
        Finset.Icc_subset_Icc_right (g.strictMono.monotone hij) hn
      rcases hc with ⟨c, hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨c, hc1, hc2⟩
      · have h4 := hpay 1 (n := n) hn' ⟨c, hc2⟩ (fun n ↦ (n : ℝ) ^ 2) fun _ ↦ sq_nonneg _
        have h5 : lev (g.t (ℓ + 2)) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
        have : 0 ≤ W₀ + kappaBar ms ^ 2 * W₂ + X ^ 2 * W₃ := by positivity
        linarith
      · have h4 := hpay 2 (n := n) hn' hc2 (fun n ↦ (n : ℝ) ^ 2) fun _ ↦ sq_nonneg _
        have h5 : lev (g.t (ℓ + 2)) ^ 2 ≤ kappaBar ms ^ 2 * W₂ := by
          calc _ ≤ (kappaBar ms * n) ^ 2 := by gcongr
            _ = kappaBar ms ^ 2 * (n : ℝ) ^ 2 := by ring
            _ ≤ _ := by gcongr
        have : 0 ≤ W₀ + W₁ + X ^ 2 * W₃ := by positivity
        linarith
      · have h4 := hpay 3 (n := n) hn' ⟨c, hc2⟩ (fun n ↦ (n : ℝ) ^ 2) fun _ ↦ sq_nonneg _
        have h5 : lev (g.t (ℓ + 2)) ^ 2 ≤ X ^ 2 * W₃ := by
          calc _ ≤ (X * n) ^ 2 := by gcongr
            _ = X ^ 2 * (n : ℝ) ^ 2 := by ring
            _ ≤ _ := by gcongr
        have : 0 ≤ W₀ + W₁ + kappaBar ms ^ 2 * W₂ := by positivity
        linarith
  · rw [Fin.sum_univ_four, ENNReal.ofReal_add (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃,
      ENNReal.ofReal_add (add_nonneg hc₀ hc₁) hc₂, ENNReal.ofReal_add hc₀ hc₁]
    exact add_le_add (add_le_add (add_le_add (hleader j)
      (sum_mean_dev_le hν hρ (by positivity) _))
      (sum_kinf_dev_le hν a hms0 hms1 hk0 hkd (by positivity) _))
      (sum_mean_over_le hν hms1 (by positivity) _)

end Law

end Incognita.P014.TwoAhead
