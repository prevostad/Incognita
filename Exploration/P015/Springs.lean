/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Service

/-! # P015, `lem:spring`: three springs in series

Draft (not reviewed, namespace `Incognita.Exploration.P015`): it waits for the next proof pull
request of the paper, which moves it to `Incognita/P015/Springs.lean`. It is a complete proof of the
frozen statement `Incognita.Statements.P015.plan_springs` [INC-P015, Lemma `lem:spring`].

Between two batch ends the estimated gap between the old leader `b` and an arm `c` is
closed by a move of either empirical mean, which creates dispersion, or stays open, which is
evidence.

* `two_mul_sub_le_merge`: the dispersion created by a move `v` of a mean is at least
  `p v - p² (1/N - 1/N') / 2` for every force `p`. This dual form of the paper's Step 2 has no
  division by the size of a batch, which can be `0`.
* `dispersion_add_le_succ`: the same for two arms, along a run.
* `spring_energy`: the three springs with the same force (Step 3).
* `budget_le_energy`: the energy when the count has reached the plan (Step 4).
* `spring_of_not_capped`: the lemma for one plan along one run (Step 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
open Incognita.P015

open scoped Topology

namespace Incognita.Exploration.P015

/-! ### The energy of three springs -/

/-- [INC-P015, proof of Lemma `lem:spring`, Step 2] Merging `m` rewards of mean `X` with `N` rewards
of mean `y` gives the mean `y'` and a dispersion that is at least the one of a spring, in the dual
form. -/
lemma two_mul_sub_le_merge {N m y y' X : ℝ} (hN : 0 < N) (hm : 0 ≤ m)
    (h : (N + m) * y' = N * y + m * X) (p : ℝ) :
    2 * p * (y' - y) - p ^ 2 * (1 / N - 1 / (N + m)) ≤
      N * (y - y') ^ 2 + m * (X - y') ^ 2 := by
  rcases hm.eq_or_lt with rfl | hm
  · have hy : y' = y := by
      have : N * (y' - y) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hN.ne')
    simp [hy]
  have hX : X - y' = N * (y' - y) / m := by
    rw [eq_div_iff hm.ne']
    linarith
  have key : N * (y - y') ^ 2 + m * (X - y') ^ 2 -
      (2 * p * (y' - y) - p ^ 2 * (1 / N - 1 / (N + m))) =
      N * (N + m) / m * (y' - y - p * m / (N * (N + m))) ^ 2 := by
    rw [hX]
    field_simp
    ring
  have : 0 ≤ N * (N + m) / m * (y' - y - p * m / (N * (N + m))) ^ 2 := by positivity
  linarith

/-- [INC-P015, proof of Lemma `lem:spring`, Step 3] Three springs in series: the moves of the means
of `b` (counts `N → N'`) and `c` (counts `n → n'`), of stiffness `1 + r`, and the residual gap `z`.
The initial gap is `h` and the effective size is `H`. -/
lemma spring_energy {N N' n n' r W W' v₁ v₂ z h H : ℝ} (hN' : 0 < N') (hn' : 0 < n')
    (hr : 0 < r) (hh : 0 ≤ h) (hz : h + v₁ - v₂ ≤ z) (hH : 0 < H) (hu : 1 / N + 1 / n = 1 / H)
    (hW : ∀ p q : ℝ, W + 1 / 2 * (2 * p * v₁ - p ^ 2 * (1 / N - 1 / N') +
      (2 * q * v₂ - q ^ 2 * (1 / n - 1 / n'))) ≤ W') :
    (1 + r) * (1 / 2 * H * h ^ 2) / (1 + r * H / n' + r * H / N') ≤
      (1 + r) * (W' - W) + 1 / 2 * (n' * N' / (n' + N')) * z ^ 2 := by
  obtain ⟨u, hu'⟩ : ∃ u, u = 1 / N' + 1 / n' := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu']; positivity
  have hD0 : 0 < 1 / H + r * u := by positivity
  -- the common force is `(1 + r) q`
  obtain ⟨q, hq⟩ : ∃ q, q = h / (1 / H + r * u) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqh : q * (1 / H + r * u) = h := by rw [hq, div_mul_cancel₀ _ hD0.ne']
  have h1 : (1 + r) * (q * (v₂ - v₁) - 1 / 2 * q ^ 2 * (1 / H - u)) ≤ (1 + r) * (W' - W) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h2 := hW (-q) q
    rw [← hu, hu']
    linarith
  have h2 : (1 + r) * q * z - 1 / 2 * ((1 + r) * q) ^ 2 * u ≤
      1 / 2 * (n' * N' / (n' + N')) * z ^ 2 := by
    have h3 : n' * N' / (n' + N') = 1 / u := by rw [hu']; field_simp
    have h4 : 1 / 2 * (1 / u) * z ^ 2 - ((1 + r) * q * z - 1 / 2 * ((1 + r) * q) ^ 2 * u) =
        1 / 2 * ((z - (1 + r) * q * u) ^ 2 / u) := by
      field_simp
      ring
    have h5 : 0 ≤ 1 / 2 * ((z - (1 + r) * q * u) ^ 2 / u) := by positivity
    rw [h3]
    linarith
  have h3 := mul_le_mul_of_nonneg_left hz (mul_nonneg (by linarith : 0 ≤ 1 + r) hq0)
  have h4 : (1 + r) * (1 / 2 * H * h ^ 2) / (1 + r * H / n' + r * H / N') =
      1 / 2 * (1 + r) * (q * h) := by
    have h5 : 1 + r * H / n' + r * H / N' = H * (1 / H + r * u) := by
      rw [hu']
      field_simp
      ring
    rw [h5, hq]
    field_simp
  have h5 : (1 + r) * (q * h) = (1 + r) * (q ^ 2 * (1 / H + r * u)) := by rw [← hqh]; ring
  rw [h4]
  linarith

/-- [INC-P015, proof of Lemma `lem:spring`, Step 4] When the count `n'` is at least the first term
of the plan with budget `B`, the energy of the springs is at least `(1 - 2 r τ / T) B`. -/
lemma budget_le_energy {N' n' r H S B T τ : ℝ} (hN' : 0 < N') (hn' : 0 < n') (hr : 0 < r)
    (hH : 0 < H) (hB : 0 < B) (hBS : B < (1 + r) * S)
    (hplan : r * H * B / ((1 + r) * S - B) ≤ n') (hT : 0 < T) (hNT : T / 2 ≤ N') (hHτ : H ≤ τ) :
    (1 - 2 * r * τ / T) * B ≤ (1 + r) * S / (1 + r * H / n' + r * H / N') := by
  have hA : 0 < (1 + r) * S - B := by linarith
  have h1 : r * H / n' ≤ ((1 + r) * S - B) / B := by
    rw [div_le_iff₀ hA] at hplan
    rw [div_le_div_iff₀ hn' hB]
    linarith
  have h2 : r * H / N' ≤ 2 * r * τ / T := by
    rw [div_le_div_iff₀ hN' hT]
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hHτ hNT (by positivity) (hH.le.trans hHτ)) hr.le
    linarith
  have hε : 0 ≤ 2 * r * τ / T := by
    have := hH.le.trans hHτ
    positivity
  have h3 : 0 ≤ r * H / n' := by positivity
  have h4 : 0 ≤ r * H / N' := by positivity
  rw [le_div_iff₀ hB] at h1
  generalize r * H / n' = a at *
  generalize r * H / N' = d at *
  generalize 2 * r * τ / T = ε at *
  rw [le_div_iff₀ (by positivity)]
  have h5 := mul_nonneg (mul_nonneg hε hB.le) (add_nonneg h3 h4)
  have h6 := mul_le_mul_of_nonneg_right h2 hB.le
  linarith

/-! ### Along a run -/

section Run

variable {K : ℕ} {α : Type*} [DecidableEq α] {g : Grid K} {ω : ℕ → Round Unit α ℝ}

/-- The empirical mean at `t_{k+1}` is the weighted mean of the one at `t_k` and of the batch
mean. -/
lemma pullCount_mul_pseudoMean_succ {k : ℕ} (hk : 1 ≤ k) (i : α) :
    (pullCount IT.action i (g.t (k + 1)) ω : ℝ) *
        HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) i =
      pullCount IT.action i (g.t k) ω * HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) i +
        NAP.batchCount g (IT.hist (g.t (k + 1)) ω) (k + 1) i *
          NAP.batchMean g (IT.hist (g.t (k + 1)) ω) (k + 1) i := by
  have hle : g.t k ≤ g.t (k + 1) := g.strictMono.monotone k.le_succ
  have h1 := sum_batchCount_mul_batchMean g (IT.hist (g.t (k + 1)) ω) (ℓ := k + 1) (by omega) i
  have h2 := sum_batchCount_mul_batchMean g (IT.hist (g.t (k + 1)) ω) hk i
  rw [Finset.sum_Icc_succ_top (by omega), h2, count_hist] at h1
  have h3 : HY.count (IT.hist (g.t (k + 1)) ω) (g.t k) i = pullCount IT.action i (g.t k) ω :=
    HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hle i
  have h4 : HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t k) i =
      HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) i :=
    HY.pseudoMean_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hle 0 i
  rw [← h1, h3, h4]

/-- The count of the batch `k + 1` is the increment of the count. -/
lemma pullCount_add_batchCount (k : ℕ) (i : α) :
    (pullCount IT.action i (g.t k) ω : ℝ) +
      NAP.batchCount g (IT.hist (g.t (k + 1)) ω) (k + 1) i =
        pullCount IT.action i (g.t (k + 1)) ω := by
  have hle : g.t k ≤ g.t (k + 1) := g.strictMono.monotone k.le_succ
  have h3 : HY.count (IT.hist (g.t (k + 1)) ω) (g.t k) i = pullCount IT.action i (g.t k) ω :=
    HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hle i
  rw [NAP.batchCount_eq_sub, count_hist, Nat.add_sub_cancel, h3]
  ring

variable [Fintype α]

/-- [INC-P015, proof of Lemma `lem:spring`, Step 2] The moves of the empirical means of two arms in
batch `k + 1` increase the dispersion, in the dual form. -/
lemma dispersion_add_le_succ {k : ℕ} (hk : 1 ≤ k) {b c : α} (hbc : b ≠ c)
    (hN : ∀ i, 1 ≤ pullCount IT.action i (g.t k) ω) (p q : ℝ) :
    NAP.dispersion g k (IT.hist (g.t k) ω) + 1 / 2 *
      (2 * p * (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) b -
            HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) b) -
          p ^ 2 * (1 / (pullCount IT.action b (g.t k) ω : ℝ) -
            1 / pullCount IT.action b (g.t (k + 1)) ω) +
        (2 * q * (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) c -
            HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c) -
          q ^ 2 * (1 / (pullCount IT.action c (g.t k) ω : ℝ) -
            1 / pullCount IT.action c (g.t (k + 1)) ω))) ≤
      NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) := by
  have hle : g.t k ≤ g.t (k + 1) := g.strictMono.monotone k.le_succ
  set y := HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k)
  set y' := HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) with hy'
  set m := fun i ↦ NAP.batchCount g (IT.hist (g.t (k + 1)) ω) (k + 1) i with hm
  set X := fun i ↦ NAP.batchMean g (IT.hist (g.t (k + 1)) ω) (k + 1) i with hX
  -- the dispersion at `t_{k+1}`, arm by arm
  have h1 : NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) =
      NAP.dispersion g k (IT.hist (g.t k) ω) + 1 / 2 * ∑ i,
        ((pullCount IT.action i (g.t k) ω : ℝ) * (y i - y' i) ^ 2 + m i * (X i - y' i) ^ 2) := by
    have h2 : NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) y' =
        NAP.information g k (IT.hist (g.t (k + 1)) ω) y' +
          1 / 2 * ∑ i, m i * (X i - y' i) ^ 2 := by
      simp only [NAP.information, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
        Finset.sum_add_distrib, mul_add, hm, hX]
    have h3 : NAP.information g k (IT.hist (g.t (k + 1)) ω) y' =
        NAP.information g k (IT.hist (g.t k) ω) y' :=
      information_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hle y'
    rw [NAP.dispersion, ← hy', h2, h3, information_eq g _ hk, Finset.sum_add_distrib]
    simp only [count_hist]
    ring
  have harm : ∀ i s, 2 * s * (y' i - y i) - s ^ 2 *
      (1 / (pullCount IT.action i (g.t k) ω : ℝ) - 1 / pullCount IT.action i (g.t (k + 1)) ω) ≤
      (pullCount IT.action i (g.t k) ω : ℝ) * (y i - y' i) ^ 2 + m i * (X i - y' i) ^ 2 :=
    fun i s ↦ by
      have h2 := pullCount_mul_pseudoMean_succ (g := g) (ω := ω) hk i
      rw [← pullCount_add_batchCount] at h2 ⊢
      exact two_mul_sub_le_merge (by exact_mod_cast hN i) (NAP.batchCount_nonneg _ _ _ _) h2 s
  rw [h1]
  gcongr
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, c})
    (f := fun i ↦ (pullCount IT.action i (g.t k) ω : ℝ) * (y i - y' i) ^ 2 +
      m i * (X i - y' i) ^ 2) fun i _ _ ↦ add_nonneg (by positivity)
        (mul_nonneg (NAP.batchCount_nonneg _ _ _ _) (sq_nonneg _))
  rw [Finset.sum_pair hbc] at hsub
  exact (add_le_add (harm b p) (harm c q)).trans hsub

variable [Nonempty α] {e : Fin K ≃ α}

/-- [INC-P015, Algorithm `alg:nap`] The first batch pulls every arm. -/
lemma one_le_pullCount {β w : ℕ → ℝ}
    (hrun : ∀ n, IT.action n ω = NAP.next e g β w n (IT.hist n ω)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : α) :
    1 ≤ pullCount IT.action i (g.t ℓ) ω := by
  have hlt : (e.symm i : ℕ) < g.t 1 := (e.symm i).isLt.trans_le g.card_le_t_one
  have hA : IT.action (e.symm i) ω = i := by
    rw [hrun, NAP.next_of_lt e g β w hlt, roundRobinArm]
    simp [Nat.mod_eq_of_lt (e.symm i).isLt]
  have h1 : pullCount IT.action i ((e.symm i : ℕ) + 1) ω =
      pullCount IT.action i (e.symm i) ω + 1 := by rw [pullCount_add_one, ite_eq_left hA]
  have h2 : pullCount IT.action i ((e.symm i : ℕ) + 1) ω ≤ pullCount IT.action i (g.t ℓ) ω :=
    pullCount_mono _ (hlt.trans_le (g.strictMono.monotone hℓ)) _
  omega

/-- [INC-P015, Lemma `lem:spring`] for one plan of degree `r` and level `lam` that is not capped at
`t_k`, when the count at `t_{k+1}` has reached it. -/
lemma spring_of_not_capped {k : ℕ} (hk : 1 ≤ k) {c : α}
    (hc : c ≠ NAP.leader e g k (IT.hist (g.t k) ω))
    (hN : ∀ i, 1 ≤ pullCount IT.action i (g.t k) ω) {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hcap : ¬ NAP.IsPlanCapped e g k (IT.hist (g.t k) ω) c r lam)
    (hplan : NAP.plan e g k (IT.hist (g.t k) ω) c (g.t (k + 1) / 2) r lam ≤
      pullCount IT.action c (g.t (k + 1)) ω)
    (hlead : (g.t (k + 1) : ℝ) / 2 ≤
      pullCount IT.action (NAP.leader e g k (IT.hist (g.t k) ω)) (g.t (k + 1)) ω) :
    (1 - 2 * r * g.t k / g.t (k + 1)) * (lam * g.ratio k * Real.log (g.t (k + 1) / 2)) ≤
      NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c +
        r * NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) := by
  set b := NAP.leader e g k (IT.hist (g.t k) ω) with hb
  have hT : (2 : ℝ) ≤ g.t (k + 1) := by exact_mod_cast g.two_le_t (by omega)
  have hV : 0 ≤ lam * g.ratio k * Real.log (g.t (k + 1) / 2) := by
    have := g.one_le_ratio k
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ g.t (k + 1) / 2)
    positivity
  have hε : (0 : ℝ) ≤ 2 * r * g.t k / g.t (k + 1) := by positivity
  have hW0 := dispersion_nonneg g k (IT.hist (g.t k) ω)
  have hWW : NAP.dispersion g k (IT.hist (g.t k) ω) ≤
      NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) :=
    dispersion_mono (O := IT.obs) (A := IT.action) (Y := IT.feedback) hk k.le_succ
  have hWI := dispersion_le_evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c
  rcases le_or_gt (NAP.budget g k (IT.hist (g.t k) ω) (g.t (k + 1) / 2) r lam) 0 with hB | hB
  · -- no budget: the dispersion at `t_k` is enough
    rw [NAP.budget] at hB
    nlinarith [mul_nonneg hε hV, mul_le_mul_of_nonneg_left hWW hr.le]
  have hpos : ∀ i, (0 : ℝ) < pullCount IT.action i (g.t k) ω := fun i ↦ by exact_mod_cast hN i
  have hpos' : ∀ i, (0 : ℝ) < pullCount IT.action i (g.t (k + 1)) ω := fun i ↦
    (hpos i).trans_le (by exact_mod_cast pullCount_mono i (g.strictMono.monotone k.le_succ) ω)
  have hH : 0 < NAP.effSize g k (IT.hist (g.t k) ω) c b := by
    rw [NAP.effSize, count_hist, count_hist]
    have := hpos b
    have := hpos c
    positivity
  have hnum : NAP.planNum e g k (IT.hist (g.t k) ω) c (g.t (k + 1) / 2) r lam =
      r * NAP.effSize g k (IT.hist (g.t k) ω) c b *
        NAP.budget g k (IT.hist (g.t k) ω) (g.t (k + 1) / 2) r lam := by
    rw [NAP.planNum, max_eq_left hB.le]
  have hnum0 : NAP.planNum e g k (IT.hist (g.t k) ω) c (g.t (k + 1) / 2) r lam ≠ 0 := by
    rw [hnum]
    positivity
  have hden0 : NAP.planDen e g k (IT.hist (g.t k) ω) c (g.t (k + 1) / 2) r lam ≠ 0 :=
    fun h ↦ hcap ⟨hnum0, Or.inl h⟩
  have hBS : NAP.budget g k (IT.hist (g.t k) ω) (g.t (k + 1) / 2) r lam <
      (1 + r) * NAP.separation e g k (IT.hist (g.t k) ω) c :=
    not_le.1 fun h ↦ hden0 (max_eq_right (sub_nonpos.2 h))
  rw [NAP.plan_eq_of_not_isPlanCapped hcap, hnum, NAP.planDen,
    max_eq_left (sub_nonneg.2 hBS.le)] at hplan
  -- the residual gap is evidence
  have hI : NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) +
      1 / 2 * NAP.effSize g (k + 1) (IT.hist (g.t (k + 1)) ω) c b *
        max (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) b -
          HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) c) 0 ^ 2 ≤
      NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c :=
    add_le_add_right (le_ciSup (f := fun i ↦ 1 / 2 *
      NAP.effSize g (k + 1) (IT.hist (g.t (k + 1)) ω) c i *
        max (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) i -
          HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) c) 0 ^ 2)
      (Set.finite_range _).bddAbove b) _
  rw [NAP.separation, ← hb] at hBS hplan
  simp only [NAP.effSize, count_hist] at hBS hplan hI
  have hτ : (pullCount IT.action b (g.t k) ω : ℝ) ≤ g.t k := by exact_mod_cast pullCount_le b _ ω
  have hu : 1 / (pullCount IT.action b (g.t k) ω : ℝ) + 1 / pullCount IT.action c (g.t k) ω =
      1 / ((pullCount IT.action c (g.t k) ω : ℝ) * pullCount IT.action b (g.t k) ω /
        (pullCount IT.action c (g.t k) ω + pullCount IT.action b (g.t k) ω)) := by
    have := (hpos b).ne'
    have := (hpos c).ne'
    field_simp
  have hHτ : (pullCount IT.action c (g.t k) ω : ℝ) * pullCount IT.action b (g.t k) ω /
      (pullCount IT.action c (g.t k) ω + pullCount IT.action b (g.t k) ω) ≤ g.t k := by
    refine le_trans ?_ hτ
    rw [div_le_iff₀ (add_pos (hpos c) (hpos b))]
    nlinarith [hpos b, hpos c]
  rw [NAP.effSize, count_hist, count_hist] at hH
  have h := (budget_le_energy (hpos' b) (hpos' c) hr hH hB hBS hplan (by linarith) hlead hHτ).trans
    (spring_energy (hpos' b) (hpos' c) hr (sub_nonneg.2 (pseudoMean_le_leader e g k _ c))
      (z := max (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) b -
        HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) c) 0)
      (le_of_eq_of_le (by ring) (le_max_left _ 0)) hH hu (dispersion_add_le_succ hk hc.symm hN))
  rw [NAP.budget] at h
  nlinarith [mul_nonneg hε (mul_nonneg (by linarith : 0 ≤ 1 + r) hW0)]

end Run

/-! ### The limits -/

variable {K : ℕ} {x : ℝ} {g : Grid K}

/-- `t_ℓ / t_{ℓ+1} → 0` when the ratios of the logarithms tend to `x > 1`. -/
lemma tendsto_t_div_t_succ (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun ℓ ↦ (g.t ℓ : ℝ) / g.t (ℓ + 1)) atTop (𝓝 0) := by
  have h := g.tendsto_logEnd_atTop.atTop_mul_neg (sub_neg.2 hx)
    (((tendsto_add_atTop_iff_nat 1).2 hg).const_sub 1)
  refine (Real.tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  rw [Function.comp_apply, mul_sub, mul_one, mul_comm _ (g.ratio (ℓ + 1)), ← g.logEnd_succ_eq hℓ,
    Real.exp_sub, g.exp_logEnd hℓ, g.exp_logEnd (by omega)]

/-- The lower bound of `spring_of_not_capped` divided by `log t_{ℓ+1}`, for levels that converge. -/
lemma tendsto_spring_div_log_t (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) (r : ℝ)
    {lam : ℕ → ℝ} {l : ℝ} (hlam : Tendsto lam atTop (𝓝 l)) :
    Tendsto (fun ℓ ↦ (1 - 2 * r * g.t ℓ / g.t (ℓ + 1)) *
      (lam ℓ * g.ratio ℓ * Real.log (g.t (ℓ + 1) / 2)) / Real.log (g.t (ℓ + 1))) atTop
      (𝓝 (l * x)) := by
  have h1 := ((tendsto_t_div_t_succ hx hg).const_mul (2 * r)).const_sub 1
  have h2 := (((tendsto_add_atTop_iff_nat 1).2 g.tendsto_logEnd_atTop).const_div_atTop
    (Real.log 2)).const_sub 1
  have h3 := h1.mul ((hlam.mul hg).mul h2)
  rw [mul_zero, sub_zero, one_mul, mul_one] at h3
  refine h3.congr fun ℓ ↦ ?_
  have hL : Real.log (g.t (ℓ + 1)) ≠ 0 := (g.logEnd_pos (by omega)).ne'
  rw [Real.log_div (g.t_pos (by omega)).ne' two_ne_zero, Grid.logEnd]
  field_simp

/-- [INC-P015, Lemma `lem:spring`] Three springs in series. -/
theorem plan_springs {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        ∀ c, c ≠ NAP.leader e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') →
          (¬ NAP.IsPlanCapped e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') c b'
              ((1 + w') * g.ratio (ℓ - 1)) →
            (1 + w) * x ^ 2 * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                b * NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω')) ∧
          (¬ NAP.IsPlanCapped e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') c (1 / 2) (1 / 2) →
            1 / 2 * x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                1 / 2 * NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω')) := by
  obtain ⟨k₀, hk₀, hserved⟩ := exists_served (α := α) hx hg b' w'
  have hφ := tendsto_spring_div_log_t hx hg b' (hg.const_mul (1 + w'))
  have hψ := tendsto_spring_div_log_t hx hg (1 / 2) (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  set φ : ℕ → ℝ := fun ℓ ↦ (1 - 2 * b' * g.t ℓ / g.t (ℓ + 1)) *
    ((1 + w') * g.ratio ℓ * g.ratio ℓ * Real.log (g.t (ℓ + 1) / 2)) / Real.log (g.t (ℓ + 1))
  set ψ : ℕ → ℝ := fun ℓ ↦ (1 - 2 * (1 / 2) * g.t ℓ / g.t (ℓ + 1)) *
    (1 / 2 * g.ratio ℓ * Real.log (g.t (ℓ + 1) / 2)) / Real.log (g.t (ℓ + 1))
  have hδ := (hφ.sub_const ((1 + w') * x * x)).abs.add (hψ.sub_const (1 / 2 * x)).abs
  rw [sub_self, sub_self, abs_zero, add_zero] at hδ
  refine ⟨fun ℓ ↦ |φ (ℓ - 1) - (1 + w') * x * x| + |ψ (ℓ - 1) - 1 / 2 * x|,
    hδ.comp (tendsto_sub_atTop_nat 1), k₀ + 1, fun ℓ hℓ e β ω hs hb hw hb' hw' μ _ ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hb' hw' ⊢
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log (g.t (k + 1)) := g.logEnd_pos (by omega)
  have hw'0 : 0 < w' := hw' ▸ hs.margin_pos k hk
  have hww : w ≤ w' := hw ▸ hw' ▸ hs.margin_anti k (k + 1) hk k.le_succ
  have hbb : b' ≤ b := hb ▸ hb' ▸ hs.degree_mono k (k + 1) hk k.le_succ
  have hb'0 : 0 < b' := lt_of_lt_of_le (mul_pos (by linarith) (by linarith))
    (hb' ▸ hw' ▸ hs.mul_le (by linarith) hk)
  have hx1 := g.one_le_ratio k
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic]
    with ω' hrun c hc
  obtain ⟨hserve, hlead⟩ := hserved k (by omega) e β ω hs hb' hw' ω' hrun
  have htgt := (hserve c hc).1
  have hN := one_le_pullCount (g := g) (ω := ω') hrun hk
  have hW := dispersion_nonneg g (k + 1) (IT.hist (g.t (k + 1)) ω')
  constructor
  · intro hcap
    have h := spring_of_not_capped hk hc hN hb'0 (mul_nonneg (by linarith) (by linarith)) hcap
      (((le_max_right _ _).trans (le_max_left _ _)).trans htgt) hlead
    have h1 : φ k * Real.log (g.t (k + 1)) = _ := div_mul_cancel₀ _ hL.ne'
    rw [← h1] at h
    have h2 := neg_abs_le (φ k - (1 + w') * x * x)
    have h3 := abs_nonneg (ψ k - 1 / 2 * x)
    have h4 : (1 + w) * x ^ 2 - (|φ k - (1 + w') * x * x| + |ψ k - 1 / 2 * x|) ≤ φ k := by
      nlinarith [mul_le_mul_of_nonneg_right hww (sq_nonneg x)]
    have h5 := mul_le_mul_of_nonneg_right h4 hL.le
    have h6 := mul_le_mul_of_nonneg_right hbb hW
    linarith
  · intro hcap
    have h := spring_of_not_capped hk hc hN (by norm_num) (by norm_num) hcap
      (((le_max_right _ _).trans (le_max_right _ _)).trans htgt) hlead
    have h1 : ψ k * Real.log (g.t (k + 1)) = _ := div_mul_cancel₀ _ hL.ne'
    rw [← h1] at h
    have h2 := neg_abs_le (ψ k - 1 / 2 * x)
    have h3 := abs_nonneg (φ k - (1 + w') * x * x)
    have h4 : 1 / 2 * x - (|φ k - (1 + w') * x * x| + |ψ k - 1 / 2 * x|) ≤ ψ k := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hL.le
    linarith

end Incognita.Exploration.P015
