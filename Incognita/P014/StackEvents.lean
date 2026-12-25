/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Events
public import Incognita.BatchedBandits.LogInequalities
public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.P000.Deviations
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P014: deviations at an exact count

[INC-P014, Appendix `sec:pf-upper`, "Rewards as stacks"]: the empirical law of `c` at a cutoff `s`
of a run is the empirical law of the first `n = N_c(s)` rewards of the stack of `c`, so an event on
the statistics of `c` at an unknown cutoff `s` with `N_c(s) = n` has at most the probability of the
same event for `n` independent rewards of law `ν_c`.

* `measure_exists_pullCount_eq_le`: this transfer, for an event on the empirical mean and on the
  empirical divergence at a level `μ`.
* `measure_exists_pullCount_eq_lt_abs_sub_le`, `measure_exists_pullCount_eq_add_lt_le`: Hoeffding's
  inequality.
* `measure_exists_pullCount_eq_le_mul_pseudoKinf_le`: [INC-P000, Lemma `lem:single`].
* `measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le`: Lemma `lem:kdev`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset LMLExplore.Bandits
open Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P014

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- [INC-P000, Lemma `lem:stacks`, for the empirical divergence] On a run with rewards in `[0, 1]`,
the empirical divergence of `c` at the cutoff `s` is that of the empirical law of the first
`N_c(s) ≥ 1` rewards of its stack. -/
lemma pseudoKinf_zero_history_eq_dInf {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
    {R : ℕ → Ω → ℝ} {s : ℕ} {c : α} (ω' : Ω × (ℕ → α → ℝ)) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1)
    (hR : ∀ n, R n ω'.1 ≤ 1) (hN : 1 ≤ pullCount A c s ω'.1)
    (hZ : ∀ i, rewardByCount A R c (i + 1) ω' ∈ Set.Icc (0 : ℝ) 1) :
    HY.pseudoKinf 0 (history O A R s ω'.1) s c μ = dInf unitLaws
      ((pullCount A c s ω'.1 : ℝ≥0∞)⁻¹ • ∑ i ∈ range (pullCount A c s ω'.1),
        Measure.dirac (rewardByCount A R c (i + 1) ω')) μ := by
  have hR' : ∀ i, (history O A R s ω'.1 i).feedback ≤ 1 := fun i ↦ hR i
  rw [HY.pseudoKinf_eq_iSup_real hμ hμ0 hR',
    dInf_unitLaws_eq_iSup_dual (P000.empirical_mem_unitLaws hN fun i _ ↦ hZ i) hμ]
  refine iSup_congr fun q ↦ ?_
  rw [P000.integral_empirical, HY.pseudoLogMean_zero_history_eq, div_eq_inv_mul]
  by_cases hq : 0 ≤ q ∧ q * (1 - μ) < 1 <;> simp [hq]

variable [MeasurableSingletonClass α] [Countable α] {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
  [IsMarkovKernel ν]

/-- **Transfer to the stacks at an exact count.** If `p` bounds the probability of the event `Φ` of
the empirical mean and of the empirical divergence at the level `μ ∈ [0, 1)` of `n ≥ 1` independent
rewards of law `ν_c`, then it bounds the probability that, at some cutoff `s` of a run with
`N_c(s) = n`, the statistics of `c` satisfy `Φ`. -/
lemma measure_exists_pullCount_eq_le (hν : ν ∈ unitBandits α) (c : α) {n : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ < 1) {Φ : ℝ → ℝ≥0∞ → Prop} {p : ℝ≥0∞}
    (hp : ∀ Z : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ,
      iIndepFun Z ((trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν)) →
      (∀ i, HasLaw (Z i) (ν c)
        ((trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν))) →
      ((trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν))
        {ω' | Φ ((∑ i ∈ range n, Z i ω') / n) (dInf unitLaws
          ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (Z i ω')) μ)} ≤ p) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
      Φ (HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c)
        (HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s c μ)} ≤ p := by
  set P := trajMeasure alg (Environment.bandit ν)
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hlaw := fun i ↦ hasLaw_rewardByCount_add_one hseq c i
  refine le_trans ?_ (hp _ (iIndepFun_rewardByCount_add_one_action hseq c) hlaw)
  set E := {ω | ∃ s, pullCount IT.action c s ω = n ∧
      Φ (HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c)
        (HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s c μ)}
  have hE : P E = (P.prod (streamMeasure ν)) (Prod.fst ⁻¹' E) := by
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  rw [hE]
  refine measure_mono_ae ?_
  filter_upwards [P000.ae_forall_mem_Icc (hν.1 c) hlaw,
    Measure.quasiMeasurePreserving_fst.ae (ae_feedback_mem_Icc (alg := alg) hν)] with ω' hZ hR hω
  obtain ⟨s, hs, hΦ⟩ := hω
  have h1 := HY.pseudoMean_zero_history_eq (O := IT.obs) (A := IT.action) (R := IT.feedback) s c ω'
  have h2 := pseudoKinf_zero_history_eq_dInf (O := IT.obs) (s := s) ω' hμ0 hμ (fun i ↦ (hR i).2)
    (hs ▸ hn) hZ
  rw [hs] at h1 h2
  rw [h1, h2] at hΦ
  exact hΦ

/-- [INC-P014, proof of Lemma `lem:tail`, Step 2, one count] Hoeffding's inequality: the probability
that, at some cutoff with `n` pulls of `c`, the empirical mean of `c` is at distance more than `ε`
from its mean is at most `2 e^(-2ε² n)`. -/
lemma measure_exists_pullCount_eq_lt_abs_sub_le (hν : ν ∈ unitBandits α) (c : α) {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
      ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)|} ≤
    ENNReal.ofReal (2 * Real.exp (-(2 * ε ^ 2 * n))) := by
  refine measure_exists_pullCount_eq_le hν c hn le_rfl one_pos
    (Φ := fun m _ ↦ ε < |m - ∫ y, id y ∂(ν c)|) fun Z hind hlaw ↦ ?_
  refine (measure_mono fun ω' hω ↦ ?_).trans ((measure_mul_le_abs_sum_range_sub_le hind
    (fun i ↦ (hlaw i).aemeasurable) (fun i ↦ ae_all_iff.mp (P000.ae_forall_mem_Icc (hν.1 c) hlaw) i)
    (fun i ↦ (hlaw i).integral_eq) hn hε).trans_eq ?_)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      show ∑ i ∈ range n, Z i ω' - n * ∫ y, y ∂(ν c) =
        n * ((∑ i ∈ range n, Z i ω') / n - ∫ y, id y ∂(ν c)) by simp only [id]; field_simp,
      abs_mul, abs_of_pos hn']
    gcongr
  · rw [← Real.exp_natCast_mul]
    ring_nf

/-- [INC-P014, proof of Lemma `lem:tail`, Step 4, one count] Hoeffding's inequality, upper tail: the
probability that, at some cutoff with `n` pulls of `c`, the empirical mean of `c` is larger than its
mean plus `ε` is at most `e^(-2ε² n)`. -/
lemma measure_exists_pullCount_eq_add_lt_le (hν : ν ∈ unitBandits α) (c : α) {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
      ∫ y, id y ∂(ν c) + ε < HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c} ≤
    ENNReal.ofReal (Real.exp (-(2 * ε ^ 2 * n))) := by
  refine measure_exists_pullCount_eq_le hν c hn le_rfl one_pos
    (Φ := fun m _ ↦ ∫ y, id y ∂(ν c) + ε < m) fun Z hind hlaw ↦ ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := measureReal_add_le_sum_range_le hind (fun i ↦ (hlaw i).aemeasurable)
    (fun i ↦ ae_all_iff.mp (P000.ae_forall_mem_Icc (hν.1 c) hlaw) i)
    (fun i ↦ (hlaw i).integral_eq) n (mul_nonneg hn'.le hε)
  refine (measure_mono fun ω' hω ↦ ?_).trans ((ofReal_measureReal).symm.trans_le
    (ENNReal.ofReal_le_ofReal (h.trans_eq ?_)))
  · simp only [Set.mem_ofPred_eq, lt_div_iff₀ hn', id] at hω ⊢
    linarith
  · congr 1
    field_simp

/-- [INC-P000, Lemma `lem:single`] at an exact count: for `r ∈ [0, m_c)` and a gain `η ≥ 0` with
`2ηr ≤ m_c - r`, the probability that, at some cutoff with `n` pulls of `c`,
`n 𝒦_inf(ν̂_c, r) ≥ z` is at most `(4 + 2κ(r)) e^(2(1+2η)) n² e^(-(1+2η)z)`. -/
lemma measure_exists_pullCount_eq_le_mul_pseudoKinf_le (hν : ν ∈ unitBandits α) (c : α) {n : ℕ}
    (hn : 1 ≤ n) {r η : ℝ} (hr0 : 0 ≤ r) (hrm : r < ∫ y, id y ∂(ν c)) (hη : 0 ≤ η)
    (hηr : 2 * η * r ≤ ∫ y, id y ∂(ν c) - r) (z : ℝ) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
      ENNReal.ofReal z ≤
        n * HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s c r} ≤
    ENNReal.ofReal ((4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
      Real.exp (-(1 + 2 * η) * z)) := by
  refine measure_exists_pullCount_eq_le hν c hn hr0
    (hrm.trans_le (integral_id_mem_Icc_of_mem_unitLaws (hν.1 c)).2)
    (Φ := fun _ k ↦ ENNReal.ofReal z ≤ n * k) fun Z hind hlaw ↦ ?_
  obtain ⟨h1, h2⟩ := P000.single_gain (hν.1 c) hind hlaw hr0 hrm hη hηr hn z
  exact h1.trans (ENNReal.ofReal_le_ofReal h2)

open TwoAhead in
/-- `κ̄ = log (2 / (1 - μ)) ≥ 1/2` for `μ ∈ [0, 1)`. -/
lemma half_le_kappaBar {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1) : 1 / 2 ≤ kappaBar μ := by
  have h : Real.log 2 ≤ kappaBar μ :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ (by linarith)]; linarith)
  linarith [Real.log_two_gt_d9]

open TwoAhead in
/-- [INC-P014, proof of Lemma `lem:kdev`] The arithmetic: at the accuracy `ε = ζ (κ̄ n)^(-1/3) / 8`,
the two bounds of [INC-P000, Lemmas `lem:lowerdev` and `lem:upperdev`] add up to at most
`D_a n^(2/3) e^(-c_a n^(1/4))`. -/
private lemma deviation_add_le {μ k : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1) (hk : 0 < k) {n : ℕ}
    (hn : 1 ≤ n) {ε E : ℝ} (hε : ε = zetaBar k / 8 * (kappaBar μ * n) ^ (-(1 / 3 : ℝ)))
    (hE : E = Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
      Real.log (1 - Real.exp (-(ε / 4)))) ^ 2) * n))) :
    E + (⌈8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - μ))⌉₊ + 1 : ℕ) * E ≤
      devConst μ k * (n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-devRate μ k * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1μ : 0 < 1 - μ := by linarith
  have hκ := kappaBar_pos hμ0 hμ
  have hκ2 := half_le_kappaBar hμ0 hμ
  have hζ : 0 < zetaBar k := lt_min hk one_pos
  have hζ1 : zetaBar k ≤ 1 := min_le_right _ _
  -- `n = x^24` and `κ̄ = y^3`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (1 / 24 : ℝ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = kappaBar μ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ Real.one_le_rpow hn1 (by norm_num)
  have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos hκ _
  have hpow (m : ℕ) : x ^ m = (n : ℝ) ^ (m / 24 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
  have hx24 : x ^ 24 = n := by rw [hpow]; norm_num
  have hy3 : y ^ 3 = kappaBar μ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  have hy2 : kappaBar μ ^ (2 / 3 : ℝ) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  have hε' : ε = zetaBar k / (8 * y * x ^ 8) := by
    rw [hε, Real.rpow_neg (by positivity), Real.mul_rpow hκ.le (by linarith), ← hy,
      show (n : ℝ) ^ (1 / 3 : ℝ) = x ^ 8 by rw [hpow]; norm_num]
    field_simp
  have hy12 : 1 / 2 ≤ y := by
    by_contra! h
    have : y ^ 3 < (1 / 2) ^ 3 := by gcongr
    norm_num at this
    linarith
  have hε0 : 0 < ε := by rw [hε']; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    nlinarith [one_le_pow₀ (n := 8) hx1]
  -- `1 - e^(-ε/4) ≥ ε / 5`
  have h5 : ε / 5 ≤ 1 - Real.exp (-(ε / 4)) := by
    have h := one_div_one_sub_exp_neg_le (v := ε / 4) (by positivity)
    have hd : 0 < 1 - Real.exp (-(ε / 4)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    rw [div_le_iff₀ hd] at h
    have h' : ε / 4 * ((1 + 1 / (ε / 4)) * (1 - Real.exp (-(ε / 4)))) =
        (1 + ε / 4) * (1 - Real.exp (-(ε / 4))) := by field_simp; ring
    nlinarith
  set d := 1 - Real.exp (-(ε / 4))
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) h5
  -- the exponent
  set R := 2 * kappaBar μ + Real.log (40 / zetaBar k) + 3 with hR
  have hlogζ : 0 ≤ Real.log (40 / zetaBar k) :=
    Real.log_nonneg ((one_le_div hζ).mpr (by linarith))
  have hrpos : 0 < Real.log (1 / (1 - μ)) - Real.log d := by
    have h1 : 0 ≤ Real.log (1 / (1 - μ)) := Real.log_nonneg ((one_le_div h1μ).mpr (by linarith))
    have h2 : Real.log d < 0 := Real.log_neg hd0 (sub_lt_self _ (Real.exp_pos _))
    linarith
  have hr : Real.log (1 / (1 - μ)) - Real.log d ≤ R * x := by
    have h1 : Real.log (1 / (1 - μ)) ≤ kappaBar μ :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    have h2 : Real.log (ε / 5) ≤ Real.log d := Real.log_le_log (by positivity) h5
    have h3 : Real.log (ε / 5) = -(Real.log (40 / zetaBar k) + Real.log y + 8 * Real.log x) := by
      rw [show ε / 5 = ((40 / zetaBar k) * y * x ^ 8)⁻¹ by rw [hε']; field_simp; norm_num,
        Real.log_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have h4 : Real.log y ≤ kappaBar μ := by
      have h := Real.log_le_sub_one_of_pos hκ
      rw [← hy3, Real.log_pow] at h
      push_cast at h
      nlinarith [hy3]
    have h6 : 8 * Real.log x ≤ 3 * x := by
      have h := Real.log_le_sub_one_of_pos (show 0 < x / Real.exp 1 by positivity)
      rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h
      have h7 : x / Real.exp 1 ≤ 3 / 8 * x := by
        rw [div_le_iff₀ (Real.exp_pos 1)]
        nlinarith [Real.exp_one_gt_d9]
      linarith
    nlinarith
  have hexp : devRate μ k * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) - Real.log d) ^ 2) * n := by
    have hR0 : 0 < R := by positivity
    calc devRate μ k * (n : ℝ) ^ (1 / 4 : ℝ) = ε ^ 2 / (2 * (R * x) ^ 2) * n := by
          rw [devRate, ← hR, hy2, show (n : ℝ) ^ (1 / 4 : ℝ) = x ^ 6 by rw [hpow]; norm_num,
            ← hx24, hε']
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  have hE' : E ≤ Real.exp (-devRate μ k * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [hE, Real.exp_le_exp]
    linarith
  -- the factor
  have hc : 1 + ((⌈8 / (ε * d * (1 - μ))⌉₊ + 1 : ℕ) : ℝ) ≤
      devConst μ k * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 8 / (ε * d * (1 - μ)) by positivity)).le
    have h2 : 8 / (ε * d * (1 - μ)) ≤ 40 / (ε ^ 2 * (1 - μ)) := by
      rw [show 40 / (ε ^ 2 * (1 - μ)) = 8 / (ε * (ε / 5) * (1 - μ)) by field_simp; norm_num]
      gcongr
    have h3 : 3 ≤ 3 / (ε ^ 2 * (1 - μ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 * (1 - μ) ≤ 1 :=
        (mul_le_of_le_one_left h1μ.le (pow_le_one₀ hε0.le hε1)).trans (by linarith)
      linarith
    have h4 : devConst μ k * (n : ℝ) ^ (2 / 3 : ℝ) = 2800 / 64 / (ε ^ 2 * (1 - μ)) := by
      rw [devConst, hy2, show (n : ℝ) ^ (2 / 3 : ℝ) = x ^ 16 by rw [hpow]; norm_num, hε']
      field_simp
      norm_num
    have h5 : 40 / (ε ^ 2 * (1 - μ)) + 3 / (ε ^ 2 * (1 - μ)) ≤ 2800 / 64 / (ε ^ 2 * (1 - μ)) := by
      rw [← add_div]
      gcongr
      norm_num
    push_cast
    linarith
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  calc E + (⌈8 / (ε * d * (1 - μ))⌉₊ + 1 : ℕ) * E
      = (1 + ((⌈8 / (ε * d * (1 - μ))⌉₊ + 1 : ℕ) : ℝ)) * E := by ring
    _ ≤ _ := mul_le_mul hc hE' hE0.le ((by positivity : (0 : ℝ) ≤ _).trans hc)

open TwoAhead in
/-- [INC-P014, Lemma `lem:kdev`] For an arm `c` of divergence `k = 𝒦_inf(ν_c, μ) > 0` at a level
`μ ∈ [0, 1)`, the probability that, at some cutoff with `n` pulls of `c`,
`|𝒦_inf(ν̂_c, μ) - k| > ζ (κ̄ n)^(-1/3) / 8` is at most `D_a n^(2/3) e^(-c_a n^(1/4))`. -/
lemma measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le (hν : ν ∈ unitBandits α) (c : α) {n : ℕ}
    (hn : 1 ≤ n) {μ k : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1) (hk : 0 < k)
    (hkd : k = (dInf unitLaws (ν c) μ).toReal) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ s, pullCount IT.action c s ω = n ∧
      zetaBar k / 8 * (kappaBar μ * n) ^ (-(1 / 3 : ℝ)) <
        |(HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s c μ).toReal - k|} ≤
    ENNReal.ofReal (devConst μ k * (n : ℝ) ^ (2 / 3 : ℝ) *
      Real.exp (-devRate μ k * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  set ε := zetaBar k / 8 * (kappaBar μ * n) ^ (-(1 / 3 : ℝ)) with hε
  have hε0 : 0 < ε := by
    have := kappaBar_pos hμ0 hμ
    have : 0 < zetaBar k := lt_min hk one_pos
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hfin := dInf_unitLaws_ne_top (hν.1 c) hμ
  refine measure_exists_pullCount_eq_le hν c hn hμ0 hμ
    (Φ := fun _ x ↦ ε < |x.toReal - k|) fun Z hind hlaw ↦ ?_
  have h1 := P000.kinf_lower_deviation (hν.1 c) hind hlaw hμ0 hμ hε0 hn
  have h2 := P000.kinf_upper_deviation (hν.1 c) hind hlaw hμ0 hμ hε0 hn
  refine (measure_mono fun ω' hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans ?_))
  · simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    set D := dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (Z i ω')) μ
    rcases eq_or_ne D ⊤ with hD | hD
    · exact Or.inr (hD ▸ le_top)
    rw [← ENNReal.ofReal_toReal hfin, ← hkd, ← ENNReal.ofReal_toReal hD,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε0.le, ← ENNReal.ofReal_add hk.le hε0.le]
    rcases lt_abs.mp hω with h | h
    · exact Or.inr (ENNReal.ofReal_le_ofReal (by linarith))
    · exact Or.inl (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (deviation_add_le hμ0 hμ hk hn hε rfl)

end Incognita.P014
