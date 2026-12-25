/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Sums
public import Incognita.P000.Constants
public import Incognita.P014.StackEvents
public import Incognita.P014.TwoAheadRun

/-! # P014, `lem:leader`: the leader of TwoAhead is rarely sub-optimal

* `TwoAhead.ae_run`: along almost every run, the actions follow the rule of `TwoAhead`.
* `TwoAhead.leader_spec`: at `t_{ℓ+1}`, `ℓ ≥ i₀`, the leader is a candidate, of maximal mean.
* `TwoAhead.subopt_leader_cases`: the deterministic step of [INC-P014, Lemma `lem:leader`].
* `TwoAhead.measureReal_subopt_leader_le`: [INC-P014, Lemma `lem:leader`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset
open Incognita.BatchedBandits Incognita.BatchedBandits.TwoAhead

open scoped ENNReal

namespace Incognita.P014.TwoAhead

variable {α : Type*} [DecidableEq α] [Nonempty α]

section Run

variable [Finite α] {Ω : Type*} {K : ℕ} {e : Fin K ≃ α} {g : Grid K} {lev : ℕ → ℝ}
  {U : ℕ → ℕ} {Δ X : ℝ} {i₀ : ℕ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- At `t_{ℓ+1}`, `ℓ ≥ i₀`, the leader has at least `U_{ℓ+1}` pulls, and it maximises the empirical
mean over the arms with at least `U_{ℓ+1}` pulls: `b_ℓ` is a candidate, by Lemma `lem:service`. -/
lemma leader_spec (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))
    (hfit : LevelFits g lev U Δ X i₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ) :
    U (ℓ + 1) ≤ pullCount A (leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω))
        (g.t (ℓ + 1)) ω ∧
      ∀ c, U (ℓ + 1) ≤ pullCount A c (g.t (ℓ + 1)) ω →
        HY.pseudoMean 0 (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1)) c ≤
          HY.pseudoMean 0 (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1))
            (leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω)) := by
  obtain ⟨h1, h2, -⟩ := bestSampled_spec e (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1))
    (U (ℓ + 1)) ⟨leader e g U ℓ (history O A Y (g.t ℓ) ω), by
      rw [HY.count_history le_rfl]; exact net_le_pullCount_leader hrun hfit hℓ hi⟩
  simp only [HY.count_history le_rfl] at h1 h2
  exact ⟨h1, h2⟩

/-- [INC-P014, proof of Lemma `lem:leader`, Steps 1 and 2] Let `m` be means with maximum `ms`,
attained at `c'`, `Δ` at most the positive gaps, and `h = h_{ℓ+1}`, `ℓ ≥ i₀`. If the leader at
`t_{ℓ+2}` is sub-optimal, then either an arm with at least `7h / Δ²` pulls has an empirical mean at
distance more than `12Δ/25` from its mean, or `n 𝒦_inf(ν̂_{c'}, ms - Δ/2) ≥ h` at some cutoff with
`1 ≤ n ≤ h²` pulls of `c'`. -/
lemma subopt_leader_cases (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) (hin : IsInput g lev U)
    (hfit : LevelFits g lev U Δ X i₀) (hΔ : 0 < Δ) {m : α → ℝ} {ms : ℝ} (hms : ms < 1)
    (hm : ∀ c, m c ≤ ms) (hgap : ∀ c, m c < ms → Δ ≤ ms - m c) {c' : α} (hc' : m c' = ms)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ)
    (hL : m (leader e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω)) < ms) :
    (∃ c, ∃ s ∈ Set.univ, 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 ≤ pullCount A c s ω ∧
      12 / 25 * Δ < |HY.pseudoMean 0 (history O A Y s ω) s c - m c|) ∨
    ∃ n ∈ Finset.Icc 1 ⌊lev (g.t (ℓ + 1)) ^ 2⌋₊, ∃ s, pullCount A c' s ω = n ∧
      ENNReal.ofReal (lev (g.t (ℓ + 1))) ≤
        n * HY.pseudoKinf 0 (history O A Y s ω) s c' (ms - Δ / 2) := by
  have ht1 : g.t 1 ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have hl := hin.one_le_level _ ht1
  have hl' := hin.level_mono _ (g.t (ℓ + 2)) ht1 (g.strictMono.monotone (by omega))
  have hU1 := hfit.le_net ℓ hi
  have hU2 : 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 ≤ U (ℓ + 2) :=
    le_trans (by gcongr) (hfit.le_net (ℓ + 1) (by omega))
  obtain ⟨hs1, -⟩ := leader_spec hrun hfit hℓ hi
  obtain ⟨hs2, hmax⟩ := leader_spec hrun hfit (ℓ := ℓ + 1) (by omega) (by omega)
  set L₂ := leader e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω)
  set L₁ := leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) with hL₁
  by_cases hopt : ∃ c, m c = ms ∧ U (ℓ + 2) ≤ pullCount A c (g.t (ℓ + 2)) ω
  · -- Step 1: two large samples are misordered
    obtain ⟨c, hc, hcU⟩ := hopt
    left
    by_contra! hcon
    have h1 := abs_le.mp (hcon c _ (Set.mem_univ _) (hU2.trans (Nat.cast_le.mpr hcU)))
    have h2 := abs_le.mp (hcon L₂ _ (Set.mem_univ _) (hU2.trans (Nat.cast_le.mpr hs2)))
    have h3 := hmax c hcU
    linarith [hgap _ hL, h1.1, h2.2]
  -- Step 2: `c'` was rejected at `t_{ℓ+1}` against a sub-optimal leader
  have hc'U : pullCount A c' (g.t (ℓ + 2)) ω < U (ℓ + 2) := not_le.mp fun h ↦ hopt ⟨c', hc', h⟩
  have hsub : m L₁ < ms := lt_of_le_of_ne (hm _) fun h ↦ hopt
    ⟨L₁, h, net_le_pullCount_leader hrun hfit (ℓ := ℓ + 1) (by omega) (by omega)⟩
  have hne : c' ≠ L₁ := fun h ↦ hsub.ne (h ▸ hc')
  obtain ⟨-, hrej⟩ := ((net_or_le_pullCount hrun hfit hin (ℓ := ℓ + 1) (by omega) (by omega)
    hne).resolve_left (not_le.mpr hc'U)).1
  by_cases hr : ms - Δ / 2 < HY.pseudoMean 0 (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1)) L₁
  · refine Or.inl ⟨L₁, _, Set.mem_univ _, hU1.trans (Nat.cast_le.mpr hs1), lt_abs.mpr (Or.inl ?_)⟩
    linarith [hgap _ hsub]
  rw [HY.count_history le_rfl, kinfHat, empKinf, ← hL₁, ite_eq_left (by linarith)] at hrej
  set n := pullCount A c' (g.t (ℓ + 1)) ω with hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hrej
    linarith
  have hnU : n < ⌈lev (g.t (ℓ + 1)) ^ 2⌉₊ :=
    ((pullCount_mono _ (g.strictMono.monotone (by omega)) _).trans_lt hc'U).trans_le
      (hin.net_succ_le (ℓ + 1) (by omega))
  refine Or.inr ⟨n, mem_Icc.mpr ⟨hn1, Nat.le_floor (Nat.lt_ceil.mp hnU).le⟩, _, rfl,
    hrej.trans ?_⟩
  gcongr
  have hY' : ∀ i, (history O A Y (g.t (ℓ + 1)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  exact HY.pseudoKinf_mono le_rfl (HY.pseudoMean_nonneg le_rfl hY' _) (not_lt.mp hr)
    (by linarith) hY'

end Run

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Along almost every run of `TwoAhead` on an instance of `𝒫`, the actions follow the rule and the
rewards are in `[0, 1]`. -/
lemma ae_run [Finite α] {K : ℕ} (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)),
      (∀ n, IT.action n ω = next e g lev U n (history IT.obs IT.action IT.feedback n ω)) ∧
        ∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1 :=
  ((IT.isAlgEnvSeq_trajMeasure (twoAhead e g lev U) _).action_ae_all_eq_deterministic).and
    (ae_feedback_mem_Icc hν)

omit [DecidableEq α] [Nonempty α] [MeasurableSingletonClass α] in
/-- The smallest positive gap of an instance of `𝒫` is in `(0, 1]`. -/
lemma minGap_pos_le_one [Finite α] {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hsub : ∃ c, 0 < gap ν c) :
    0 < minGap ν ∧ minGap ν ≤ 1 := by
  obtain ⟨c, hc, h⟩ := exists_gap_eq_minGap hsub
  obtain ⟨h1, h2, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν c
  exact ⟨h ▸ hc, by linarith [h2.1, hν.2]⟩

/-- [INC-P014, proof of Lemma `lem:leader`, Step 3] The arithmetic of the exponents, with
`L = log t_{e+1}` and `h = h_{e-1}`. -/
private lemma leader_exponents {Δ h L : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hL : 0 ≤ L)
    (hh : (1 - Δ / 8) * L ≤ h) :
    Δ * h / 12 + (1 + Δ / 6) * L ≤ 3 * h ∧ (1 + Δ / 6) * L ≤ (1 + Δ / 3) * h := by
  have h1 : 7 / 8 * L ≤ h := le_trans (by gcongr; linarith) hh
  have h2 : (1 + Δ / 3) * ((1 - Δ / 8) * L) ≤ (1 + Δ / 3) * h := by gcongr
  have h3 : 0 ≤ Δ * (1 - Δ) * L := by
    have : 0 ≤ 1 - Δ := by linarith
    positivity
  constructor
  · have h4 : Δ * h ≤ 1 * h := by gcongr; linarith
    have h5 : Δ * L ≤ 1 * L := by gcongr
    linarith
  · linarith

/-- [INC-P014, Lemma `lem:leader`] For `e = ℓ + 2`, `ℓ ≥ i₀`,
`P(b_e is sub-optimal) ≤ C₁ e^(-Δ h_{e-1} / 12) t_{e+1}^(-(1 + Δ/6))`. -/
lemma measureReal_subopt_leader_le [Fintype α] {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) (hsub : ∃ c, 0 < gap ν c) (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : IsInput g lev U) {X : ℝ} {i₀ : ℕ}
    (hfit : LevelFits g lev U (minGap ν) X i₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ) :
    (trajMeasure (twoAhead e g lev U) (Environment.bandit ν)).real
      {ω | 0 < gap ν (leader e g U (ℓ + 2)
        (history IT.obs IT.action IT.feedback (g.t (ℓ + 2)) ω))} ≤
      leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) *
        Real.exp (-(minGap ν * lev (g.t (ℓ + 1)) / 12)) *
          (g.t (ℓ + 3) : ℝ) ^ (-(1 + minGap ν / 6)) := by
  set P := trajMeasure (twoAhead e g lev U) (Environment.bandit ν)
  set ms := ⨆ b, ∫ y, id y ∂(ν b) with hms
  obtain ⟨hΔ, hΔ1⟩ := minGap_pos_le_one hν hsub
  have hgapΔ (c : α) (hc : ∫ y, id y ∂(ν c) < ms) : minGap ν ≤ ms - ∫ y, id y ∂(ν c) :=
    minGap_le (sub_pos.mpr hc)
  set Δ := minGap ν
  set h := lev (g.t (ℓ + 1))
  have hh1 : 1 ≤ h := hin.one_le_level _ (g.strictMono.monotone (by omega))
  have hms1 : ms < 1 := hν.2
  obtain ⟨c', hc'⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ ∫ y, id y ∂(ν b))
  have hr0 : 0 ≤ ms - Δ / 2 := by
    obtain ⟨c, hc, hcΔ⟩ := exists_gap_eq_minGap hsub
    obtain ⟨h1, h2, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν c
    linarith [h2.1]
  set r := ms - Δ / 2 with hr
  have hκ := kappaBar_pos (by linarith : 0 ≤ ms) hms1
  have hL := (g.logEnd_nonneg (ℓ + 3) : 0 ≤ Real.log (g.t (ℓ + 3)))
  obtain ⟨hexp1, hexp2⟩ := leader_exponents hΔ hΔ1 hL (hfit.le_level (ℓ + 1) (by omega))
  have hT : (g.t (ℓ + 3) : ℝ) ^ (-(1 + Δ / 6)) =
      Real.exp (-((1 + Δ / 6) * Real.log (g.t (ℓ + 3)))) := by
    rw [Real.rpow_def_of_pos (g.t_pos (by omega))]
    ring_nf
  have hlog0 : 0 ≤ Real.log (1 / (1 - r)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  -- the inaccurate means
  have hP1 := measure_exists_mem_le_pullCount_abs_sub_gt_le (alg := twoAhead e g lev U) hν
    Set.univ (show 0 < 7 * h / Δ ^ 2 by positivity) (show 0 < 12 / 25 * Δ by positivity)
  have hB1 : Fintype.card α * (2 * Real.exp (-(2 * (12 / 25 * Δ) ^ 2 * (7 * h / Δ ^ 2))) /
      (1 - Real.exp (-(2 * (12 / 25 * Δ) ^ 2)))) ≤
      6 * Fintype.card α / Δ ^ 2 * Real.exp (-(3 * h)) := by
    have h1 : Real.exp (-(2 * (12 / 25 * Δ) ^ 2 * (7 * h / Δ ^ 2))) ≤ Real.exp (-(3 * h)) := by
      rw [Real.exp_le_exp, show 2 * (12 / 25 * Δ) ^ 2 * (7 * h / Δ ^ 2) = 2016 / 625 * h by
        field_simp; norm_num]
      linarith
    have h2 : Δ ^ 2 / 3 ≤ 1 - Real.exp (-(2 * (12 / 25 * Δ) ^ 2)) := by
      set z := 2 * (12 / 25 * Δ) ^ 2 with hz
      have hz' : z = 288 / 625 * Δ ^ 2 := by rw [hz]; ring
      have hΔ2 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
      have h3 : Real.exp (-z) ≤ 1 - Δ ^ 2 / 3 := by
        rw [Real.exp_neg]
        refine inv_le_of_inv_le₀ (by linarith) (le_trans ?_
          (Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ z)))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith [mul_nonneg (sq_nonneg Δ) (sub_nonneg.mpr hΔ2), sq_nonneg (Δ ^ 2)]
      linarith
    calc _ ≤ Fintype.card α * (2 * Real.exp (-(3 * h)) / (Δ ^ 2 / 3)) := by gcongr
      _ = _ := by field_simp; ring
  -- the rejection of an optimal arm
  have hP2 (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊h ^ 2⌋₊) :=
    measure_exists_pullCount_eq_le_mul_pseudoKinf_le (alg := twoAhead e g lev U) hν c'
      (mem_Icc.mp hn).1 hr0 (η := Δ / 4) (by linarith : r < ∫ y, id y ∂(ν c')) (by positivity)
      (by nlinarith) h
  have hB2 : ∑ n ∈ Finset.Icc 1 ⌊h ^ 2⌋₊, (4 + 2 * Real.log (1 / (1 - r))) *
      Real.exp (2 * (1 + 2 * (Δ / 4))) * n ^ 2 * Real.exp (-(1 + 2 * (Δ / 4)) * h) ≤
      21 * (4 + 2 * kappaBar ms) * (27 / Δ) ^ 6 *
        (Real.exp (-(Δ * h / 12)) * Real.exp (-((1 + Δ / 3) * h))) := by
    have h1 : Real.log (1 / (1 - r)) ≤ kappaBar ms := by
      refine Real.log_le_log (one_div_pos.mpr (by linarith)) ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h2 : Real.exp (2 * (1 + 2 * (Δ / 4))) ≤ 21 := by
      calc _ ≤ Real.exp (3 : ℕ) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ 2.7182818286 ^ 3 := by gcongr; exact Real.exp_one_lt_d9.le
        _ ≤ 21 := by norm_num
    have h3 : ∑ n ∈ Finset.Icc 1 ⌊h ^ 2⌋₊, (n : ℝ) ^ 2 ≤ h ^ 6 := by
      have h4 : (⌊h ^ 2⌋₊ : ℝ) ≤ h ^ 2 := Nat.floor_le (by positivity)
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊h ^ 2⌋₊, (h ^ 2) ^ 2 := sum_le_sum fun n hn ↦ by
            have : (n : ℝ) ≤ h ^ 2 := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans h4
            gcongr
        _ = ⌊h ^ 2⌋₊ * (h ^ 2) ^ 2 := by simp
        _ ≤ h ^ 2 * (h ^ 2) ^ 2 := by gcongr
        _ = h ^ 6 := by ring
    have h5 : h ^ 6 * Real.exp (-(Δ * h / 12)) ≤ (27 / Δ) ^ 6 := by
      have h6 := rpow_mul_exp_neg_mul_le (s := h) (c := Δ / 12) (p := (6 : ℕ)) (by linarith)
        (by positivity) (by norm_num)
      rw [Real.rpow_natCast, Real.rpow_natCast] at h6
      rw [show Δ * h / 12 = Δ / 12 * h by ring]
      refine h6.trans ?_
      gcongr ?_ ^ 6
      rw [div_le_div_iff₀ (by positivity) hΔ]
      push_cast
      nlinarith [Real.exp_one_gt_d9]
    calc _ = (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * (Δ / 4))) *
          (∑ n ∈ Finset.Icc 1 ⌊h ^ 2⌋₊, (n : ℝ) ^ 2) * Real.exp (-(1 + 2 * (Δ / 4)) * h) := by
          rw [mul_sum, sum_mul]
      _ ≤ (4 + 2 * kappaBar ms) * 21 * h ^ 6 * Real.exp (-(1 + 2 * (Δ / 4)) * h) := by gcongr
      _ = 21 * (4 + 2 * kappaBar ms) * (h ^ 6 * Real.exp (-(Δ * h / 12))) *
          (Real.exp (-(Δ * h / 12)) * Real.exp (-((1 + Δ / 3) * h))) := by
          rw [← Real.exp_add, mul_assoc _ (h ^ 6 * _), mul_assoc (h ^ 6), ← Real.exp_add]
          ring_nf
      _ ≤ _ := by gcongr
  -- the union bound
  have hP : P {ω | 0 < gap ν (leader e g U (ℓ + 2)
      (history IT.obs IT.action IT.feedback (g.t (ℓ + 2)) ω))} ≤
      ENNReal.ofReal (6 * Fintype.card α / Δ ^ 2 * Real.exp (-(3 * h)) +
        21 * (4 + 2 * kappaBar ms) * (27 / Δ) ^ 6 *
          (Real.exp (-(Δ * h / 12)) * Real.exp (-((1 + Δ / 3) * h)))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
      (hP1.trans ?_) ((measure_biUnion_finset_le (Finset.Icc 1 ⌊h ^ 2⌋₊) _).trans
        ((sum_le_sum hP2).trans ?_))))
    · filter_upwards [ae_run e g lev U hν] with ω ⟨hrun, hY⟩ hω
      rcases subopt_leader_cases hrun hY hin hfit hΔ hms1
        (fun c ↦ le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c) hgapΔ hc' hℓ hi
        (sub_pos.mp hω) with h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, h1⟩)
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hB1
    · rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal hB2
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hP).trans ?_
  have h1 : Real.exp (-(3 * h)) ≤
      Real.exp (-(Δ * h / 12)) * Real.exp (-((1 + Δ / 6) * Real.log (g.t (ℓ + 3)))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact (neg_le_neg hexp1).trans_eq (neg_add _ _)
  have h2 : Real.exp (-((1 + Δ / 3) * h)) ≤
      Real.exp (-((1 + Δ / 6) * Real.log (g.t (ℓ + 3)))) := Real.exp_le_exp.mpr (neg_le_neg hexp2)
  rw [hT, leaderConst]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by positivity))).trans_eq (by ring)

end Incognita.P014.TwoAhead
