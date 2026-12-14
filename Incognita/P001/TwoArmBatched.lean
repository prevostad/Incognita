/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.FourLocal
public import Incognita.P001.TwoArmLipschitzBatched
public import Mathlib.Analysis.Calculus.MeanValue

/-! # P001, `lem:K2-conv`: convergence of the batched versions of test-then-commit

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_tc_batched_v2` (version 4,
erratum E2: the grid of `TC_δ(b, S)` contains `4S`, convergence along every `δ = 1/N`) and
`Incognita.Statements.P001.twoArm_tc_batched` (version 3, `4SN ∈ ℕ`, a special case via
`TwoArm.tcBatchedEnd_eq_tcBatched`).

* **Symmetry and closed form of the batched risk.** For `1 ≤ L ≤ g.m`, `tcState` switches once at
  the first index `1 ≤ k ≤ L` with `|z k| ≥ b` or `k = L`, so the time on arm `1` telescopes to
  `g.time k / 2 + 1{z k < 0}(1 - g.time k)` (`tcWorseTime_eq_of_first_stop`). Negating `z` negates
  `tcState` whenever `z j ≠ 0` on `1, …, L` (`tcState_neg`), and `tcVec (-s) 0 = tcVec s 1`, whence
  `r(TC_δ, (m - v, m + v)) = r(TC_δ, (m + v, m - v))` (`risk_tcOnGrid_swap_eq`).
* **Immediate crossing.** For `U_s = μs + B_s`, if `U` hits `±b` at `c < S` without crossing `±b`
  on `(c, c + η)`, then for rationals `0 < q₀ < c < q₁ < c + η`, `sup_{s ∈ [q₀, q₁]} (±U_s) = b`.
  Writing this supremum as `(±U_{q₀}) + sup_{r ∈ [0, q₁ - q₀] ∩ ℚ} (±(U_{q₀ + r} - U_{q₀}))`, the
  summands are independent (`IsPreBrownianReal.indepFun_shift`) and the first is a non-degenerate
  Gaussian, so the event is null (`ae_immediate_crossing`).
* **Pointwise and uniform convergence.** On the full-measure event of `ae_immediate_crossing`, the
  grid stopping clock converges to `H ∧ S` and the sign of `U` at it stabilizes, so dominated
  convergence gives pointwise convergence for every `v ≥ 0` (`tendsto_risk_tcBatchedEnd`). The
  derivative bounds `twoArm_tc_lipschitz` and `twoArm_tc_lipschitz_batched_v2` give
  equi-Lipschitzness on `[0, M]` (`abs_sub_le_of_hasDerivWithinAt`), yielding uniform convergence
  on `[-M, M]` uniformly in `m` (`tendstoUniform_tcBatchedEnd`).
* **Value bounds.** Taking the infimum over `TC_δ(b, S)` gives `V^♭([-M, M]²) ≤ sup_v r_TC(v)`,
  and `V_K(H) ≤ V^♭(H)` (`valueOn_le_batchedValueOn`, from `discrete_isLimitPolicy` and
  `discrete_likelihood`) together with `four_local` gives `V_2 ≤ sup_v r_TC(v)`.

## Main statements

* `Incognita.P001.twoArm_tc_batched_v2` [INC-P001, Lemma `lem:K2-conv`, version 4].
* `Incognita.P001.twoArm_tc_batched` [INC-P001, Lemma `lem:K2-conv`, version 3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm
  Incognita.StochasticBandits.LimitGame

section State

variable {b : ℝ} {L : ℕ}

/-- Every run of `tcState` with `1 ≤ L` has a first stopping index `k ∈ [1, L]`: strictly before
`k`, `|z j| < b`, and at `k`, either `|z k| ≥ b` or `k = L`. -/
lemma exists_first_tcStop (hL : 1 ≤ L) (b : ℝ) (z : ℕ → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ (∀ j, 1 ≤ j → j < k → |z j| < b) ∧ (b ≤ |z k| ∨ k = L) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ (b ≤ |z k| ∨ k = L) := ⟨L, hL, le_rfl, Or.inr rfl⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, fun j hj1 hjk ↦ ?_,
    (Nat.find_spec hex).2.2⟩
  by_contra h; push Not at h
  exact Nat.find_min hex hjk ⟨hj1, hjk.le.trans (Nat.find_spec hex).2.1, Or.inl h⟩

/-- Strictly before the first stopping index `k`, the state of the batched test is `0`. -/
lemma tcState_eq_zero_of_lt {z : ℕ → ℝ} {k : ℕ} (hkL : k ≤ L)
    (hbefore : ∀ j, 1 ≤ j → j < k → |z j| < b) :
    ∀ j < k, tcState b L z j = 0 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjk
    have hj0 := ih (by omega)
    have hlt := hbefore (j + 1) (by omega) hjk
    change (if tcState b L z j ≠ 0 then tcState b L z j else
      if b ≤ |z (j + 1)| ∨ j + 1 = L then (if 0 ≤ z (j + 1) then 1 else -1) else 0) = 0
    simp only [hj0, ne_eq, not_true_eq_false, ↓reduceIte, not_le.2 hlt, show j + 1 ≠ L by omega,
      or_self]

/-- At and after the first stopping index `k`, `tcState` equals the sign of `z k`. -/
lemma tcState_eq_sign_of_le {z : ℕ → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (hbefore : ∀ j, 1 ≤ j → j < k → |z j| < b) (hstop : b ≤ |z k| ∨ k = L) :
    ∀ j, k ≤ j → tcState b L z j = if 0 ≤ z k then 1 else -1 := by
  have hk_eq : tcState b L z k = if 0 ≤ z k then 1 else -1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm0 := tcState_eq_zero_of_lt hkL hbefore m (by omega)
    change (if tcState b L z m ≠ 0 then tcState b L z m else
      if b ≤ |z (m + 1)| ∨ m + 1 = L then (if 0 ≤ z (m + 1) then 1 else -1) else 0) = _
    simp only [hm0, ne_eq, not_true_eq_false, ↓reduceIte, hstop]
  have hne : (if 0 ≤ z k then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base => exact hk_eq
  | succ j _ ih =>
    change (if tcState b L z j ≠ 0 then tcState b L z j else _) = _
    rw [ih]; simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]

/-- Closed form of the time on arm `1` (`Φ(z)`) in terms of the first stopping index `k`: it
telescopes to `t_k / 2 + 1{z k < 0}(1 - t_k)`. -/
lemma tcWorseTime_eq_of_first_stop (g : TimeGrid) {z : ℕ → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L) (hLm : L ≤ g.m)
    (hbefore : ∀ j, 1 ≤ j → j < k → |z j| < b) (hstop : b ≤ |z k| ∨ k = L) :
    ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) * tcVec (tcState b L z j) 1 =
      g.time k / 2 + if z k < 0 then 1 - g.time k else 0 := by
  have hkm : k ≤ g.m := hkL.trans hLm
  rw [← Finset.sum_range_add_sum_Ico _ hkm]
  have h1 : ∑ j ∈ Finset.range k, (g.time (j + 1) - g.time j) * tcVec (tcState b L z j) 1 =
      g.time k / 2 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [tcState_eq_zero_of_lt hkL hbefore j (Finset.mem_range.1 hj)],
      ← Finset.sum_mul, Finset.sum_range_sub g.time, time_zero, sub_zero]
    simp only [tcVec, ↓reduceIte]; ring
  have hval : tcVec (if 0 ≤ z k then (1 : ℝ) else -1) 1 = if z k < 0 then 1 else 0 := by
    by_cases hneg : z k < 0
    · simp only [not_le.2 hneg, hneg, ↓reduceIte, tcVec]; norm_num
    · simp only [le_of_not_gt hneg, hneg, ↓reduceIte, tcVec]; norm_num
  have h2 : ∑ j ∈ Finset.Ico k g.m, (g.time (j + 1) - g.time j) * tcVec (tcState b L z j) 1 =
      if z k < 0 then 1 - g.time k else 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [tcState_eq_sign_of_le hk1 hkL hbefore hstop j (Finset.mem_Ico.1 hj).1, hval],
      ← Finset.sum_mul, Finset.sum_Ico_eq_sub _ hkm, Finset.sum_range_sub g.time,
      Finset.sum_range_sub g.time, time_m, time_zero]
    split_ifs <;> ring
  rw [h1, h2]

/-- Negating the state swaps the two arms in `tcVec`. -/
lemma tcVec_neg_zero (s : ℝ) : tcVec (-s) 0 = tcVec s 1 := by
  unfold tcVec
  by_cases h0 : s = 0
  · subst h0; simp
  · by_cases hp : 0 < s
    · simp [h0, hp, not_lt.2 (neg_nonpos.2 hp.le)]
    · simp [h0, hp, neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) h0)]

/-- Negating the statistics negates `tcState`, provided no statistic in `1, …, L` vanishes. -/
lemma tcState_neg (hL : 1 ≤ L) {z : ℕ → ℝ} (hz : ∀ j, 1 ≤ j → j ≤ L → z j ≠ 0) :
    ∀ j, tcState b L (fun k ↦ -z k) j = -tcState b L z j := by
  intro j
  induction j with
  | zero => simp [tcState]
  | succ j ih =>
    change (if tcState b L (fun k ↦ -z k) j ≠ 0 then tcState b L (fun k ↦ -z k) j else
      if b ≤ |-z (j + 1)| ∨ j + 1 = L then (if 0 ≤ -z (j + 1) then 1 else -1) else 0) =
      -(if tcState b L z j ≠ 0 then tcState b L z j else
        if b ≤ |z (j + 1)| ∨ j + 1 = L then (if 0 ≤ z (j + 1) then 1 else -1) else 0)
    rw [ih, abs_neg]
    by_cases h0 : tcState b L z j = 0
    · simp only [h0, neg_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      have hjL : j + 1 ≤ L := by by_contra hgt; exact tcState_ne_zero hL z (by omega) h0
      have hne := hz (j + 1) (by omega) hjL
      split_ifs with _ _ hpos _
      · exact absurd (le_antisymm (by linarith) hpos) hne
      · norm_num
      · norm_num
      · exact absurd (le_antisymm (by linarith) (by linarith)) hne
      · simp
    · simp [h0]

/-- The risk of `tcOnGrid b g L` at `![m + v, m - v]` (`v ≥ 0`) is finite: the loss is at most
`2v`. -/
lemma risk_tcOnGrid_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} (hP : IsStrongModel (Fin 2) P U Y) (b : ℝ) (g : TimeGrid)
    {L : ℕ} (hL1 : 1 ≤ L) (hLm : L ≤ g.m) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    (tcOnGrid b g L).risk P U Y ![m + v, m - v] ≠ ⊤ := by
  have := hP.isProbabilityMeasure
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * v)) ?_
  calc (tcOnGrid b g L).risk P U Y ![m + v, m - v]
      ≤ ∫⁻ _, ENNReal.ofReal (2 * v) ∂P := lintegral_mono fun ω ↦ by
        rw [loss_run_tcOnGrid b g L hL1 hLm _ _ hv m]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by linarith)
          (abs_le.1 (abs_tcWorseTime_le b g L _)).2)
    _ = ENNReal.ofReal (2 * v) := by simp

/-- **Symmetry of the batched risk**: swapping the arms does not change the risk of
`tcOnGrid b g L` (`1 ≤ L ≤ g.m`). -/
lemma risk_tcOnGrid_swap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} (hP : IsStrongModel (Fin 2) P U Y) (b : ℝ) (g : TimeGrid)
    {L : ℕ} (hL1 : 1 ≤ L) (hLm : L ≤ g.m) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    (tcOnGrid b g L).risk P U Y ![m - v, m + v] =
      (tcOnGrid b g L).risk P U Y ![m + v, m - v] := by
  have := hP.isProbabilityMeasure
  set B : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2 with hBdef
  set c : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (g.time (min k L) / 4) with hcdef
  set Φ : (ℕ → ℝ) → ℝ := fun z ↦ ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) *
    tcVec (tcState b L z j) 1
  have hB : IsPreBrownianReal B P := isPreBrownianReal_balanced hP
  have hBm : ∀ t, Measurable (B t) := fun t ↦
    ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2
  have hBc : ∀ ω, Continuous fun t ↦ B t ω := fun ω ↦ by fun_prop
  have hae_ne : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → k ≤ L → 2 * v * c k + (-B (c k) ω) ≠ 0 := by
    have hfin : ∀ k ∈ Finset.Icc 1 L, ∀ᵐ ω ∂P, 2 * v * c k + (-B (c k) ω) ≠ 0 := fun k hk ↦ by
      obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.1 hk
      have htk : 0 < g.time k := by
        rw [← time_zero g, time_eq g (Nat.zero_le _), time_eq g (hkL.trans hLm)]
        exact Subtype.coe_lt_coe.2 (g.strictMono (Fin.mk_lt_mk.2 (by omega)))
      have hck : 0 < c k := by simp only [hcdef, min_eq_left hkL, Real.toNNReal_pos]; linarith
      have := nullSingletonClass_gaussianReal (μ := 0) hck.ne'
      rw [ae_iff]; simp only [ne_eq, not_not]
      have hset : {ω | 2 * v * c k + -B (c k) ω = 0} = B (c k) ⁻¹' {2 * v * c k} := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        constructor <;> intro h <;> linarith
      rw [hset, ← Measure.map_apply (hBm (c k)) (measurableSet_singleton _),
        (hB.hasLaw_eval (c k)).map_eq]
      exact measure_singleton _
    exact ((ae_ball_iff (Finset.countable_toSet (Finset.Icc 1 L))).2 hfin).mono
      fun ω hω k hk1 hkL ↦ hω k (Finset.mem_Icc.2 ⟨hk1, hkL⟩)
  have hΦm : Measurable Φ := measurable_tcWorseTime b g L
  have hΦnn : ∀ z, 0 ≤ Φ z := fun z ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sub_nonneg.2 (time_mono g j.le_succ)) (tcVec_one_nonneg _)
  have hint : Integrable (fun ω ↦ 2 * v * Φ fun k ↦ 2 * v * c k + (-B (c k) ω)) P :=
    (Integrable.of_bound (hΦm.comp (Measurable.of_eval fun k ↦ measurable_const.add
      (hBm (c k)).neg)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_tcWorseTime_le b g L _)).const_mul _
  have h1 : (tcOnGrid b g L).risk P U Y ![m - v, m + v] =
      ENNReal.ofReal (∫ ω, 2 * v * Φ (fun k ↦ 2 * v * c k + (-B (c k) ω)) ∂P) := by
    rw [DiscretePolicy.risk, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ mul_nonneg (by linarith) (hΦnn _))]
    refine lintegral_congr_ae (hae_ne.mono fun ω hω ↦ ?_)
    have hz : (fun k ↦ balancedStat (c k) (LimitGame.drift (Fin 2) ![m - v, m + v] (Y ω))) =
        fun k ↦ -(2 * v * c k + (-B (c k) ω)) := by
      funext k
      rw [balancedStat_drift]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hBdef]
      ring
    simp only [LimitGame.loss, DiscretePolicy.run, iSup_fin_two, Fin.sum_univ_two,
      max_eq_right (show m - v ≤ m + v by linarith), Matrix.cons_val_zero, Matrix.cons_val_one,
      alloc_one_tcOnGrid b g L hL1 hLm, sub_self, zero_mul, add_zero]
    congr 1
    rw [show m + v - (m - v) = 2 * v by ring]
    congr 1
    rw [hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tcState_neg hL1 hω j, tcVec_neg_zero]
  rw [h1, ← ENNReal.ofReal_toReal (risk_tcOnGrid_ne_top hP b g hL1 hLm hv m),
    risk_tcOnGrid_eq hP b g hL1 hLm hv m, ← integral_const_mul]
  congr 1
  exact integral_eval_eq_of_isPreBrownianReal (B := fun s ω ↦ -B s ω) (B' := B)
    hB.neg (fun t ↦ (hBm t).neg) (fun ω ↦ (hBc ω).neg) hB hBm hBc
    (measurable_const.mul (hΦm.comp (Measurable.of_eval fun k ↦
      measurable_const.add (measurable_pi_apply k)))) c

end State

section Crossing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- On a fixed rational interval `[q₀, q₁]` with `0 < q₀`, the supremum of `μs + B_s` over
`[q₀, q₁] ∩ ℚ` almost surely differs from `b`: it decomposes as `(μq₀ + B_{q₀}) +
sup_{r ∈ [0, q₁ - q₀] ∩ ℚ} (μr + (B_{q₀ + r} - B_{q₀}))`, a sum of independent variables where the
first is a non-degenerate Gaussian. -/
lemma ae_iSup_interval_ne (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (μ b : ℝ) {q₀ q₁ : ℚ} (hq₀ : 0 < q₀) :
    ∀ᵐ ω ∂P, (⨆ r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀},
        ((μ * (r.val : ℝ) + (B (Real.toNNReal (q₀ : ℝ) + Real.toNNReal (r.val : ℝ)) ω -
          B (Real.toNNReal (q₀ : ℝ)) ω) : ℝ) : EReal)) ≠
      ((b - (μ * (Real.toNNReal (q₀ : ℝ) : ℝ) + B (Real.toNNReal (q₀ : ℝ)) ω) : ℝ) : EReal) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set t₀ : ℝ≥0 := Real.toNNReal (q₀ : ℝ)
  have ht₀ : 0 < t₀ := Real.toNNReal_pos.2 (Rat.cast_pos.2 hq₀)
  set I_q := {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀}
  set g : (ℝ≥0 → ℝ) → EReal := fun f ↦
    ⨆ r : I_q, ((μ * (r.val : ℝ) + f (Real.toNNReal (r.val : ℝ)) : ℝ) : EReal)
  set h : (Set.Iic t₀ → ℝ) → ℝ := fun f ↦ μ * (t₀ : ℝ) + f ⟨t₀, le_rfl⟩
  have hg : Measurable g := Measurable.iSup fun _ ↦
    measurable_coe_real_ereal.comp (measurable_const.add (measurable_pi_apply _))
  have hh : Measurable h := measurable_const.add (measurable_pi_apply _)
  set Z : Ω → EReal := fun ω ↦ g fun t ↦ B (t₀ + t) ω - B t₀ ω
  set X : Ω → ℝ := fun ω ↦ μ * (t₀ : ℝ) + B t₀ ω
  have hZ : Measurable Z := hg.comp (Measurable.of_eval fun t ↦ (hBm (t₀ + t)).sub (hBm t₀))
  have hX : Measurable X := measurable_const.add (hBm t₀)
  have hmap : P.map (fun ω ↦ (Z ω, X ω)) = (P.map Z).prod (P.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hX.aemeasurable).1
      ((hB.indepFun_shift t₀).comp hg hh)
  set E : Set (EReal × ℝ) := {p | p.1 = ((b - p.2 : ℝ) : EReal)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst
    (measurable_coe_real_ereal.comp (measurable_const.sub measurable_snd))
  have hnullX : ∀ c : ℝ, P.map X {c} = 0 := fun c ↦ by
    have := nullSingletonClass_gaussianReal (μ := 0) ht₀.ne'
    rw [Measure.map_apply hX (measurableSet_singleton c),
      show X ⁻¹' {c} = B t₀ ⁻¹' {c - μ * (t₀ : ℝ)} by ext ω; simp [X, eq_sub_iff_add_eq'],
      ← Measure.map_apply (hBm t₀) (measurableSet_singleton _), (hB.hasLaw_eval t₀).map_eq]
    exact measure_singleton _
  rw [ae_iff]; simp only [ne_eq, not_not]
  change P ((fun ω ↦ (Z ω, X ω)) ⁻¹' E) = 0
  rw [← Measure.map_apply (hZ.prodMk hX) hE, hmap, Measure.prod_apply hE]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ z, P.map X (Prod.mk z ⁻¹' E) ∂P.map Z
      ≤ ∫⁻ _, (0 : ℝ≥0∞) ∂P.map Z := lintegral_mono fun z ↦
        le_of_eq (measure_mono_null (t := {b - z.toReal}) (fun x hx ↦ by
          simp only [mem_preimage, mem_ofPred_eq, E] at hx
          have : z.toReal = b - x := by rw [hx, EReal.toReal_coe]
          simp [this]) (hnullX _))
    _ = 0 := lintegral_zero

/-- Almost surely, `μs + B_s` cannot attain a one-sided local maximum equal to `b` on any rational
interval `[q₀, q₁]` with `0 < q₀ < q₁`. -/
lemma ae_no_oneSided_touch (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (μ b : ℝ) :
    ∀ᵐ ω ∂P, ∀ (q₀ q₁ : ℚ), 0 < q₀ → q₀ < q₁ → ∀ c : ℝ≥0, (q₀ : ℝ) < c → (c : ℝ) < q₁ →
      μ * c + B c ω = b → ¬ ∀ s : ℝ≥0, (q₀ : ℝ) ≤ s → (s : ℝ) ≤ q₁ → μ * s + B s ω ≤ b := by
  have hall : ∀ᵐ ω ∂P, ∀ p : {p : ℚ × ℚ // 0 < p.1 ∧ p.1 < p.2},
      (⨆ r : {r : ℚ // 0 ≤ r ∧ r ≤ p.val.2 - p.val.1},
        ((μ * (r.val : ℝ) + (B (Real.toNNReal (p.val.1 : ℝ) + Real.toNNReal (r.val : ℝ)) ω -
          B (Real.toNNReal (p.val.1 : ℝ)) ω) : ℝ) : EReal)) ≠
        ((b - (μ * (Real.toNNReal (p.val.1 : ℝ) : ℝ) + B (Real.toNNReal (p.val.1 : ℝ)) ω) : ℝ) :
          EReal) :=
    ae_all_iff.2 fun p ↦ ae_iSup_interval_ne hB hBm μ b p.property.1
  filter_upwards [hall] with ω hω q₀ q₁ hq₀ hq c hc0 hc1 hUc_eq hle
  apply hω ⟨(q₀, q₁), hq₀, hq⟩
  set U : ℝ≥0 → ℝ := fun s ↦ μ * s + B s ω
  have hUc : Continuous U := by have := hBc ω; fun_prop
  set t₀ : ℝ≥0 := Real.toNNReal (q₀ : ℝ)
  have ht₀ : (t₀ : ℝ) = q₀ := Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq₀.le)
  have hterm : ∀ r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀},
      μ * (r.val : ℝ) + (B (t₀ + Real.toNNReal (r.val : ℝ)) ω - B t₀ ω) =
        U (t₀ + Real.toNNReal (r.val : ℝ)) - U t₀ := fun r ↦ by
    simp only [U, NNReal.coe_add, Real.coe_toNNReal _ (Rat.cast_nonneg.2 r.property.1)]; ring
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun r ↦ EReal.coe_le_coe_iff.2 (sub_le_sub_right (hle _ ?_ ?_) _)
    · simp only [NNReal.coe_add, ht₀]; linarith [NNReal.coe_nonneg (Real.toNNReal (r.val : ℝ))]
    · have hr1 : (r.val : ℝ) ≤ (q₁ : ℝ) - q₀ := by exact_mod_cast r.property.2
      simp only [NNReal.coe_add, ht₀, Real.coe_toNNReal _ (Rat.cast_nonneg.2 r.property.1)]
      linarith
  · by_contra hlt; push Not at hlt
    set S_sup : EReal := ⨆ r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀},
      ((U (t₀ + Real.toNNReal (r.val : ℝ)) - U t₀ : ℝ) : EReal)
    have hbot : S_sup ≠ ⊥ := fun hb ↦ by
      have h0 : ((U (t₀ + Real.toNNReal ((0 : ℚ) : ℝ)) - U t₀ : ℝ) : EReal) ≤ S_sup :=
        le_iSup (f := fun r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀} ↦
          ((U (t₀ + Real.toNNReal (r.val : ℝ)) - U t₀ : ℝ) : EReal))
          ⟨0, le_rfl, sub_nonneg.2 hq.le⟩
      rw [hb] at h0
      exact EReal.coe_ne_bot _ (le_bot_iff.1 h0)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : EReal) = S_sup :=
      ⟨S_sup.toReal, EReal.coe_toReal (ne_top_of_lt hlt) hbot⟩
    have hylt : y < b - U t₀ := EReal.coe_lt_coe_iff.1 (hy.trans_lt hlt)
    obtain ⟨δ, hδ, hUδ⟩ := Metric.continuousAt_iff.1 hUc.continuousAt ((b - U t₀ - y) / 2)
      (by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (show max (q₀ : ℝ) ((c : ℝ) - δ) < min (q₁ : ℝ) ((c : ℝ) + δ) by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨Rat.cast_lt.2 hq, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hq_gt0 : (q₀ : ℝ) < q := (le_max_left _ _).trans_lt hq_lo
    have hq_lt1 : (q : ℝ) < q₁ := hq_hi.trans_le (min_le_left _ _)
    have hq_nn : (0 : ℝ) ≤ q := (Rat.cast_nonneg.2 hq₀.le).trans hq_gt0.le
    set r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀} :=
      ⟨q - q₀, sub_nonneg.2 (Rat.cast_le.1 hq_gt0.le), sub_le_sub_right (Rat.cast_le.1 hq_lt1.le) _⟩
    have htr : t₀ + Real.toNNReal (r.val : ℝ) = Real.toNNReal (q : ℝ) := by
      ext
      rw [NNReal.coe_add, ht₀, Real.coe_toNNReal _ (Rat.cast_nonneg.2 r.property.1),
        Real.coe_toNNReal _ hq_nn]
      simp only [r, Rat.cast_sub]; ring
    have hUclose : |U (Real.toNNReal (q : ℝ)) - b| < (b - U t₀ - y) / 2 := by
      have hdist : dist (Real.toNNReal (q : ℝ)) c < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_lt]
        exact ⟨by linarith [(le_max_right (q₀ : ℝ) ((c : ℝ) - δ)).trans_lt hq_lo],
          by linarith [hq_hi.trans_le (min_le_right (q₁ : ℝ) ((c : ℝ) + δ))]⟩
      simpa [Real.dist_eq, U, hUc_eq] using hUδ hdist
    have hle_y : ((U (t₀ + Real.toNNReal (r.val : ℝ)) - U t₀ : ℝ) : EReal) ≤ (y : EReal) :=
      hy ▸ le_iSup (f := fun r : {r : ℚ // 0 ≤ r ∧ r ≤ q₁ - q₀} ↦
        ((U (t₀ + Real.toNNReal (r.val : ℝ)) - U t₀ : ℝ) : EReal)) r
    rw [htr, EReal.coe_le_coe_iff] at hle_y
    linarith [(abs_lt.1 hUclose).1]

/-- **Immediate crossing and non-degeneracy at `S`**: almost surely for a continuous Brownian motion
`B` and drift `μ`, `B_0 = 0`, `|μS + B_S| ≠ b`, and whenever `H < S`, `|μs + B_s|` strictly exceeds
`b` arbitrarily soon after `H`. -/
lemma ae_immediate_crossing (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {b : ℝ} (hb : 0 < b) {S : ℝ≥0} (hS : 0 < S) (μ : ℝ) :
    ∀ᵐ ω ∂P, B 0 ω = 0 ∧ |μ * S + B S ω| ≠ b ∧
      (tcClock B μ b S ω < S → ∀ η : ℝ, 0 < η →
        ∃ s : ℝ≥0, tcClock B μ b S ω < s ∧ (s : ℝ) < tcClock B μ b S ω + η ∧ s ≤ S ∧
          b < |μ * s + B s ω|) := by
  have hSnull : ∀ c : ℝ, ∀ᵐ ω ∂P, μ * S + B S ω ≠ c := fun c ↦ by
    have := nullSingletonClass_gaussianReal (μ := 0) hS.ne'
    rw [ae_iff]; simp only [ne_eq, not_not]
    rw [show {ω | μ * S + B S ω = c} = B S ⁻¹' {c - μ * S} by ext ω; simp [eq_sub_iff_add_eq'],
      ← Measure.map_apply (hBm S) (measurableSet_singleton _), (hB.hasLaw_eval S).map_eq]
    exact measure_singleton _
  filter_upwards [hB.eval_zero_ae_eq_zero, hSnull b, hSnull (-b),
    ae_no_oneSided_touch hB hBm hBc μ b,
    ae_no_oneSided_touch hB.neg (fun t ↦ (hBm t).neg) (fun ω ↦ (hBc ω).neg) (-μ) b]
    with ω h0 hSb hSnb hpos hneg
  refine ⟨h0, fun h ↦ by rcases eq_or_eq_neg_of_abs_eq h with h' | h' <;> tauto, ?_⟩
  intro hcS η hη
  by_contra hno; push Not at hno
  set c := tcClock B μ b S ω
  have hhit : ∃ s ≤ S, b ≤ |μ * s + B s ω| := by
    by_contra hnh; exact hcS.ne (tcClock_eq_of_not_hit hnh)
  have hU_abs : |μ * c + B c ω| = b := le_antisymm
    (abs_le.2 ⟨neg_le_tcValue (hBc ω) h0 hb, tcClock_value_le (hBc ω) h0 hb⟩)
    ((exists_le_iff_le_abs_tcValue (hBc ω) μ b S).1 hhit)
  have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.coe_nonneg fun heq ↦ by
    have hc0 : c = 0 := NNReal.coe_eq_zero.1 heq.symm
    rw [hc0, NNReal.coe_zero, mul_zero, h0, add_zero, abs_zero] at hU_abs; linarith
  obtain ⟨q₀, hq₀_pos, hq₀_lt⟩ := exists_rat_btwn hc_pos
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (lt_min (show (c : ℝ) < c + η by linarith)
    (NNReal.coe_lt_coe.2 hcS))
  have hq₀' : 0 < q₀ := Rat.cast_pos.1 hq₀_pos
  have hq : q₀ < q₁ := Rat.cast_lt.1 (hq₀_lt.trans hq₁_gt)
  have hle_all : ∀ s : ℝ≥0, (q₀ : ℝ) ≤ s → (s : ℝ) ≤ q₁ → |μ * s + B s ω| ≤ b := fun s _ hs1 ↦ by
    by_cases hsc : s < c
    · by_contra hgt; push Not at hgt
      exact notMem_of_lt_hittingBtwn (u := fun s ω ↦ μ * s + B s ω) (s := {x | b ≤ |x|})
        hsc zero_le hgt.le
    · by_cases heq : s = c
      · rw [heq, hU_abs]
      · exact hno s (lt_of_le_of_ne (not_lt.1 hsc) (Ne.symm heq))
          (hs1.trans_lt (hq₁_lt.trans_le (min_le_left _ _)))
          (NNReal.coe_le_coe.1 (hs1.trans (hq₁_lt.le.trans (min_le_right _ _))))
  rcases eq_or_eq_neg_of_abs_eq hU_abs with hpos_eq | hneg_eq
  · exact hpos q₀ q₁ hq₀' hq c hq₀_lt hq₁_gt hpos_eq fun s hs0 hs1 ↦
      (abs_le.1 (hle_all s hs0 hs1)).2
  · exact hneg q₀ q₁ hq₀' hq c hq₀_lt hq₁_gt (by simp only [Pi.neg_apply]; linarith)
      fun s hs0 hs1 ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.1 (hle_all s hs0 hs1)).1]

end Crossing

section Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- Basic bounds on `tcGrid S N hN` and its test end index `tcEndIndex S N`:
`1 ≤ L ≤ m` and `g.time L = 4S`. -/
lemma tcGrid_props {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {N : ℕ} (hN : 0 < N) :
    1 ≤ tcEndIndex S N ∧ tcEndIndex S N ≤ (tcGrid S N hN).m ∧
      (tcGrid S N hN).time (tcEndIndex S N) = 4 * S := by
  obtain ⟨hi, ht⟩ := tcGrid_t_tcEndIndex S N hN
  have hLm : tcEndIndex S N ≤ (tcGrid S N hN).m := by omega
  have htL : (tcGrid S N hN).time (tcEndIndex S N) = 4 * S := by
    rw [time_eq _ hLm, ← coe_tcEndTime S hS']; exact congrArg Subtype.val ht
  have hL1 : 1 ≤ tcEndIndex S N := by
    by_contra h0
    have h0' : (tcGrid S N hN).time (tcEndIndex S N) = 0 := by
      rw [show tcEndIndex S N = 0 by omega, time_zero]
    linarith [NNReal.coe_pos.2 hS]
  exact ⟨hL1, hLm, htL⟩

/-- Every multiple `j/N` with `0 < j/N < 4S` appears in `tcGrid S N hN` at some index
`1 ≤ i < tcEndIndex S N`. -/
lemma exists_tcGrid_index_eq {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {N : ℕ} (hN : 0 < N)
    {j : ℕ} (hj1 : 1 ≤ j) (hjS : (j : ℝ) / N < 4 * S) :
    ∃ i : ℕ, 1 ≤ i ∧ i < tcEndIndex S N ∧ (tcGrid S N hN).time i = (j : ℝ) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ N := ((div_lt_one hN').1 (by linarith)).le
    exact_mod_cast this
  set x : I := Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)
  have hx_val : (x : ℝ) = (j : ℝ) / N := congrArg Subtype.val (Set.projIcc_of_mem
    (a := (0 : ℝ)) (b := 1) zero_le_one
    ⟨div_nonneg (Nat.cast_nonneg j) hN'.le, div_le_one_of_le₀ (by exact_mod_cast hjN) hN'.le⟩)
  obtain ⟨i, hi⟩ : x ∈ Set.range (tcGrid S N hN).t := by
    rw [tcGrid, TimeGrid.range_ofFinset_t]
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩))
  obtain ⟨_, _, htL⟩ := tcGrid_props hS hS' hN
  have hti : (tcGrid S N hN).time i = (j : ℝ) / N := by
    rw [time_eq _ (Nat.lt_succ_iff.1 i.isLt), hi, hx_val]
  refine ⟨i, ?_, ?_, hti⟩
  · by_contra h0
    have : (tcGrid S N hN).time i = 0 := by rw [show (i : ℕ) = 0 by omega, time_zero]
    linarith [div_pos (Nat.cast_pos.2 (by omega : 0 < j)) hN']
  · by_contra hge; push Not at hge
    have hle := time_mono (tcGrid S N hN) hge
    rw [htL, hti] at hle; linarith

/-- Pathwise convergence of the batched worse-arm time `Φ_N` to the continuous-time worse-arm time
`2(H ∧ S) + 1{U_{H ∧ S} < 0}(1 - 4(H ∧ S))` on the full-measure event of
`ae_immediate_crossing`. -/
lemma tendsto_tcWorseTime_path {B : ℝ≥0 → ℝ} (hBc : Continuous B) (h0 : B 0 = 0)
    {μ b : ℝ} (hb : 0 < b) {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (hSb : |μ * S + B S| ≠ b)
    (hcross : tcClock (fun s (_ : Unit) ↦ B s) μ b S () < S → ∀ η : ℝ, 0 < η →
      ∃ s : ℝ≥0, tcClock (fun s (_ : Unit) ↦ B s) μ b S () < s ∧
        (s : ℝ) < tcClock (fun s (_ : Unit) ↦ B s) μ b S () + η ∧ s ≤ S ∧
        b < |μ * s + B s|) :
    Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        ∑ j ∈ Finset.range (tcGrid S N hN).m,
          ((tcGrid S N hN).time (j + 1) - (tcGrid S N hN).time j) *
            tcVec (tcState b (tcEndIndex S N) (fun k ↦
              μ * (Real.toNNReal ((tcGrid S N hN).time (min k (tcEndIndex S N)) / 4) : ℝ) +
                B (Real.toNNReal ((tcGrid S N hN).time (min k (tcEndIndex S N)) / 4))) j) 1
      else 0)
      atTop
      (nhds (2 * (tcClock (fun s (_ : Unit) ↦ B s) μ b S () : ℝ) +
        if μ * tcClock (fun s (_ : Unit) ↦ B s) μ b S () +
            B (tcClock (fun s (_ : Unit) ↦ B s) μ b S ()) < 0 then
          1 - 4 * (tcClock (fun s (_ : Unit) ↦ B s) μ b S () : ℝ)
        else 0)) := by
  set c : ℝ≥0 := tcClock (fun s (_ : Unit) ↦ B s) μ b S ()
  set U : ℝ≥0 → ℝ := fun s ↦ μ * s + B s
  have hUc : Continuous U := by fun_prop
  by_cases hcS : c = S
  · have hlt_all : ∀ s ≤ S, |U s| < b := fun s hs ↦ by
      by_contra hge; push Not at hge
      have h1 := (exists_le_iff_le_abs_tcValue (B := fun s (_ : Unit) ↦ B s) (ω := ())
        hBc μ b S).1 ⟨s, hs, hge⟩
      have h2 := tcClock_value_le (B := fun s (_ : Unit) ↦ B s) (μ := μ) (S := S) (ω := ())
        hBc h0 hb
      have h3 := neg_le_tcValue (B := fun s (_ : Unit) ↦ B s) (μ := μ) (S := S) (ω := ())
        hBc h0 hb
      exact hSb (hcS ▸ le_antisymm (abs_le.2 ⟨h3, h2⟩) h1)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNpos : 0 < N := by omega
    simp only [hNpos, ↓reduceDIte]
    obtain ⟨hL1, hLm, htL⟩ := tcGrid_props hS hS' hNpos
    set g := tcGrid S N hNpos; set L := tcEndIndex S N
    set z : ℕ → ℝ := fun k ↦ U (Real.toNNReal (g.time (min k L) / 4))
    rw [tcWorseTime_eq_of_first_stop g hL1 le_rfl hLm (fun j _ hjL ↦ hlt_all _ (by
      rw [Real.toNNReal_le_iff_le_coe]; linarith [time_mono g (min_le_right j L)])) (Or.inr rfl)]
    have hck : Real.toNNReal (g.time (min L L) / 4) = S := by
      ext; simp only [min_self, htL]
      rw [show 4 * (S : ℝ) / 4 = (S : ℝ) by ring, Real.coe_toNNReal _ S.coe_nonneg]
    simp only [hck, htL, hcS]; split_ifs <;> ring
  · have hc_lt : c < S := lt_of_le_of_ne (tcClock_le _ _ _ _ _) hcS
    have hhit : ∃ s ≤ S, b ≤ |U s| := by
      by_contra hnh; exact hcS (tcClock_eq_of_not_hit (B := fun s (_ : Unit) ↦ B s) hnh)
    have hU_abs : |U c| = b := le_antisymm
      (abs_le.2 ⟨neg_le_tcValue (B := fun s (_ : Unit) ↦ B s) (ω := ()) hBc h0 hb,
        tcClock_value_le (B := fun s (_ : Unit) ↦ B s) (ω := ()) hBc h0 hb⟩)
      ((exists_le_iff_le_abs_tcValue (B := fun s (_ : Unit) ↦ B s) (ω := ()) hBc μ b S).1 hhit)
    have hU_ne : U c ≠ 0 := fun h ↦ by rw [h, abs_zero] at hU_abs; linarith
    obtain ⟨δ₁, hδ₁, hUδ₁⟩ := Metric.continuousAt_iff.1 hUc.continuousAt |U c| (abs_pos.2 hU_ne)
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := min (min δ₁ (ε / 6)) ((S : ℝ) - c)
    have hη : 0 < η := lt_min (lt_min hδ₁ (by positivity))
      (sub_pos.2 (NNReal.coe_lt_coe.2 hc_lt))
    obtain ⟨s₀, hcs₀, hs₀η, _, hs₀b⟩ := hcross hc_lt η hη
    have hs₀_ltS : (s₀ : ℝ) < S := by linarith [min_le_right (min δ₁ (ε / 6)) ((S : ℝ) - c)]
    have hs₀_pos : 0 < (s₀ : ℝ) := lt_of_le_of_lt c.coe_nonneg (NNReal.coe_lt_coe.2 hcs₀)
    obtain ⟨δ₂, hδ₂, hUδ₂⟩ := Metric.continuousAt_iff.1
      ((continuous_abs.comp hUc).continuousAt (x := s₀)) (|U s₀| - b) (sub_pos.2 hs₀b)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / (4 * (s₀ : ℝ))) (1 / (4 * δ₂)))
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
    have hN_gt : max (1 / (4 * (s₀ : ℝ))) (1 / (4 * δ₂)) < N :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (le_max_left _ _).trans hN)
    have h1N_s₀ : 1 < 4 * (s₀ : ℝ) * N := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * s₀)).1
        (lt_of_le_of_lt (le_max_left _ _) hN_gt)
      linarith
    have h1N_δ₂ : 1 / (4 * (N : ℝ)) < δ₂ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ₂)).1
        (lt_of_le_of_lt (le_max_right _ _) hN_gt)
      linarith
    simp only [hNpos, ↓reduceDIte]
    obtain ⟨hL1, hLm, htL⟩ := tcGrid_props hS hS' hNpos
    set g := tcGrid S N hNpos; set L := tcEndIndex S N
    set z : ℕ → ℝ := fun k ↦ U (Real.toNNReal (g.time (min k L) / 4))
    obtain ⟨k, hk1, hkL, hbefore, hstop⟩ := exists_first_tcStop hL1 b z
    rw [tcWorseTime_eq_of_first_stop g hk1 hkL hLm hbefore hstop]
    set c_N : ℝ≥0 := Real.toNNReal (g.time k / 4)
    have hcN_coe : (c_N : ℝ) = g.time k / 4 :=
      Real.coe_toNNReal _ (by linarith [time_zero g ▸ time_mono g (Nat.zero_le k)])
    have hzk : z k = U c_N := by simp only [z, min_eq_left hkL, c_N]
    have hcN_leS : c_N ≤ S := by
      rw [← NNReal.coe_le_coe, hcN_coe]; linarith [time_mono g hkL]
    have hc_le_cN : c ≤ c_N := by
      rcases hstop with hge | rfl
      · exact hittingBtwn_le_of_mem (u := fun s (_ : Unit) ↦ U s) (s := {x | b ≤ |x|})
          zero_le hcN_leS (hzk ▸ hge)
      · rw [show c_N = S by ext; rw [hcN_coe, htL]; ring]; exact hc_lt.le
    have hcN_le_s₀ : (c_N : ℝ) ≤ s₀ := by
      set j : ℕ := ⌊4 * (s₀ : ℝ) * N⌋₊
      have hj_le : (j : ℝ) ≤ 4 * (s₀ : ℝ) * N := Nat.floor_le (by positivity)
      obtain ⟨i, hi1, hiL, hti⟩ := exists_tcGrid_index_eq hS hS' hNpos
        ((Nat.one_le_floor_iff _).2 h1N_s₀.le) ((div_lt_iff₀ hN').2 (by nlinarith))
      set s_i : ℝ≥0 := Real.toNNReal (g.time i / 4)
      have hsi_coe : (s_i : ℝ) = (j : ℝ) / (4 * N) := by
        rw [Real.coe_toNNReal _ (by rw [hti]; positivity), hti]; ring
      have hsi_dist : dist s_i s₀ < δ₂ := by
        rw [NNReal.dist_eq, hsi_coe, abs_lt]
        have hj_gt := Nat.sub_one_lt_floor (4 * (s₀ : ℝ) * N)
        exact ⟨by
          have h1 : (4 * (s₀ : ℝ) * N - 1) / (4 * N) < (j : ℝ) / (4 * N) :=
            div_lt_div_of_pos_right hj_gt (by positivity)
          have h2 : (4 * (s₀ : ℝ) * N - 1) / (4 * N) = (s₀ : ℝ) - 1 / (4 * N) := by field_simp
          linarith, by
          have h1 : (j : ℝ) / (4 * N) ≤ (4 * (s₀ : ℝ) * N) / (4 * N) :=
            div_le_div_of_nonneg_right hj_le (by positivity)
          have h2 : (4 * (s₀ : ℝ) * N) / (4 * N) = (s₀ : ℝ) := by field_simp
          linarith⟩
      have hzi_gt : b < |z i| := by
        have hclose : abs (|U s_i| - |U s₀|) < |U s₀| - b := by
          simpa [Real.dist_eq] using hUδ₂ hsi_dist
        rw [show z i = U s_i by simp only [z, s_i, show min i L = i from min_eq_left hiL.le]]
        linarith [(abs_lt.1 hclose).1]
      have hki : k ≤ i := by
        by_contra hik; push Not at hik; exact not_lt.2 hzi_gt.le (hbefore i hi1 hik)
      have hj_div : (j : ℝ) / N ≤ 4 * s₀ := (div_le_iff₀ hN').2 hj_le
      linarith [time_mono g hki]
    have hdiff_abs : |(c_N : ℝ) - c| < η := by
      rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hc_le_cN))]; linarith
    have hcloseU : |U c_N - U c| < |U c| := by
      have hdist : dist c_N c < δ₁ := by
        rw [NNReal.dist_eq]
        exact hdiff_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      simpa [Real.dist_eq] using hUδ₁ hdist
    have hdiff_eps : |(c_N : ℝ) - c| < ε / 6 :=
      hdiff_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Real.dist_eq, show g.time k = 4 * (c_N : ℝ) by linarith]
    by_cases hneg : U c < 0
    · rw [abs_of_neg hneg] at hcloseU
      have hz_neg : z k < 0 := hzk ▸ by linarith [(abs_lt.1 hcloseU).2]
      have hneg' : μ * ↑c + B c < 0 := hneg
      simp only [hz_neg, hneg', ↓reduceIte]
      rw [show 4 * (c_N : ℝ) / 2 + (1 - 4 * (c_N : ℝ)) - (2 * (c : ℝ) + (1 - 4 * (c : ℝ))) =
        -2 * ((c_N : ℝ) - c) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have hpos : 0 < U c := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hU_ne)
      rw [abs_of_pos hpos] at hcloseU
      have hz_nn : ¬ z k < 0 := not_lt.2 (hzk ▸ by linarith [(abs_lt.1 hcloseU).1])
      have hneg' : ¬ μ * ↑c + B c < 0 := hneg
      simp only [hz_nn, hneg', ↓reduceIte, add_zero]
      rw [show 4 * (c_N : ℝ) / 2 - 2 * (c : ℝ) = 2 * ((c_N : ℝ) - c) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

/-- **Pointwise convergence** (Step 1 of [INC-P001, Lemma `lem:K2-conv`]): for every `v ≥ 0` and
`m : ℝ`, the risk of `TC_{1/N}(b, S)` converges to `r_TC(v)` as `N → ∞`. -/
lemma tendsto_risk_tcBatchedEnd (hP : IsStrongModel (Fin 2) P U Y) {b : ℝ} (hb : 0 < b)
    {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        ((tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v]).toReal else 0)
      atTop
      (nhds (tcRisk P (fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) b S v)) := by
  have := hP.isProbabilityMeasure
  set B : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2
  have hB : IsPreBrownianReal B P := isPreBrownianReal_balanced hP
  have hBm : ∀ t, Measurable (B t) := fun t ↦
    ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2
  have hBc : ∀ ω, Continuous fun t ↦ B t ω := fun ω ↦ by fun_prop
  set F : ℕ → Ω → ℝ := fun N ω ↦ if hN : 0 < N then
      ∑ j ∈ Finset.range (tcGrid S N hN).m,
        ((tcGrid S N hN).time (j + 1) - (tcGrid S N hN).time j) *
          tcVec (tcState b (tcEndIndex S N) (fun k ↦
            2 * v * (Real.toNNReal ((tcGrid S N hN).time (min k (tcEndIndex S N)) / 4) : ℝ) +
              B (Real.toNNReal ((tcGrid S N hN).time (min k (tcEndIndex S N)) / 4)) ω) j) 1
    else 0
  set F_lim : Ω → ℝ := fun ω ↦ 2 * (tcClock B (2 * v) b S ω : ℝ) +
    if 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0 then
      1 - 4 * (tcClock B (2 * v) b S ω : ℝ)
    else 0
  have hdom : Tendsto (fun N ↦ ∫ ω, F N ω ∂P) atTop (nhds (∫ ω, F_lim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ by
        by_cases hN : 0 < N
        · simp only [F, hN, ↓reduceDIte]
          exact ((measurable_tcWorseTime b (tcGrid S N hN) (tcEndIndex S N)).comp
            (Measurable.of_eval fun k ↦ measurable_const.add (hBm _))).aestronglyMeasurable
        · simp only [F, hN, ↓reduceDIte]; exact aestronglyMeasurable_const)
      (integrable_const 1)
      (fun N ↦ ae_of_all _ fun ω ↦ by
        by_cases hN : 0 < N
        · simp only [F, hN, ↓reduceDIte, Real.norm_eq_abs]
          exact abs_tcWorseTime_le b (tcGrid S N hN) (tcEndIndex S N) _
        · simp [F, hN])
      ((ae_immediate_crossing hB hBm hBc hb hS (2 * v)).mono fun ω ⟨h0, hSb, hcross⟩ ↦ by
        have hclock_eq : tcClock (fun s (_ : Unit) ↦ B s ω) (2 * v) b S () =
            tcClock B (2 * v) b S ω := hittingBtwn_congr fun _ ↦ rfl
        simpa only [F, F_lim, hclock_eq] using tendsto_tcWorseTime_path (B := fun s ↦ B s ω)
          (hBc ω) h0 hb hS hS' hSb (by simpa only [hclock_eq] using hcross))
  rw [← (integral_tcLoss hB hBm hBc hb (S := S) v).2, integral_const_mul]
  refine (hdom.const_mul (2 * v)).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hNpos : 0 < N := by omega
  obtain ⟨hL1, hLm, _⟩ := tcGrid_props hS hS' hNpos
  simp only [hNpos, ↓reduceDIte, F]
  exact (risk_tcOnGrid_eq hP b (tcGrid S N hNpos) hL1 hLm hv m).symm

end Pointwise

section Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- Mean value theorem on `[0, M]`: a function whose derivative within `[0, ∞)` is bounded by
`2 + 4v√S` at every `v ≥ 0` is `(2 + 4M√S)`-Lipschitz on `[0, M]`. -/
lemma abs_sub_le_of_hasDerivWithinAt {f : ℝ → ℝ} {S : ℝ≥0} {M : ℝ}
    (hf : ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ, HasDerivWithinAt f r' (Ici 0) v ∧
      |r'| ≤ 2 + 4 * v * Real.sqrt S)
    {x y : ℝ} (hx : x ∈ Icc 0 M) (hy : y ∈ Icc 0 M) :
    |f y - f x| ≤ (2 + 4 * M * Real.sqrt S) * |y - x| := by
  classical
  set f' : ℝ → ℝ := fun v ↦ if hv : 0 ≤ v then (hf v hv).choose else 0
  have hderiv : ∀ v ∈ Icc 0 M, HasDerivWithinAt f (f' v) (Icc 0 M) v := fun v hv ↦ by
    simp only [f', hv.1, ↓reduceDIte]
    exact (hf v hv.1).choose_spec.1.mono Icc_subset_Ici_self
  have hbound : ∀ v ∈ Icc 0 M, ‖f' v‖ ≤ 2 + 4 * M * Real.sqrt S := fun v hv ↦ by
    simp only [f', hv.1, ↓reduceDIte, Real.norm_eq_abs]
    calc |(hf v hv.1).choose| ≤ 2 + 4 * v * Real.sqrt S := (hf v hv.1).choose_spec.2
      _ ≤ 2 + 4 * M * Real.sqrt S := by gcongr; exact hv.2
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 M).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy

/-- Both `m`-independence and symmetry in `v` for `tcPolicyRisk`: it equals `ENNReal.ofReal` of
`tcRisk` at `|v|`. -/
lemma tcPolicyRisk_eq_abs (hP : IsStrongModel (Fin 2) P U Y) {b : ℝ} (hb : 0 < b)
    {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) (m v : ℝ) :
    tcPolicyRisk P Y b S ![m + v, m - v] =
      ENNReal.ofReal (tcRisk P (fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) b S |v|) := by
  have := hP.isProbabilityMeasure
  by_cases hv0 : 0 ≤ v
  · rw [abs_of_nonneg hv0]; exact tcPolicyRisk_eq hP hb hS' hv0 m
  · have hvec : (![m + v, m - v] : Fin 2 → ℝ) = ![m - |v|, m + |v|] := by
      ext i; fin_cases i <;> simp [abs_of_neg (not_le.1 hv0), sub_eq_add_neg]
    rw [hvec, (twoArm_tc_risk P U Y hP P _ (isPreBrownianReal_balanced hP)
      (fun t ↦ ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2)
      (fun ω ↦ by fun_prop) b hb S hS hS' |v| (abs_nonneg v) m).2]
    exact tcPolicyRisk_eq hP hb hS' (abs_nonneg v) m

/-- Both `m`-independence and symmetry in `v` for the risk of `tcBatchedEnd`. -/
lemma risk_tcBatchedEnd_eq_abs (hP : IsStrongModel (Fin 2) P U Y) {b : ℝ}
    {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {N : ℕ} (hN : 0 < N) (m v : ℝ) :
    (tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v] =
      ENNReal.ofReal (((tcBatchedEnd b S N hN).risk P U Y ![|v|, -|v|]).toReal) := by
  obtain ⟨hL1, hLm, _⟩ := tcGrid_props hS hS' hN
  have haux : ∀ m' : ℝ, (tcBatchedEnd b S N hN).risk P U Y ![m' + |v|, m' - |v|] =
      ENNReal.ofReal (((tcBatchedEnd b S N hN).risk P U Y ![|v|, -|v|]).toReal) := fun m' ↦ by
    rw [tcBatchedEnd, ← ENNReal.ofReal_toReal (risk_tcOnGrid_ne_top hP b _ hL1 hLm (abs_nonneg v)
      m'), risk_tcOnGrid_eq hP b _ hL1 hLm (abs_nonneg v) m',
      ← risk_tcOnGrid_eq hP b _ hL1 hLm (abs_nonneg v) 0]
    simp
  by_cases hv0 : 0 ≤ v
  · simpa [abs_of_nonneg hv0] using haux m
  · have hvec : (![m + v, m - v] : Fin 2 → ℝ) = ![m - |v|, m + |v|] := by
      ext i; fin_cases i <;> simp [abs_of_neg (not_le.1 hv0), sub_eq_add_neg]
    rw [hvec, tcBatchedEnd, risk_tcOnGrid_swap_eq hP b _ hL1 hLm (abs_nonneg v) m]
    exact haux m

/-- **Uniform convergence** (Step 2 of [INC-P001, Lemma `lem:K2-conv`]): on `|v| ≤ M`, uniformly in
`m` and `v`, the risk of `TC_{1/N}(b, S)` converges to `r(TC(b, S), h)`. -/
lemma tendstoUniform_tcBatchedEnd (hP : IsStrongModel (Fin 2) P U Y) {b : ℝ} (hb : 0 < b)
    {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {M : ℝ} (hM : 0 < M) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N → ∀ m v : ℝ, |v| ≤ M →
      (tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v] ≤
          tcPolicyRisk P Y b S ![m + v, m - v] + ENNReal.ofReal ε ∧
        tcPolicyRisk P Y b S ![m + v, m - v] ≤
          (tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v] + ENNReal.ofReal ε := by
  have := hP.isProbabilityMeasure
  set B : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2
  set f : ℝ → ℝ := fun v ↦ tcRisk P B b S v
  set fN : ℕ → ℝ → ℝ := fun N v ↦ if hN : 0 < N then
    ((tcBatchedEnd b S N hN).risk P U Y ![v, -v]).toReal else 0
  have hflip : ∀ x y : ℝ, x ∈ Icc 0 M → y ∈ Icc 0 M →
      |f y - f x| ≤ (2 + 4 * M * Real.sqrt S) * |y - x| := fun x y hx hy ↦
    abs_sub_le_of_hasDerivWithinAt (twoArm_tc_lipschitz P B (isPreBrownianReal_balanced hP)
      (fun t ↦ ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2)
      (fun ω ↦ by fun_prop) b hb S hS hS') hx hy
  have hfNlip : ∀ N : ℕ, 0 < N → ∀ x y : ℝ, x ∈ Icc 0 M → y ∈ Icc 0 M →
      |fN N y - fN N x| ≤ (2 + 4 * M * Real.sqrt S) * |y - x| := fun N hN x y hx hy ↦
    abs_sub_le_of_hasDerivWithinAt (fun v hv ↦ by
      rw [show fN N = fun v ↦ ((tcBatchedEnd b S N hN).risk P U Y ![0 + v, 0 - v]).toReal by
        funext x; simp [fN, hN]]
      exact twoArm_tc_lipschitz_batched_v2 P U Y hP b hb S hS hS' N hN 0 v hv) hx hy
  intro ε hε
  set L : ℝ := 2 + 4 * M * Real.sqrt S
  set K : ℕ := ⌈3 * L * M / ε⌉₊ + 1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.succ_pos _)
  have hstep : L * (M / K) ≤ ε / 3 := by
    have hKge : 3 * L * M / ε ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [mul_div_assoc', div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]
    linarith [(div_le_iff₀ hε).1 hKge]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((Filter.eventually_all_finset (Finset.range (K + 1))).2 fun j _ ↦ by
      have hpt : Tendsto (fun N ↦ fN N ((j : ℝ) * M / K)) atTop (nhds (f ((j : ℝ) * M / K))) :=
        (tendsto_risk_tcBatchedEnd hP hb hS hS' (by positivity) 0).congr fun N ↦ by
          by_cases hN : 0 < N <;> simp [fN, hN]
      exact eventually_atTop.2 ((Metric.tendsto_atTop.1 hpt (ε / 3) (by positivity)).imp
        fun N h ↦ by simpa [Real.dist_eq] using h))
  refine ⟨max N₀ 1, fun N hN hNge m v hvM ↦ ?_⟩
  set w : ℝ := |v|
  set j : ℕ := ⌊w * K / M⌋₊
  have hjK : j ≤ K := Nat.floor_le_of_le ((div_le_iff₀ hM).2 (by nlinarith [abs_nonneg v]))
  set vj : ℝ := (j : ℝ) * M / K
  have hvj_mem : vj ∈ Icc 0 M :=
    ⟨by positivity, (div_le_iff₀ hKpos).2 (by nlinarith [show (j : ℝ) ≤ K by exact_mod_cast hjK])⟩
  have hdist_w : |w - vj| ≤ M / K := by
    have hj_le : (j : ℝ) ≤ w * K / M := Nat.floor_le (by positivity)
    have hj_gt : w * K / M - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
    rw [abs_le]
    exact ⟨by
      have : vj ≤ w := (div_le_iff₀ hKpos).2 (((le_div_iff₀ hM).1 hj_le).trans_eq (by ring))
      linarith [show 0 ≤ M / K by positivity], by
      have h1 : (w * K / M - 1) * M / K < (j : ℝ) * M / K := by gcongr
      have h2 : (w * K / M - 1) * M / K = w - M / K := by field_simp
      linarith⟩
  have hclose : |fN N w - f w| ≤ ε := by
    have h1 := hfNlip N hN vj w hvj_mem ⟨abs_nonneg v, hvM⟩
    have h2 := hN₀ N ((le_max_left _ _).trans hNge) j (Finset.mem_range.2 (by omega))
    have h3 := hflip w vj ⟨abs_nonneg v, hvM⟩ hvj_mem
    rw [abs_sub_comm vj w] at h3
    have htri1 := abs_add_le (fN N w - fN N vj + (fN N vj - f vj)) (f vj - f w)
    have htri2 := abs_add_le (fN N w - fN N vj) (fN N vj - f vj)
    have hmul : L * |w - vj| ≤ L * (M / K) := mul_le_mul_of_nonneg_left hdist_w (by positivity)
    have heq : fN N w - f w = (fN N w - fN N vj) + (fN N vj - f vj) + (f vj - f w) := by ring
    rw [heq]; linarith
  rw [risk_tcBatchedEnd_eq_abs hP hS hS' hN m v, tcPolicyRisk_eq_abs hP hb hS hS' m v]
  have hfN_eq : ((tcBatchedEnd b S N hN).risk P U Y ![w, -w]).toReal = fN N w := by simp [fN, hN]
  rw [hfN_eq]
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hclose).2])).trans ENNReal.ofReal_add_le,
    (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hclose).1])).trans ENNReal.ofReal_add_le⟩

end Uniform

section Conclusion

/-- Every batched policy induces a limit policy with the same risk (`discrete_isLimitPolicy`,
`discrete_likelihood`), so `V_K(H) ≤ V^♭(H)` for every set `H`. -/
lemma valueOn_le_batchedValueOn {α Ω : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}
    (hP : IsStrongModel α P U Y) (H : Set (α → ℝ)) :
    valueOn α H ≤ batchedValueOn α P U Y H := by
  refine le_iInf₂ fun π _ ↦ (iInf₂_le (π.law P U Y) (discrete_isLimitPolicy P U Y hP π)).trans
    (iSup₂_le fun h hh ↦ ?_)
  rw [← (discrete_likelihood P U Y hP π h).2.2]
  exact le_iSup₂_of_le h hh le_rfl

/-- `V^♭([-M, M]²) ≤ sup_v r_TC(v)` for every `M > 0`, from the uniform convergence of
`TC_{1/N}(b, S)` on `[-M, M]²`. -/
lemma batchedValueOn_box_le_tcPolicyRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} (hP : IsStrongModel (Fin 2) P U Y)
    {b : ℝ} (hb : 0 < b) {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {M : ℝ} (hM : 0 < M) :
    batchedValueOn (Fin 2) P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      ⨆ v : ℝ, tcPolicyRisk P Y b S ![v, -v] := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := tendstoUniform_tcBatchedEnd hP hb hS hS' hM ε (NNReal.coe_pos.2 hε)
  set N : ℕ := max N₀ 1
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine (iInf₂_le (tcBatchedEnd b S N hN) (isBatched_tcBatchedEnd b S N hN)).trans
    (iSup₂_le fun h hh ↦ ?_)
  set m : ℝ := (h 0 + h 1) / 2; set v : ℝ := (h 0 - h 1) / 2
  have hh_eq : h = ![m + v, m - v] := by ext i; fin_cases i <;> simp [m, v] <;> ring
  have h0_mem := hh 0 (mem_univ _); have h1_mem := hh 1 (mem_univ _)
  have hvM : |v| ≤ M := abs_le.2 ⟨by dsimp only [v]; linarith [h0_mem.1, h1_mem.2],
    by dsimp only [v]; linarith [h0_mem.2, h1_mem.1]⟩
  have htc_indep : tcPolicyRisk P Y b S ![m + v, m - v] = tcPolicyRisk P Y b S ![v, -v] := by
    rw [tcPolicyRisk_eq_abs hP hb hS hS' m v,
      show (![v, -v] : Fin 2 → ℝ) = ![0 + v, 0 - v] by ext i; fin_cases i <;> simp,
      tcPolicyRisk_eq_abs hP hb hS hS' 0 v]
  rw [hh_eq]
  calc (tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v]
      ≤ tcPolicyRisk P Y b S ![m + v, m - v] + ENNReal.ofReal (ε : ℝ) :=
        (hN₀ N hN (le_max_left _ _) m v hvM).1
    _ = tcPolicyRisk P Y b S ![v, -v] + (ε : ℝ≥0∞) := by
        rw [htc_indep, ENNReal.ofReal_coe_nnreal]
    _ ≤ (⨆ v : ℝ, tcPolicyRisk P Y b S ![v, -v]) + (ε : ℝ≥0∞) := by
        gcongr; exact le_iSup (fun v ↦ tcPolicyRisk P Y b S ![v, -v]) v

/-- [INC-P001, Lemma `lem:K2-conv`] Let `b > 0`, `S ∈ (0, 1/4]` and `M > 0`. Then
`sup_{|v| ≤ M} |r(TC_δ(b, S), h) - r_TC(v)| → 0` as `δ → 0` along the batch lengths with
`1/δ ∈ ℕ` (the grid of `TC_δ(b, S)` contains the time `4S`, Definition `def:K2-tc`). Hence
`V^♭([-M, M]²) ≤ sup_v r_TC(v)` for every `M`, and `V_2 ≤ sup_v r_TC(v)`. -/
theorem twoArm_tc_batched_v2
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (M : ℝ) (hM : 0 < M) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N → ∀ m v : ℝ, |v| ≤ M →
        (Incognita.StochasticBandits.TwoArm.tcBatchedEnd b S N hN).risk P U Y ![m + v, m - v] ≤
            Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] +
              ENNReal.ofReal ε ∧
          Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] ≤
            (Incognita.StochasticBandits.TwoArm.tcBatchedEnd b S N hN).risk P U Y
                ![m + v, m - v] +
              ENNReal.ofReal ε) ∧
    Incognita.StochasticBandits.LimitGame.batchedValueOn (Fin 2) P U Y
        (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] ∧
    Incognita.StochasticBandits.LimitGame.value (Fin 2) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] := by
  refine ⟨tendstoUniform_tcBatchedEnd hP hb hS hS' hM,
    batchedValueOn_box_le_tcPolicyRisk hP hb hS hS' hM, ?_⟩
  rw [four_local (α := Fin 2)]
  exact iSup₂_le fun M' hM' ↦ (valueOn_le_batchedValueOn hP _).trans
    (batchedValueOn_box_le_tcPolicyRisk hP hb hS hS' hM')

/-- [INC-P001, Lemma `lem:K2-conv`, version 3] Let `b > 0`, `S ∈ (0, 1/4]` and `M > 0`. Then
`sup_{|v| ≤ M} |r(TC_δ(b, S), h) - r_TC(v)| → 0` as `δ → 0` along the batch lengths with
`1/δ ∈ ℕ` and `4S/δ ∈ ℕ`. Hence `V^♭([-M, M]²) ≤ sup_v r_TC(v)` for every `M`, and
`V_2 ≤ sup_v r_TC(v)`.

Follows from `twoArm_tc_batched_v2` via `TwoArm.tcBatchedEnd_eq_tcBatched` (when `4SN ∈ ℕ`,
`tcBatched` agrees with `tcBatchedEnd`). -/
theorem twoArm_tc_batched
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (M : ℝ) (hM : 0 < M) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N →
      (∃ L : ℕ, (L : ℝ) = 4 * S * N) → ∀ m v : ℝ, |v| ≤ M →
        (Incognita.StochasticBandits.TwoArm.tcBatched b S N hN).risk P U Y ![m + v, m - v] ≤
            Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] +
              ENNReal.ofReal ε ∧
          Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] ≤
            (Incognita.StochasticBandits.TwoArm.tcBatched b S N hN).risk P U Y ![m + v, m - v] +
              ENNReal.ofReal ε) ∧
    Incognita.StochasticBandits.LimitGame.batchedValueOn (Fin 2) P U Y
        (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] ∧
    Incognita.StochasticBandits.LimitGame.value (Fin 2) ≤
      ⨆ v : ℝ, Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![v, -v] := by
  obtain ⟨hconv, hbox, hval⟩ := twoArm_tc_batched_v2 P U Y hP b hb S hS hS' M hM
  refine ⟨fun ε hε ↦ ?_, hbox, hval⟩
  obtain ⟨N₀, hN₀⟩ := hconv ε hε
  refine ⟨N₀, fun N hN hNge ⟨L, hL⟩ m v hvM ↦ ?_⟩
  rw [← tcBatchedEnd_eq_tcBatched b hS' hN hL]
  exact hN₀ N hN hNge m v hvM

end Conclusion

end Incognita.P001
