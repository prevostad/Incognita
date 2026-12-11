/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmLipschitz
public import Incognita.StochasticBandits.TwoArmGridTest

/-! # P001, `lem:K2-lip` (second claim): the batched test is Lipschitz in the gap

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_tc_lipschitz_batched_v2`
(the policy `TC_δ(b, S)` of version 4, whose grid contains the time `4S`) and
`Incognita.Statements.P001.twoArm_tc_lipschitz_batched` (version 3, `4SN ∈ ℕ`, a special case).

* **The run of the batched test.** While the test goes on, both arms are pulled at equal rates, so
  at the batch end `t_k` each arm has been observed during `t_k/2` (`allocFrom_time_of_balanced`)
  and the statistic read by the policy is the balanced statistic `Ū` at the clock `t_k/4`. Hence
  the proportions of `tcOnGrid b g L` are those of the batched test run on the values
  `z_k = Ū(t_{k ∧ L}/4)` (`propsUpTo_tcOnGrid`): the state of the test only reads `z_k` while
  it has not committed (`tcState_congr_of_zero`), that is for `k ≤ L` (`tcState_ne_zero`).
  The time on the worse arm is `Φ(z) = ∑_j (t_{j+1} - t_j) tcVec(state_j)_2 ∈ [0, 1]`, and on a
  strong model `z_k = 2v c_k + B_{c_k}` with `c_k = t_{k ∧ L}/4 ≤ S` and the Brownian motion
  `B_s = (W_1(2s) - W_2(2s))/2` (`risk_tcOnGrid_eq`).
* **Lipschitz.** As for the first claim (`twoArm_tc_lipschitz`), the change of measure is at the
  fixed clock `S`, by Tau Ceti's Girsanov theorem: `E[Φ(μc + B_c)] = E_μ[Φ(B_c)]` under `P` tilted
  by `μ B_S`, since all the clocks `c_k` are at most `S` (`integral_drift_eq_tilted`), and the
  derivative of `v ↦ 2v E_{2v}[Φ(B_c)]` is bounded by `2 + 4v√S`
  (`hasDerivAt_two_mul_integral_drift`), by `hasDerivAt_integral_tilted` and
  `abs_integral_mul_sub_le`. The paper differentiates at the commitment clock instead.

## Main statements

* `Incognita.P001.twoArm_tc_lipschitz_batched_v2` [INC-P001, Lemma `lem:K2-lip`, second claim].
* `Incognita.P001.twoArm_tc_lipschitz_batched` [INC-P001, Lemma `lem:K2-lip`, second claim,
  version 3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm
  Incognita.StochasticBandits.LimitGame

section State

variable {b : ℝ} {L : ℕ}

/-- Once the batched test has committed, it stays committed. -/
lemma tcState_ne_zero_of_le {z : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (hj : tcState b L z j ≠ 0) :
    tcState b L z k ≠ 0 := by
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ k _ ih =>
    change (if tcState b L z k ≠ 0 then tcState b L z k else _) ≠ 0
    simp only [ne_eq, ih, not_false_eq_true, ↓reduceIte]

/-- The batched test has committed by its last batch end `L ≥ 1`. -/
lemma tcState_ne_zero (hL : 1 ≤ L) (z : ℕ → ℝ) {k : ℕ} (hk : L ≤ k) : tcState b L z k ≠ 0 := by
  refine tcState_ne_zero_of_le hk ?_
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  change (if tcState b (j + 1) z j ≠ 0 then tcState b (j + 1) z j else _) ≠ 0
  split_ifs with h1 h2 h3
  · exact h1
  · norm_num
  · norm_num
  · exact absurd (Or.inr rfl) h2

/-- The state of the batched test depends on the statistic `z (k + 1)` only while it has not
committed after the batch end `k`. -/
lemma tcState_congr_of_zero {z z' : ℕ → ℝ} (j : ℕ)
    (h : ∀ k, k < j → tcState b L z k = 0 → z (k + 1) = z' (k + 1)) :
    tcState b L z j = tcState b L z' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun k hk ↦ h k (by omega)
    change (if tcState b L z j ≠ 0 then tcState b L z j else _) =
      (if tcState b L z' j ≠ 0 then tcState b L z' j else _)
    rw [← ih']
    by_cases h0 : tcState b L z j = 0
    · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, h j (by omega) h0]
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]

lemma tcVec_one_nonneg (s : ℝ) : 0 ≤ tcVec s 1 := by
  unfold tcVec
  split_ifs <;> simp

lemma tcVec_one_le (s : ℝ) : tcVec s 1 ≤ 1 := by
  unfold tcVec
  split_ifs <;> simp; norm_num

end State

section Grid

variable (g : TimeGrid)

lemma time_eq {j : ℕ} (hj : j ≤ g.m) : g.time j = g.t ⟨j, by omega⟩ := by
  simp only [TimeGrid.time, min_eq_left hj]

lemma time_mono : Monotone g.time := fun i j hij ↦ by
  unfold TimeGrid.time
  exact Subtype.coe_le_coe.2 (g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hij)))

lemma time_zero : g.time 0 = 0 := by
  rw [time_eq g (Nat.zero_le _)]
  exact congrArg Subtype.val g.t_zero

lemma time_m : g.time g.m = 1 := by
  rw [time_eq g le_rfl]
  exact congrArg Subtype.val g.t_last

/-- At a later decision time, the cell `j` has been completed. -/
lemma cellTime_time_of_lt {j k : ℕ} (hjk : j < k) :
    g.cellTime j (g.time k) = g.time (j + 1) - g.time j := by
  unfold TimeGrid.cellTime
  rw [min_eq_right (time_mono g hjk), max_eq_right (time_mono g j.le_succ)]

/-- At an earlier decision time, the cell `j` has not started. -/
lemma cellTime_time_of_le {j k : ℕ} (hkj : k ≤ j) : g.cellTime j (g.time k) = 0 := by
  unfold TimeGrid.cellTime
  rw [max_eq_left ((min_le_left _ _).trans (time_mono g hkj)), sub_self]

/-- If the first `k` cells are balanced, each arm has received `t_k/2` at the decision time
`t_k`. -/
lemma allocFrom_time_of_balanced (π : DiscretePolicy (Fin 2)) (hg : π.grid = g) (q : ℕ → Fin 2 → ℝ)
    {n k : ℕ} (hk : k ≤ n) (hq : ∀ j < k, q j = fun _ ↦ 1 / 2) (a : Fin 2) :
    π.allocFrom q n (g.time k) a = g.time k / 2 := by
  subst hg
  simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_eq_zero (s := Finset.Ico k n)
    fun j hj ↦ by rw [cellTime_time_of_le _ (Finset.mem_Ico.1 hj).1, zero_mul], add_zero]
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [cellTime_time_of_lt _ (Finset.mem_range.1 hj), hq j (Finset.mem_range.1 hj)],
    ← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ π.grid.time j), time_zero]
  ring

end Grid

section Run

variable (b : ℝ) (g : TimeGrid) (L : ℕ)

lemma two_mul_toNNReal_div_four (x : ℝ) :
    2 * Real.toNNReal (x / 4) = Real.toNNReal (x / 2) := by
  rw [show x / 2 = 2 * (x / 4) by ring, Real.toNNReal_mul (by norm_num), Real.toNNReal_ofNat]

/-- **The run of the batched test.** The proportions of `tcOnGrid b g L` (`1 ≤ L ≤ m`) are those
of the batched test run on the balanced statistic `Ū` at the clocks `t_{k ∧ L}/4`: while the
test goes on both arms are pulled at equal rates, so the statistic read at the batch end `t_k` is
`Ū(t_k/4)`, and the test reads no statistic after the batch end `L`. -/
lemma propsUpTo_tcOnGrid (hL1 : 1 ≤ L) (hLm : L ≤ g.m) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) :
    ∀ i ≤ g.m, ∀ j < i, (tcOnGrid b g L).propsUpTo u y i j =
      tcVec (tcState b L (fun k ↦ balancedStat (Real.toNNReal (g.time (min k L) / 4)) y) j) := by
  set z : ℕ → ℝ := fun k ↦ balancedStat (Real.toNNReal (g.time (min k L) / 4)) y with hz
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hi j hj
    simp only [DiscretePolicy.propsUpTo]
    by_cases hji : j = i
    · subst hji
      have hjm : j < (tcOnGrid b g L).grid.m := hi
      simp only [↓reduceIte, hjm, ↓reduceDIte]
      change tcVec (tcState b L (tcGridStat g _) j) = _
      congr 1
      refine (tcState_congr_of_zero j fun k hk h0 ↦ ?_).symm
      have hkL : k < L := by
        by_contra hk'
        exact tcState_ne_zero hL1 z (not_lt.1 hk') h0
      have hbal : ∀ j' < k + 1, (tcOnGrid b g L).propsUpTo u y j j' = fun _ ↦ 1 / 2 := by
        intro j' hj'
        rw [ih (by omega) j' (by omega)]
        have : tcState b L z j' = 0 := by
          by_contra hne
          exact (tcState_ne_zero_of_le (by omega : j' ≤ k) hne) h0
        rw [this]
        simp [tcVec]
      have halloc := allocFrom_time_of_balanced g (tcOnGrid b g L) rfl _ (n := j) (by omega) hbal
      have hx : ∀ a, ((tcOnGrid b g L).obsFrom y ((tcOnGrid b g L).propsUpTo u y j) j)
          (g.t ⟨k + 1, by omega⟩) a = y a (Real.toNNReal (g.time (k + 1) / 2)) := by
        intro a
        change y a (Real.toNNReal ((tcOnGrid b g L).allocFrom _ j (g.t ⟨k + 1, _⟩ : ℝ) a)) = _
        rw [← time_eq g (by omega), halloc a]
      simp only [tcGridStat, show k + 1 ≤ g.m by omega, ↓reduceDIte]
      rw [hx 0, hx 1]
      simp only [hz, balancedStat, min_eq_left (show k + 1 ≤ L by omega),
        two_mul_toNNReal_div_four]
    · simp only [hji, ↓reduceIte]
      exact ih (by omega) j (by omega)

/-- The allocation of `tcOnGrid b g L` at the horizon: `τ(1) = ∑_j (t_{j+1} - t_j) p_j`. -/
lemma alloc_one_tcOnGrid (hL1 : 1 ≤ L) (hLm : L ≤ g.m) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ))
    (a : Fin 2) :
    (tcOnGrid b g L).alloc u y 1 a = ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) *
      tcVec (tcState b L (fun k ↦ balancedStat (Real.toNNReal (g.time (min k L) / 4)) y) j) a := by
  change (tcOnGrid b g L).allocFrom ((tcOnGrid b g L).props u y) g.m ((1 : I) : ℝ) a = _
  rw [Set.Icc.coe_one, ← time_m g]
  simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  change g.cellTime j (g.time g.m) * (tcOnGrid b g L).propsUpTo u y g.m j a = _
  rw [cellTime_time_of_lt g hj', propsUpTo_tcOnGrid b g L hL1 hLm u y g.m le_rfl j hj']

/-- The loss of `tcOnGrid b g L` at `h = (m + v, m - v)`, `v ≥ 0`: `2v` times the time on the worse
arm `1`. -/
lemma loss_run_tcOnGrid (hL1 : 1 ≤ L) (hLm : L ≤ g.m) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {v : ℝ}
    (hv : 0 ≤ v) (m : ℝ) :
    LimitGame.loss (Fin 2) ![m + v, m - v] ((tcOnGrid b g L).run u y) =
      2 * v * ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) *
        tcVec (tcState b L (fun k ↦ balancedStat (Real.toNNReal (g.time (min k L) / 4)) y) j)
          1 := by
  simp only [LimitGame.loss, DiscretePolicy.run, iSup_fin_two, Fin.sum_univ_two,
    max_eq_left (show m - v ≤ m + v by linarith), Matrix.cons_val_zero, Matrix.cons_val_one,
    alloc_one_tcOnGrid b g L hL1 hLm]
  ring

/-- The time on the worse arm, `Φ(z) = ∑_j (t_{j+1} - t_j) tcVec(state_j)_2`, is measurable. -/
lemma measurable_tcWorseTime :
    Measurable fun z : ℕ → ℝ ↦ ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) *
      tcVec (tcState b L z j) 1 :=
  Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    ((measurable_pi_apply 1).comp (measurable_tcVec.comp (measurable_tcState b L j)))

/-- The time on the worse arm lies in `[0, 1]`. -/
lemma abs_tcWorseTime_le (z : ℕ → ℝ) :
    |∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) * tcVec (tcState b L z j) 1| ≤ 1 := by
  have hd : ∀ j, 0 ≤ g.time (j + 1) - g.time j := fun j ↦ sub_nonneg.2 (time_mono g j.le_succ)
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (tcVec_one_nonneg _))]
  calc ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) * tcVec (tcState b L z j) 1
      ≤ ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hd j) (tcVec_one_le _)
    _ = 1 := by rw [Finset.sum_range_sub (fun j ↦ g.time j), time_m, time_zero, sub_zero]

end Run

section Law

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A mean of a measurable function of the values of a Brownian motion at countably many clocks
depends only on its law (Tau Ceti's Wiener measure, `IsPreBrownianReal.map_eq_wienerMeasure`). -/
lemma integral_eval_eq_of_isPreBrownianReal {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB' : IsPreBrownianReal B' P') (hBm' : ∀ t, Measurable (B' t))
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) {Ψ : (ℕ → ℝ) → ℝ} (hΨ : Measurable Ψ)
    (c : ℕ → ℝ≥0) :
    ∫ ω, Ψ (fun k ↦ B (c k) ω) ∂P = ∫ ω, Ψ (fun k ↦ B' (c k) ω) ∂P' := by
  have hm : Measurable fun ω ↦ (⟨fun t ↦ B t ω, hBc ω⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 hBm
  have hm' : Measurable fun ω ↦ (⟨fun t ↦ B' t ω, hBc' ω⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 hBm'
  have hΨc : Measurable fun f : C(ℝ≥0, ℝ) ↦ Ψ fun k ↦ f (c k) :=
    hΨ.comp (Measurable.of_eval fun k ↦ ContinuousMap.measurable_eval (c k))
  have h1 := integral_map (μ := P) hm.aemeasurable hΨc.aestronglyMeasurable
  have h2 := integral_map (μ := P') hm'.aemeasurable hΨc.aestronglyMeasurable
  rw [IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B t ω, hBc ω⟩) hB] at h1
  rw [IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B' t ω, hBc' ω⟩) hB'] at h2
  exact h1.symm.trans h2

/-- **Girsanov at the clock `S`** for a function of the values of `U_s = μs + B_s` at clocks
`c_k ≤ S`: its mean is the mean of the same function of `B` under `P` tilted by `μ B_S`. -/
lemma integral_drift_eq_tilted (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {S : ℝ≥0} {Φ : (ℕ → ℝ) → ℝ} (hΦm : Measurable Φ)
    {c : ℕ → ℝ≥0} (hc : ∀ k, c k ≤ S) (μ : ℝ) :
    ∫ ω, Φ (fun k ↦ μ * c k + B (c k) ω) ∂P =
      ∫ ω, Φ (fun k ↦ B (c k) ω) ∂(P.tilted fun ω ↦ μ * B S ω) := by
  have hF := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  have hW := (hF.sub_mul_min_tilted_mul_eval μ S).toIsPreBrownianReal
  calc ∫ ω, Φ (fun k ↦ μ * c k + B (c k) ω) ∂P
      = ∫ ω, Φ (fun k ↦ μ * c k + (B (c k) ω - μ * ((min (c k) S : ℝ≥0) : ℝ)))
          ∂(P.tilted fun ω ↦ μ * B S ω) :=
        integral_eval_eq_of_isPreBrownianReal (Ψ := fun z ↦ Φ fun k ↦ μ * c k + z k) hB hBm hBc
          hW (fun t ↦ (hBm t).sub measurable_const) (fun ω ↦ by have := hBc ω; fun_prop)
          (hΦm.comp (Measurable.of_eval fun k ↦ measurable_const.add (measurable_pi_apply k)))
          c
    _ = ∫ ω, Φ (fun k ↦ B (c k) ω) ∂(P.tilted fun ω ↦ μ * B S ω) := by
        congr 1
        funext ω
        congr 1
        funext k
        rw [min_eq_left (hc k)]
        ring

/-- **The Lipschitz bound.** For a measurable `Φ` with `|Φ| ≤ 1` and clocks `c_k ≤ S`, the map
`v ↦ 2v E[Φ(2vc + B_c)]` has a derivative of absolute value at most `2 + 4v√S` at every `v ≥ 0`:
by `integral_drift_eq_tilted` it is `2v G(2v)` with `G(θ)` the mean of `Φ(B_c)` under `P` tilted by
`θ B_S`, and `|G| ≤ 1`, `|G'| ≤ √S` (`hasDerivAt_integral_tilted`, `abs_integral_mul_sub_le`). -/
lemma hasDerivAt_two_mul_integral_drift [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {S : ℝ≥0}
    (hS : 0 < S) {Φ : (ℕ → ℝ) → ℝ} (hΦm : Measurable Φ) (hΦ : ∀ z, |Φ z| ≤ 1)
    {c : ℕ → ℝ≥0} (hc : ∀ k, c k ≤ S) {v : ℝ} (hv : 0 ≤ v) :
    ∃ r' : ℝ, HasDerivAt (fun v ↦ 2 * v * ∫ ω, Φ (fun k ↦ 2 * v * c k + B (c k) ω) ∂P) r' v ∧
      |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  set F : Ω → ℝ := fun ω ↦ Φ fun k ↦ B (c k) ω with hFdef
  have hFm : Measurable F := hΦm.comp (Measurable.of_eval fun k ↦ hBm (c k))
  have hF : ∀ ω, |F ω| ≤ 1 := fun ω ↦ hΦ _
  set G : ℝ → ℝ := fun θ ↦ ∫ ω, F ω ∂(P.tilted fun ω ↦ θ * B S ω) with hGdef
  set G' : ℝ → ℝ := fun θ ↦ ∫ ω, F ω * (B S ω - θ * S) ∂(P.tilted fun ω ↦ θ * B S ω)
    with hG'def
  have hfun : (fun v ↦ 2 * v * ∫ ω, Φ (fun k ↦ 2 * v * c k + B (c k) ω) ∂P) =
      fun v' ↦ 2 * v' * G (2 * v') :=
    funext fun v' ↦ by rw [integral_drift_eq_tilted hB hBm hBc hΦm hc (2 * v')]
  have hGd : HasDerivAt G (G' (2 * v)) (2 * v) :=
    hasDerivAt_integral_tilted hB hBm S hFm hF (2 * v)
  have hGb : |G (2 * v)| ≤ 1 := by
    have := isProbabilityMeasure_tilted (hB.integrable_exp_mul_eval (2 * v) S)
    have h := norm_integral_le_of_norm_le_const (μ := P.tilted fun ω ↦ 2 * v * B S ω)
      (f := F) (C := 1) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hF ω)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  have hG'b : |G' (2 * v)| ≤ Real.sqrt S := by
    simpa using abs_integral_mul_sub_le hB hBm hS hF (2 * v)
  have hd : HasDerivAt (fun v' ↦ 2 * v' * G (2 * v')) (2 * G (2 * v) + 2 * v * (G' (2 * v) * 2))
      v := by
    have h2 : HasDerivAt (fun v' : ℝ ↦ 2 * v') 2 v := by
      simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
    exact h2.mul (hGd.comp v h2)
  refine ⟨2 * G (2 * v) + 2 * v * (G' (2 * v) * 2), hfun ▸ hd, ?_⟩
  calc |2 * G (2 * v) + 2 * v * (G' (2 * v) * 2)|
      ≤ |2 * G (2 * v)| + |2 * v * (G' (2 * v) * 2)| := abs_add_le _ _
    _ = 2 * |G (2 * v)| + 4 * v * |G' (2 * v)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hv]
        ring
    _ ≤ 2 * 1 + 4 * v * Real.sqrt S := by gcongr
    _ = 2 + 4 * v * Real.sqrt S := by ring

end Law

section StrongModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- **The risk of the batched test** `tcOnGrid b g L` (`1 ≤ L ≤ m`) at `h = (m + v, m - v)`,
`v ≥ 0`, on a strong model: `2v E[Φ(z)]`, where `Φ(z)` is the time on the worse arm and
`z_k = 2v c_k + B_{c_k}` is the balanced statistic at the clock `c_k = t_{k ∧ L}/4`, with the
Brownian motion `B_s = (W_1(2s) - W_2(2s))/2`. -/
lemma risk_tcOnGrid_eq (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (b : ℝ) (g : TimeGrid)
    {L : ℕ} (hL1 : 1 ≤ L) (hLm : L ≤ g.m) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    ((tcOnGrid b g L).risk P U Y ![m + v, m - v]).toReal = 2 * v * ∫ ω,
      ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) * tcVec (tcState b L
        (fun k ↦ 2 * v * (Real.toNNReal (g.time (min k L) / 4) : ℝ) +
          (Y ω 0 (2 * Real.toNNReal (g.time (min k L) / 4)) -
            Y ω 1 (2 * Real.toNNReal (g.time (min k L) / 4))) / 2) j) 1 ∂P := by
  have := hP.isProbabilityMeasure
  set Φ : (ℕ → ℝ) → ℝ := fun z ↦ ∑ j ∈ Finset.range g.m, (g.time (j + 1) - g.time j) *
    tcVec (tcState b L z j) 1 with hΦdef
  set Z : Ω → ℕ → ℝ := fun ω k ↦ 2 * v * (Real.toNNReal (g.time (min k L) / 4) : ℝ) +
    (Y ω 0 (2 * Real.toNNReal (g.time (min k L) / 4)) -
      Y ω 1 (2 * Real.toNNReal (g.time (min k L) / 4))) / 2 with hZdef
  have hpt : ∀ ω, LimitGame.loss (Fin 2) ![m + v, m - v]
      ((tcOnGrid b g L).run (U ω) (LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω))) =
      2 * v * Φ (Z ω) := by
    intro ω
    rw [loss_run_tcOnGrid b g L hL1 hLm _ _ hv m]
    have hz : (fun k ↦ balancedStat (Real.toNNReal (g.time (min k L) / 4))
        (LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω))) = Z ω := by
      funext k
      rw [balancedStat_drift]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hZdef]
      ring
    rw [hz]
  have hZm : Measurable Z := Measurable.of_eval fun k ↦ measurable_const.add
    (((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2)
  have hm : Measurable fun ω ↦ 2 * v * Φ (Z ω) :=
    measurable_const.mul ((measurable_tcWorseTime b g L).comp hZm)
  have hnn : ∀ ω, 0 ≤ 2 * v * Φ (Z ω) := fun ω ↦ mul_nonneg (by linarith)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.2 (time_mono g j.le_succ))
      (tcVec_one_nonneg _))
  rw [DiscretePolicy.risk]
  simp_rw [hpt]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable,
    integral_const_mul]

end StrongModel

/-- [INC-P001, Lemma `lem:K2-lip`, second claim] Let `b > 0` and `S ∈ (0, 1/4]`. For every batch
length `δ = 1/N`, the risk `v ↦ r(TC_δ(b, S), h)` of the batched test of version 4 (grid
`{j/N} ∪ {4S}`) at the instance `h = (m + v, m - v)` has, at every `v ≥ 0`, a derivative within
`[0, ∞)` of absolute value at most `2 + 4v√S`.

The risk is `2v E[Φ(z)]` with `z_k = 2v c_k + B_{c_k}` at the clocks `c_k = t_{k ∧ L}/4 ≤ S` of the
batch ends of the test and `Φ ∈ [0, 1]` the time on the worse arm (`risk_tcOnGrid_eq`); then the
change of measure at the clock `S` (`hasDerivAt_two_mul_integral_drift`). The derivative exists
at every real `v`. The hypothesis `b > 0` is not used (`nolint unusedArguments`: the signature is
fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem twoArm_tc_lipschitz_batched_v2
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (_hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (N : ℕ) (hN : 0 < N) (m : ℝ) :
    ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ,
      HasDerivWithinAt (fun v ↦
          ((Incognita.StochasticBandits.TwoArm.tcBatchedEnd b S N hN).risk P U Y
            ![m + v, m - v]).toReal) r' (Set.Ici 0) v ∧
        |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  intro v hv
  have := hP.isProbabilityMeasure
  obtain ⟨hi, ht⟩ := tcGrid_t_tcEndIndex S N hN
  set g := tcGrid S N hN with hg
  set L := tcEndIndex S N with hL
  have hLm : L ≤ g.m := by omega
  have htL : g.time L = 4 * S := by
    rw [time_eq g hLm, ← coe_tcEndTime S hS']
    exact congrArg Subtype.val ht
  have hL1 : 1 ≤ L := by
    by_contra h0
    have h0' : g.time L = 0 := by rw [show L = 0 by omega, time_zero]
    have : (0 : ℝ) < S := hS
    linarith
  have hc : ∀ k, Real.toNNReal (g.time (min k L) / 4) ≤ S := fun k ↦ by
    rw [Real.toNNReal_le_iff_le_coe]
    have := time_mono g (min_le_right k L)
    linarith
  obtain ⟨r', hd, hr'⟩ := hasDerivAt_two_mul_integral_drift (P := P)
    (B := fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) (isPreBrownianReal_balanced hP)
    (fun t ↦ ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2)
    (fun ω ↦ by fun_prop) hS (measurable_tcWorseTime b g L) (abs_tcWorseTime_le b g L) hc hv
  exact ⟨r', hd.hasDerivWithinAt.congr_of_mem
    (fun x hx ↦ risk_tcOnGrid_eq hP b g hL1 hLm hx m) hv, hr'⟩

/-- [INC-P001, Lemma `lem:K2-lip`, second claim, version 3] Let `b > 0` and `S ∈ (0, 1/4]`. For
every batch length `δ = 1/N` with `4SN ∈ ℕ`, the risk `v ↦ r(TC_δ(b, S), h)` of the batched test
`tcBatched` at `h = (m + v, m - v)` has, at every `v ≥ 0`, a derivative within `[0, ∞)` of absolute
value at most `2 + 4v√S`: when `4SN ∈ ℕ` the policy is that of version 4
(`tcBatchedEnd_eq_tcBatched`), so this is `twoArm_tc_lipschitz_batched_v2`. -/
theorem twoArm_tc_lipschitz_batched
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (N : ℕ) (hN : 0 < N) (hNS : ∃ L : ℕ, (L : ℝ) = 4 * S * N) (m : ℝ) :
    ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ,
      HasDerivWithinAt (fun v ↦
          ((Incognita.StochasticBandits.TwoArm.tcBatched b S N hN).risk P U Y
            ![m + v, m - v]).toReal) r' (Set.Ici 0) v ∧
        |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  obtain ⟨L, hL⟩ := hNS
  rw [← tcBatchedEnd_eq_tcBatched b hS' hN hL]
  exact twoArm_tc_lipschitz_batched_v2 P U Y hP b hb S hS hS' N hN m

end Incognita.P001
