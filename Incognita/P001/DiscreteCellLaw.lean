/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Independence.Freezing
public import Incognita.P001.TwoArmLipschitzBatched
public import Incognita.P001.TwoArmReductionFixed
public import Incognita.StochasticBandits.LimitGameStrongChecks
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Independence.Map

/-! # P001, `lem:g-disc`(a): the arms restarted at the decision times

The proof of the frozen statement `Incognita.Statements.P001.discrete_cell_law`, following the
paper's Step 1 of the proof of `lem:g-disc`.

* At a fixed time `a ∈ ℝ≥0^α`, the arms `Y_k + h_k ·` of a strong model restarted at `a_k` are
  independent of the arms stopped at `a_k`, and have the law of the arms (`indepFun_stop_restart`,
  `map_restart_drift`): the paths form a Gaussian process, and the two families are uncorrelated.
* At the random time `τ(t_i)`, read from `(U, X|_{[0,t_i]})`, by induction on `i`
  (`indepFun_restart_alloc`): the time of the next cell is read from the data of the previous one,
  so the freezing lemma `ProbabilityTheory.indepFun_freeze` applies.
* The cell path is the restarted arms read at the own times `s b_{ik}`
  (`cellPath_obs_eq`), whose law is that of `scaledDriftPath` by Brownian scaling
  (`map_scaledPath_drift`); with `ProbabilityTheory.integral_comp_of_indepFun`, this is the
  defining identity of the conditional law of the cell path.

## Main statements

* `Incognita.P001.discrete_cell_law` [INC-P001, Lemma `lem:g-disc`(a)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Markov

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [Fintype α] in
/-- The arms restarted at the times `a_k` are a jointly Borel function of the times and the arms. -/
lemma measurable_restartPaths :
    Measurable fun p : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦ fun k ↦ restartPath (p.1 k) (p.2 k) := by
  refine Measurable.of_eval fun k ↦ ?_
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := continuous_eval.measurable
  have hk : Measurable fun p : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦ p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have ha : Measurable fun p : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦ p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  exact (hev.comp (hk.prodMk (ha.add measurable_const))).sub (hev.comp (hk.prodMk ha))

omit [Fintype α] in
/-- The arms stopped at the times `a_k` are a jointly Borel function of the times and the arms. -/
lemma measurable_stopPaths :
    Measurable fun p : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦
      fun k ↦ (⟨fun s ↦ p.2 k (min s (p.1 k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) := by
  refine Measurable.of_eval fun k ↦ ?_
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := continuous_eval.measurable
  have hm : Measurable fun p : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦ min s (p.1 k) :=
    measurable_const.min ((measurable_pi_apply k).comp measurable_fst)
  exact hev.comp (((measurable_pi_apply k).comp measurable_snd).prodMk hm)

omit [Fintype α] in
/-- A family of paths `ω ↦ (F ω k)_k` is measurable, for any σ-algebra on `Ω`, as soon as each
value `F ω k s` is. -/
lemma measurable_pi_continuousMap_of_eval {Ω' : Type*} {m : MeasurableSpace Ω'}
    {F : Ω' → α → C(ℝ≥0, ℝ)} (hF : ∀ k s, Measurable fun ω ↦ F ω k s) : Measurable F :=
  measurable_pi_iff.2 fun k ↦ ContinuousMap.measurable_iff_eval.2 fun s ↦ hF k s

omit [Fintype α] in
/-- **Markov property at a fixed time**, independence: on a strong model, the arms with drifts
`h`, restarted at the times `a_k`, are independent of the arms stopped at `a_k`. The paths form a
Gaussian process, and `Cov(Y_k(a_k + t) - Y_k(a_k), Y_l(s ∧ a_l)) = 0`. -/
lemma indepFun_stop_restart (hP : IsStrongModel α P U Y) (h : α → ℝ) (a : α → ℝ≥0) :
    IndepFun (fun ω k ↦ (⟨fun s ↦ drift α h (Y ω) k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
      (fun ω k ↦ restartPath (a k) (drift α h (Y ω) k)) P := by
  have := hP.isProbabilityMeasure
  classical
  -- the two families as processes indexed by `α × ℝ≥0`
  set X : α × ℝ≥0 → Ω → ℝ := fun p ω ↦ Y ω p.1 (a p.1 + p.2) - Y ω p.1 (a p.1)
  set Z : α × ℝ≥0 → Ω → ℝ := fun p ω ↦ Y ω p.1 (min p.2 (a p.1))
  have hY : ∀ k t, Measurable fun ω ↦ Y ω k t := fun k t ↦
    (continuous_eval_const t).measurable.comp ((measurable_pi_apply k).comp hP.measurable_Y)
  have hXZ : IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ Z p ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · refine (isGaussianProcess_paths hP).of_isGaussianProcess ?_
      rintro (p | p)
      · exact ⟨{(p.1, a p.1 + p.2), (p.1, a p.1)},
          { toFun x := x ⟨(p.1, a p.1 + p.2), by simp⟩ - x ⟨(p.1, a p.1), by simp⟩
            map_add' x y := by simp only [Pi.add_apply]; abel
            map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
          fun ω ↦ by simp [X, Finset.restrict_def]⟩
      · exact ⟨{(p.1, min p.2 (a p.1))},
          { toFun x := x ⟨(p.1, min p.2 (a p.1)), by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp },
          fun ω ↦ by simp [Z, Finset.restrict_def]⟩
    · exact fun p ↦ ((hY _ _).sub (hY _ _)).aemeasurable
    · exact fun p ↦ (hY _ _).aemeasurable
    · rintro ⟨k, t⟩ ⟨l, s⟩
      simp only [X, Z]
      rw [covariance_fun_sub_left (memLp_paths hP _ _) (memLp_paths hP _ _) (memLp_paths hP _ _)]
      by_cases hkl : k = l
      · subst hkl
        rw [covariance_paths_self hP, covariance_paths_self hP]
        simp only [NNReal.coe_add, NNReal.coe_min]
        have h1 : min (s : ℝ) (a k) ≤ (a k : ℝ) + t :=
          (min_le_right _ _).trans (le_add_of_nonneg_right t.property)
        have h2 : min (s : ℝ) (a k) ≤ (a k : ℝ) := min_le_right _ _
        rw [min_eq_right h1, min_eq_right h2, sub_self]
      · rw [covariance_paths_of_ne hP hkl, covariance_paths_of_ne hP hkl, sub_self]
  rw [IndepFun_iff_Indep] at hXZ ⊢
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hXZ.symm ?_) ?_
  · rw [← measurable_iff_comap_le]
    refine measurable_pi_continuousMap_of_eval fun k s ↦ ?_
    have : Measurable[MeasurableSpace.comap (fun ω p ↦ Z p ω) MeasurableSpace.pi]
        fun ω ↦ Z (k, s) ω :=
      (measurable_pi_apply (k, s)).comp (comap_measurable (fun ω p ↦ Z p ω))
    simpa [drift, Z] using this.const_add (h k * (min s (a k) : ℝ))
  · rw [← measurable_iff_comap_le]
    refine measurable_pi_continuousMap_of_eval fun k s ↦ ?_
    have : Measurable[MeasurableSpace.comap (fun ω p ↦ X p ω) MeasurableSpace.pi]
        fun ω ↦ X (k, s) ω :=
      (measurable_pi_apply (k, s)).comp (comap_measurable (fun ω p ↦ X p ω))
    convert this.const_add (h k * (s : ℝ)) using 2 with ω
    simp only [restartPath, drift, ContinuousMap.coe_mk, X, NNReal.coe_add]
    ring

/-- The arm with drift `c` of a path, as a continuous map of the path. -/
lemma measurable_drift_one (c : ℝ) :
    Measurable fun y : C(ℝ≥0, ℝ) ↦ (⟨fun s ↦ c * s + y s, by fun_prop⟩ : C(ℝ≥0, ℝ)) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun s ↦ measurable_const.add (continuous_eval_const s).measurable

omit [Fintype α] in
/-- **Markov property at a fixed time**, law: on a strong model, the arms with drifts `h`
restarted at the times `a_k` have the law of the arms with drifts `h`. Each restarted Brownian
motion is a Brownian motion (Mathlib's `IsPreBrownianReal.shift`), and the arms stay
independent. -/
lemma map_restart_drift [Finite α] (hP : IsStrongModel α P U Y) (h : α → ℝ) (a : α → ℝ≥0) :
    P.map (fun ω k ↦ restartPath (a k) (drift α h (Y ω) k)) =
      P.map fun ω ↦ drift α h (Y ω) := by
  have := Fintype.ofFinite α
  have := hP.isProbabilityMeasure
  set D : α → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun k y ↦ ⟨fun s ↦ h k * s + y s, by fun_prop⟩
  have hD : ∀ k, Measurable (D k) := fun k ↦ measurable_drift_one (h k)
  have hR : ∀ k, Measurable fun y : C(ℝ≥0, ℝ) ↦ restartPath (a k) y := by
    intro k
    rw [ContinuousMap.measurable_iff_eval]
    exact fun s ↦ ((continuous_eval_const _).measurable).sub (continuous_eval_const _).measurable
  have hYk : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hP.measurable_Y
  have e1 : ∀ ω k, restartPath (a k) (drift α h (Y ω) k) = D k (restartPath (a k) (Y ω k)) := by
    intro ω k
    ext s
    simp only [restartPath, drift, D, ContinuousMap.coe_mk, NNReal.coe_add]
    ring
  have e1' : (fun ω k ↦ restartPath (a k) (drift α h (Y ω) k)) =
      fun ω k ↦ D k (restartPath (a k) (Y ω k)) := funext fun ω ↦ funext fun k ↦ e1 ω k
  have e2' : (fun ω ↦ drift α h (Y ω)) = fun ω k ↦ D k (Y ω k) := rfl
  rw [e1', e2']
  have h1 := hP.iIndep.comp (fun k y ↦ D k (restartPath (a k) y)) fun k ↦ (hD k).comp (hR k)
  have h2 := hP.iIndep.comp D hD
  have h1' := (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω ↦ D k (restartPath (a k) (Y ω k)))
    fun k ↦ ((hD k).comp ((hR k).comp (hYk k))).aemeasurable).1 h1
  have h2' := (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω ↦ D k (Y ω k))
    fun k ↦ ((hD k).comp (hYk k)).aemeasurable).1 h2
  rw [h1', h2']
  congr 1
  ext1 k
  have hw : P.map (fun ω ↦ restartPath (a k) (Y ω k)) = P.map fun ω ↦ Y ω k := by
    rw [((hP.brownian k).shift (a k)).map_eq_wienerMeasure, (hP.brownian k).map_eq_wienerMeasure]
  have m1 := Measure.map_map (μ := P) (hD k) ((hR k).comp (hYk k))
  have m2 := Measure.map_map (μ := P) (hD k) (hYk k)
  simp only [Function.comp_def] at m1 m2
  rw [← m1, ← m2, hw]

omit [Fintype α] in
/-- The arms with drifts `h` of a strong model are measurable. -/
lemma measurable_drift (hP : IsStrongModel α P U Y) (h : α → ℝ) :
    Measurable fun ω ↦ drift α h (Y ω) :=
  measurable_pi_continuousMap_of_eval fun k s ↦ measurable_const.add
    ((continuous_eval_const s).measurable.comp ((measurable_pi_apply k).comp hP.measurable_Y))

omit [Fintype α] in
/-- **Markov property at a fixed time**, on the law `μ` of the arms with drifts `h`: under `μ`, the
paths stopped at the times `a_k` are independent of the paths restarted at `a_k`, which have the
law `μ`. -/
lemma fixedTime_markov [Finite α] (hP : IsStrongModel α P U Y) (h : α → ℝ) (a : α → ℝ≥0) :
    IndepFun (fun w : α → C(ℝ≥0, ℝ) ↦
        fun k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
      (fun w : α → C(ℝ≥0, ℝ) ↦ fun k ↦ restartPath (a k) (w k))
      (P.map fun ω ↦ drift α h (Y ω)) ∧
    (P.map fun ω ↦ drift α h (Y ω)).map (fun w : α → C(ℝ≥0, ℝ) ↦
        fun k ↦ restartPath (a k) (w k)) = P.map fun ω ↦ drift α h (Y ω) := by
  have := Fintype.ofFinite α
  have hZ := measurable_drift hP h
  have hst : Measurable fun w : α → C(ℝ≥0, ℝ) ↦
      fun k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
    measurable_stopPaths.comp (measurable_const.prodMk measurable_id)
  have hre : Measurable fun w : α → C(ℝ≥0, ℝ) ↦ fun k ↦ restartPath (a k) (w k) :=
    measurable_restartPaths.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_⟩
  · rw [indepFun_map_iff_comp hZ.aemeasurable hst.aemeasurable hre.aemeasurable]
    exact indepFun_stop_restart hP h a
  · rw [Measure.map_map hre hZ]
    exact map_restart_drift hP h a

end Markov

section Paths

/-! ### The allocation and the observed path of a discrete policy -/

lemma grid_time_castSucc (g : TimeGrid) (i : Fin g.m) : (g.t i.castSucc : ℝ) = g.time i := by
  simp only [TimeGrid.time]
  congr 2
  ext
  simp

lemma grid_time_succ (g : TimeGrid) (i : Fin g.m) : (g.t i.succ : ℝ) = g.time (i + 1) := by
  simp only [TimeGrid.time]
  congr 2
  ext
  simp

lemma cellTime_of_le (g : TimeGrid) {j : ℕ} {r : ℝ} (hr : r ≤ g.time j) : g.cellTime j r = 0 := by
  simp [TimeGrid.cellTime, max_eq_left ((min_le_left _ _).trans hr)]

lemma cellTime_of_ge (g : TimeGrid) {j : ℕ} {r : ℝ} (hr : g.time (j + 1) ≤ r) :
    g.cellTime j r = g.time (j + 1) - g.time j := by
  simp [TimeGrid.cellTime, min_eq_right hr, max_eq_right (time_mono g (Nat.le_succ j))]

lemma cellTime_of_mem (g : TimeGrid) {j : ℕ} {r : ℝ} (h1 : g.time j ≤ r) (h2 : r ≤ g.time (j + 1)) :
    g.cellTime j r = r - g.time j := by
  simp [TimeGrid.cellTime, min_eq_left h2, max_eq_right h1]

lemma cellTime_nonneg (g : TimeGrid) (j : ℕ) (r : ℝ) : 0 ≤ g.cellTime j r :=
  sub_nonneg.2 (le_max_left _ _)

lemma cellTime_le (g : TimeGrid) (j : ℕ) (r : ℝ) :
    g.cellTime j r ≤ g.time (j + 1) - g.time j :=
  sub_le_sub_right (max_le (time_mono g (Nat.le_succ j)) (min_le_right _ _)) _

variable {α : Type*} [Fintype α] (π : DiscretePolicy α)

lemma allocFrom_succ (q : ℕ → α → ℝ) (n : ℕ) (s : ℝ) :
    π.allocFrom q (n + 1) s = π.allocFrom q n s + π.grid.cellTime n s • q n := by
  simp [DiscretePolicy.allocFrom, Finset.sum_range_succ]

/-- Before `t_n`, the cells from `n` on have not started. -/
lemma allocFrom_of_le (q : ℕ → α → ℝ) {n N : ℕ} (hnN : n ≤ N) {r : ℝ} (hr : r ≤ π.grid.time n) :
    π.allocFrom q N r = π.allocFrom q n r := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [allocFrom_succ, ih, cellTime_of_le _ (hr.trans (time_mono _ hN)), zero_smul,
      add_zero]

/-- After `t_n`, the first `n` cells are complete. -/
lemma allocFrom_of_ge (q : ℕ → α → ℝ) {n : ℕ} {r : ℝ} (hr : π.grid.time n ≤ r) :
    π.allocFrom q n r = π.allocFrom q n (π.grid.time n) := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : π.grid.time (j + 1) ≤ π.grid.time n :=
    time_mono _ (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
  rw [cellTime_of_ge _ (hj'.trans hr), cellTime_of_ge _ hj']

lemma allocFrom_congr {q q' : ℕ → α → ℝ} {n : ℕ} (h : ∀ j < n, q j = q' j) (s : ℝ) :
    π.allocFrom q n s = π.allocFrom q' n s :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

lemma obsFrom_congr (y : α → C(ℝ≥0, ℝ)) {q q' : ℕ → α → ℝ} {n : ℕ} (h : ∀ j < n, q j = q' j) :
    π.obsFrom y q n = π.obsFrom y q' n := by
  ext s k
  simp [DiscretePolicy.obsFrom, allocFrom_congr π h]

lemma propsUpTo_of_lt (u : ℝ) (y : α → C(ℝ≥0, ℝ)) {j n N : ℕ} (hj : j < n) (hnN : n ≤ N) :
    π.propsUpTo u y N j = π.propsUpTo u y n j := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih]
    simp [DiscretePolicy.propsUpTo, (hj.trans_le hN).ne]

/-- The proportion of the cell `n` is the rule applied to `U` and the path observed up to `t_n`. -/
lemma props_of_lt (u : ℝ) (y : α → C(ℝ≥0, ℝ)) {n : ℕ} (hn : n < π.grid.m) :
    π.props u y n = π.rule ⟨n, hn⟩ (u, π.obsFrom y (π.props u y) n) := by
  have h1 : π.props u y n = π.propsUpTo u y (n + 1) n :=
    propsUpTo_of_lt π u y (Nat.lt_succ_self n) (Nat.succ_le_of_lt hn)
  rw [h1]
  simp only [DiscretePolicy.propsUpTo, ↓reduceIte, hn, ↓reduceDIte]
  congr 2
  exact obsFrom_congr π y fun j hj ↦ (propsUpTo_of_lt π u y hj hn.le).symm

lemma props_nonneg (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (j : ℕ) (k : α) : 0 ≤ π.props u y j k := by
  suffices ∀ N, 0 ≤ π.propsUpTo u y N j k from this _
  intro N
  induction N with
  | zero => simp [DiscretePolicy.propsUpTo]
  | succ N ih =>
    simp only [DiscretePolicy.propsUpTo]
    split_ifs with h1 h2
    · exact (LMLExplore.mem_simplex_iff.1 (π.rule_mem _ _)).1 k
    · exact le_rfl
    · exact ih

lemma allocFrom_props_nonneg (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (n : ℕ) (s : ℝ) (k : α) :
    0 ≤ π.allocFrom (π.props u y) n s k := by
  simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (cellTime_nonneg _ _ _) (props_nonneg π u y j k)

/-- Restarting twice is restarting at the sum of the times. -/
lemma restartPath_restartPath (a b : ℝ≥0) (y : C(ℝ≥0, ℝ)) :
    restartPath b (restartPath a y) = restartPath (a + b) y := by
  ext s
  simp only [restartPath, ContinuousMap.coe_mk, add_assoc]
  ring

lemma continuous_cellTime (g : TimeGrid) (j : ℕ) : Continuous (g.cellTime j) := by
  unfold TimeGrid.cellTime
  fun_prop

end Paths

section Induction

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- The observed path after the cell `n`, from the path observed up to `t_n` and the arms restarted
at `τ(t_n)`: `X_k(s) = X_k(s ∧ t_n) + Y^{(n)}_k((s - t_n)^+ p_{nk})`. -/
lemma obsFrom_succ_eq (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (n : ℕ) (s : I) (k : α) :
    π.obsFrom y (π.props u y) (n + 1) s k =
      π.obsFrom y (π.props u y) n s k +
        restartPath (Real.toNNReal (π.allocFrom (π.props u y) n (π.grid.time n) k)) (y k)
          (Real.toNNReal (π.grid.cellTime n s * π.props u y n k)) := by
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk, restartPath, allocFrom_succ,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hp := props_nonneg π u y n k
  rcases le_total (s : ℝ) (π.grid.time n) with hs | hs
  · simp [cellTime_of_le _ hs]
  · rw [allocFrom_of_ge π _ hs, Real.toNNReal_add (allocFrom_props_nonneg π u y n _ k)
      (mul_nonneg (cellTime_nonneg _ _ _) hp)]
    ring

/-- **Markov property at the decision times** [INC-P001, Lemma `lem:g-disc`(a), Step 1]: under
`ℙ_h`, the arms restarted at the own times `τ_k(t_n)` are independent of `(U, X|_{[0, t_n]})` and
have the law of the arms; by induction on `n`, with the freezing lemma at each cell. -/
lemma indepFun_restart_alloc (hP : IsStrongModel α P U Y) (π : DiscretePolicy α) (h : α → ℝ) :
    ∀ n ≤ π.grid.m,
    IndepFun (fun ω ↦ (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) n))
      (fun ω k ↦ restartPath (Real.toNNReal (π.allocFrom (π.props (U ω) (drift α h (Y ω))) n
        (π.grid.time n) k)) (drift α h (Y ω) k)) P ∧
    P.map (fun ω k ↦ restartPath (Real.toNNReal (π.allocFrom (π.props (U ω) (drift α h (Y ω)))
        n (π.grid.time n) k)) (drift α h (Y ω) k)) = P.map fun ω ↦ drift α h (Y ω) := by
  have hPr := hP.isProbabilityMeasure
  have hD : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ drift α h y :=
    measurable_pi_continuousMap_of_eval fun k s ↦
      measurable_const.add ((continuous_eval_const s).measurable.comp (measurable_pi_apply k))
  set Z : Ω → α → C(ℝ≥0, ℝ) := fun ω ↦ drift α h (Y ω) with hZdef
  have hZ : Measurable Z := measurable_drift hP h
  have hq : Measurable fun ω ↦ π.props (U ω) (Z ω) :=
    (π.measurable_propsUpTo _).comp (hP.measurable_U.prodMk hZ)
  have hX : ∀ n, Measurable fun ω ↦ π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n :=
    fun n ↦ (π.measurable_obsFrom n).comp (hZ.prodMk hq)
  have ha : ∀ n, Measurable fun ω k ↦
      Real.toNNReal (π.allocFrom (π.props (U ω) (Z ω)) n (π.grid.time n) k) :=
    fun n ↦ Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
      ((π.measurable_allocFrom_apply n _ k).comp hq)
  have hR : ∀ n, Measurable fun ω k ↦ restartPath
      (Real.toNNReal (π.allocFrom (π.props (U ω) (Z ω)) n (π.grid.time n) k)) (Z ω k) :=
    fun n ↦ measurable_restartPaths.comp ((ha n).prodMk hZ)
  intro n hn
  induction n with
  | zero =>
    have h0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := by
      rw [ae_all_iff]
      intro k
      filter_upwards [(hP.brownian k).eval_zero_ae_eq_zero] with ω hω
      simpa using hω
    have hR0 : (fun ω k ↦ restartPath
        (Real.toNNReal (π.allocFrom (π.props (U ω) (Z ω)) 0 (π.grid.time 0) k)) (Z ω k)) =ᵐ[P]
        Z := by
      filter_upwards [h0] with ω hω
      ext k s
      simp [restartPath, DiscretePolicy.allocFrom, Z, drift, hω k]
    have hX0 : (fun ω ↦ (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) 0)) =ᵐ[P]
        fun ω ↦ (U ω, 0) := by
      filter_upwards [h0] with ω hω
      ext s k
      · rfl
      · simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, Z, drift, hω k]
    refine ⟨?_, Measure.map_congr hR0⟩
    exact (hP.indep.comp (measurable_id.prodMk measurable_const) hD).congr hX0.symm hR0.symm
  | succ n ih =>
    have hn' : n < π.grid.m := hn
    obtain ⟨hind, hlaw⟩ := ih hn'.le
    set Δ : ℝ := π.grid.time (n + 1) - π.grid.time n with hΔ
    have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (time_mono _ (Nat.le_succ n))
    -- the time given to the arms in the cell `n`, read from `(U, X|_{[0,t_n]})`
    set A : ℝ × C(I, α → ℝ) → α → ℝ≥0 := fun v k ↦ Real.toNNReal (Δ * π.rule ⟨n, hn'⟩ v k)
    have hA : Measurable A := Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
      (measurable_const.mul ((measurable_pi_apply k).comp (π.measurable_rule _)))
    -- the observed path after the cell `n`
    set F : ℝ × C(I, α → ℝ) → (α → C(ℝ≥0, ℝ)) → C(I, α → ℝ) := fun v w ↦
      ⟨fun s k ↦ v.2 s k + w k (Real.toNNReal (π.grid.cellTime n s * π.rule ⟨n, hn'⟩ v k)), by
        refine continuous_pi fun k ↦ ((continuous_apply k).comp v.2.continuous).add ?_
        exact (w k).continuous.comp (continuous_real_toNNReal.comp
          (((continuous_cellTime _ n).comp continuous_subtypeVal).mul continuous_const))⟩
    have hF : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ (p.1.1, F p.1 p.2) := by
      refine measurable_fst.fst.prodMk ?_
      rw [ContinuousMap.measurable_iff_eval]
      intro s
      refine Measurable.of_eval fun k ↦ ?_
      have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := continuous_eval.measurable
      have h1 : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ p.1.2 s k :=
        (measurable_pi_apply k).comp ((continuous_eval_const s).measurable.comp
          (measurable_snd.comp measurable_fst))
      have h2 : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          Real.toNNReal (π.grid.cellTime n s * π.rule ⟨n, hn'⟩ p.1 k) :=
        measurable_real_toNNReal.comp (measurable_const.mul
          ((measurable_pi_apply k).comp ((π.measurable_rule _).comp measurable_fst)))
      exact h1.add (hev.comp (((measurable_pi_apply k).comp measurable_snd).prodMk h2))
    have hV : Measurable fun ω ↦ (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n) :=
      hP.measurable_U.prodMk (hX n)
    have hfr := indepFun_freeze hV (hR n) hind hA
      (f := fun a w k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
      (g := fun a w k ↦ restartPath (a k) (w k)) measurable_stopPaths measurable_restartPaths
      (ν := P.map Z) (fun a ↦ by rw [hlaw]; exact (fixedTime_markov hP h a).1)
      (fun a ↦ by rw [hlaw]; exact (fixedTime_markov hP h a).2)
    -- the two pathwise identities of the step
    have hprop : ∀ ω, π.props (U ω) (Z ω) n =
        π.rule ⟨n, hn'⟩ (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n) :=
      fun ω ↦ props_of_lt π _ _ hn'
    have e1 : (fun ω k ↦ restartPath (Real.toNNReal
          (π.allocFrom (π.props (U ω) (Z ω)) (n + 1) (π.grid.time (n + 1)) k)) (Z ω k)) =
        fun ω k ↦ restartPath (A (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n) k)
          (restartPath (Real.toNNReal
            (π.allocFrom (π.props (U ω) (Z ω)) n (π.grid.time n) k)) (Z ω k)) := by
      ext ω k : 2
      rw [restartPath_restartPath, allocFrom_succ, allocFrom_of_ge π _
        (time_mono _ (Nat.le_succ n)), cellTime_of_ge _ le_rfl, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hprop ω, Real.toNNReal_add
          (allocFrom_props_nonneg π _ _ n _ k)
          (mul_nonneg hΔ0 ((LMLExplore.mem_simplex_iff.1 (π.rule_mem _ _)).1 k))]
    have e2 : (fun ω ↦ (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) (n + 1))) =
        fun ω ↦ ((U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n).1,
          F (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n)
            (fun k ↦ (⟨fun s ↦ restartPath (Real.toNNReal
              (π.allocFrom (π.props (U ω) (Z ω)) n (π.grid.time n) k)) (Z ω k)
                (min s (A (U ω, π.obsFrom (Z ω) (π.props (U ω) (Z ω)) n) k)),
              by fun_prop⟩ : C(ℝ≥0, ℝ)))) := by
      ext ω s k
      · rfl
      · simp only [F, A, ContinuousMap.coe_mk]
        rw [obsFrom_succ_eq π _ _ n s k, ← hprop ω]
        congr 2
        refine (min_eq_left (Real.toNNReal_le_toNNReal ?_)).symm
        exact mul_le_mul_of_nonneg_right (cellTime_le _ _ _) (props_nonneg π _ _ n k)
    refine ⟨?_, ?_⟩
    · rw [e1, e2]
      exact hfr.1.comp hF measurable_id
    · rw [e1]
      exact hfr.2

end Induction

section Cell

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [Fintype α] in
/-- The paths `s ↦ w_k(s b_k)`, `s ∈ [0, 1]`, are a jointly Borel function of `b` and of the
paths `w`. -/
lemma measurable_scaledPath [Finite α] :
    Measurable fun p : (α → ℝ) × (α → C(ℝ≥0, ℝ)) ↦ (⟨fun s k ↦ p.2 k (Real.toNNReal (s * p.1 k)),
      continuous_pi fun k ↦ (p.2 k).continuous.comp (continuous_real_toNNReal.comp
        (continuous_subtypeVal.mul continuous_const))⟩ : C(I, α → ℝ)) := by
  have := Fintype.ofFinite α
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  refine Measurable.of_eval fun k ↦ ?_
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := continuous_eval.measurable
  have h2 : Measurable fun p : (α → ℝ) × (α → C(ℝ≥0, ℝ)) ↦ Real.toNNReal ((s : ℝ) * p.1 k) :=
    measurable_real_toNNReal.comp (measurable_const.mul
      ((measurable_pi_apply k).comp measurable_fst))
  exact hev.comp (((measurable_pi_apply k).comp measurable_snd).prodMk h2)

omit [Fintype α] in
/-- **Brownian scaling** on a strong model: for `b ≥ 0`, the paths `s ↦ Y^h_k(s b_k)`,
`s ∈ [0, 1]`, of the arms with drifts `h`, have the law of `scaledDriftPath h b Y`, the paper's
`γ_h(b, ·)`. On each arm, `t ↦ y(c t)` and `t ↦ √c y(t)` have the same law under Wiener measure
(Tau Ceti's `map_scale_wienerMeasure`); the arms are independent. -/
lemma map_scaledPath_drift [Finite α] (hP : IsStrongModel α P U Y) (h b : α → ℝ)
    (hb : ∀ k, 0 ≤ b k) :
    P.map (fun ω ↦ (⟨fun s k ↦ drift α h (Y ω) k (Real.toNNReal (s * b k)),
      continuous_pi fun k ↦ (drift α h (Y ω) k).continuous.comp (continuous_real_toNNReal.comp
        (continuous_subtypeVal.mul continuous_const))⟩ : C(I, α → ℝ))) =
      P.map fun ω ↦ scaledDriftPath h b (Y ω) := by
  have := Fintype.ofFinite α
  have := hP.isProbabilityMeasure
  set c : α → ℝ≥0 := fun k ↦ Real.toNNReal (b k)
  have hc : ∀ k, (c k : ℝ) = b k := fun k ↦ Real.coe_toNNReal _ (hb k)
  set T : α → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun k y ↦ ⟨fun t ↦ y (c k * t), by fun_prop⟩
  set S : α → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun k y ↦ ⟨fun t ↦ √(b k) * y t, by fun_prop⟩
  set Θ : (α → C(ℝ≥0, ℝ)) → C(I, α → ℝ) := fun w ↦
    ⟨fun s k ↦ b k * h k * s + w k ⟨s, s.property.1⟩, by
      refine continuous_pi fun k ↦ (continuous_const.mul continuous_subtypeVal).add ?_
      have : Continuous fun s : I ↦ (⟨s, s.property.1⟩ : ℝ≥0) := by fun_prop
      exact (w k).continuous.comp this⟩
  have hT : ∀ k, Measurable (T k) := fun k ↦ by
    rw [ContinuousMap.measurable_iff_eval]
    exact fun t ↦ (continuous_eval_const _).measurable
  have hS : ∀ k, Measurable (S k) := fun k ↦ by
    rw [ContinuousMap.measurable_iff_eval]
    exact fun t ↦ measurable_const.mul (continuous_eval_const _).measurable
  have hΘ : Measurable Θ := by
    rw [ContinuousMap.measurable_iff_eval]
    intro s
    exact Measurable.of_eval fun k ↦ measurable_const.add
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply k))
  have hYk : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hP.measurable_Y
  have e1 : (fun ω ↦ (⟨fun s k ↦ drift α h (Y ω) k (Real.toNNReal (s * b k)),
      continuous_pi fun k ↦ (drift α h (Y ω) k).continuous.comp (continuous_real_toNNReal.comp
        (continuous_subtypeVal.mul continuous_const))⟩ : C(I, α → ℝ))) =
      Θ ∘ fun ω k ↦ T k (Y ω k) := by
    ext ω s k
    have h1 : ((Real.toNNReal ((s : ℝ) * b k)) : ℝ) = s * b k :=
      Real.coe_toNNReal _ (mul_nonneg s.property.1 (hb k))
    have hs : ∀ x : ℝ≥0, (x : ℝ) = s → Real.toNNReal ((s : ℝ) * b k) = c k * x := by
      intro x hx
      apply NNReal.eq
      rw [h1, NNReal.coe_mul, hc k, hx, mul_comm]
    simp only [drift, ContinuousMap.coe_mk, Function.comp_apply, Θ, T]
    rw [h1, hs ⟨s, s.property.1⟩ rfl]
    ring
  have e2 : (fun ω ↦ scaledDriftPath h b (Y ω)) = Θ ∘ fun ω k ↦ S k (Y ω k) := by
    ext ω s k
    simp [scaledDriftPath, Θ, S]
  have hTm : Measurable fun ω k ↦ T k (Y ω k) := Measurable.of_eval fun k ↦ (hT k).comp (hYk k)
  have hSm : Measurable fun ω k ↦ S k (Y ω k) := Measurable.of_eval fun k ↦ (hS k).comp (hYk k)
  rw [e1, e2, ← Measure.map_map hΘ hTm, ← Measure.map_map hΘ hSm]
  congr 1
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω ↦ T k (Y ω k))
    fun k ↦ ((hT k).comp (hYk k)).aemeasurable).1 (hP.iIndep.comp T hT)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω ↦ S k (Y ω k))
    fun k ↦ ((hS k).comp (hYk k)).aemeasurable).1 (hP.iIndep.comp S hS)
  rw [h1, h2]
  congr 1
  ext1 k
  have m1 := Measure.map_map (μ := P) (hT k) (hYk k)
  have m2 := Measure.map_map (μ := P) (hS k) (hYk k)
  simp only [Function.comp_def] at m1 m2
  rw [← m1, ← m2, (hP.brownian k).map_eq_wienerMeasure]
  by_cases hck : c k = 0
  · have hbk : b k = 0 := by rw [← hc k, hck, NNReal.coe_zero]
    refine Measure.map_congr ?_
    filter_upwards [TauCeti.ae_eval_zero_wienerMeasure] with y hy
    ext t
    simp [T, S, hck, hbk, hy]
  · conv_rhs => rw [← TauCeti.map_scale_wienerMeasure hck]
    have hinv : Measurable fun y : C(ℝ≥0, ℝ) ↦
        (⟨fun t ↦ (√(c k : ℝ))⁻¹ * y (c k * t), by fun_prop⟩ : C(ℝ≥0, ℝ)) := by
      rw [ContinuousMap.measurable_iff_eval]
      exact fun t ↦ measurable_const.mul (continuous_eval_const _).measurable
    rw [Measure.map_map (hS k) hinv]
    congr 1
    ext y t
    have hpos : 0 < √(b k) := Real.sqrt_pos.2 (by
      rw [← hc k]; exact lt_of_le_of_ne (c k).property (Ne.symm (NNReal.coe_ne_zero.2 hck)))
    simp only [Function.comp_apply, S, T, ContinuousMap.coe_mk, hc k]
    field_simp

/-- The cell path of the observed path is the arms restarted at `τ(t_i)`, read at the own times
`s b_{ik}`, `b_i = (t_{i+1} - t_i) p_i` [INC-P001, Lemma `lem:g-disc`, Step 1]. -/
lemma cellPath_obs_eq (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (i : Fin π.grid.m)
    (s : I) (k : α) :
    π.grid.cellPath i (π.obs u y) s k =
      restartPath (Real.toNNReal (π.allocFrom (π.props u y) i (π.grid.time i) k)) (y k)
        (Real.toNNReal
          (s * (((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) * π.props u y i k))) := by
  have hi := grid_time_castSucc π.grid i
  have hi' := grid_time_succ π.grid i
  have hle : (π.grid.t i.castSucc : ℝ) ≤ π.grid.t i.succ :=
    Subtype.coe_le_coe.2 (π.grid.strictMono.monotone (Fin.castSucc_le_succ i))
  simp only [TimeGrid.cellPath, DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk,
    Pi.sub_apply, restartPath, Set.coe_projIcc]
  set r : ℝ := (π.grid.t i.castSucc : ℝ) + s * ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc)
    with hr_def
  have hr1 : (π.grid.t i.castSucc : ℝ) ≤ r :=
    le_add_of_nonneg_right (mul_nonneg s.property.1 (sub_nonneg.2 hle))
  have hr2 : r ≤ π.grid.t i.succ := by
    have : s * ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) ≤
        (π.grid.t i.succ : ℝ) - π.grid.t i.castSucc :=
      mul_le_of_le_one_left (sub_nonneg.2 hle) s.property.2
    rw [hr_def]
    linarith
  have hp := props_nonneg π u y i k
  have hA := allocFrom_props_nonneg π u y i (π.grid.time i) k
  have halloc : π.allocFrom (π.props u y) π.grid.m r =
      π.allocFrom (π.props u y) i (π.grid.time i) + (r - π.grid.time i) • π.props u y i := by
    rw [allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) (hi' ▸ hr2), allocFrom_succ,
      allocFrom_of_ge π _ (hi ▸ hr1), cellTime_of_mem _ (hi ▸ hr1) (hi' ▸ hr2)]
  have halloc0 : π.allocFrom (π.props u y) π.grid.m (π.grid.t i.castSucc) =
      π.allocFrom (π.props u y) i (π.grid.time i) := by
    rw [hi, allocFrom_of_le π _ i.isLt.le le_rfl]
  rw [min_eq_right (hr2.trans (π.grid.t i.succ).property.2),
    max_eq_right ((π.grid.t i.castSucc).property.1.trans hr1), halloc, halloc0, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,
    Real.toNNReal_add hA (mul_nonneg (by rw [← hi]; exact sub_nonneg.2 hr1) hp)]
  congr 3
  rw [hr_def, hi]
  ring_nf

end Cell

/-- [INC-P001, Lemma `lem:g-disc`(a)] Let `π` be a discrete policy with grid `(t_i)_{i ≤ m}` and
`h ∈ ℝ^K`; `𝒢_i := σ(U, X|_{[0, t_i]})`, `Y^{(i)}_k(s) := Y_k(τ_k(t_i) + s) - Y_k(τ_k(t_i))`,
`b_i := (t_{i+1} - t_i) p_i`, and `c_i` the cell path of `X` on `[t_i, t_{i+1}]`. Under `ℙ_h`,
conditionally on `𝒢_i`, the processes `Y^{(i)}_1, …, Y^{(i)}_K` are independent with laws
`𝕎_{h_1}, …, 𝕎_{h_K}`; hence the conditional law of `c_i` given `𝒢_i` is `γ_h(b_i, ·)`, the law of
`(b_k h_k s + √b_k W_k(s))_{s ∈ [0,1], k}` for independent standard Brownian motions `W_k`.

The proof follows the paper's Step 1: the Markov property of the arms at the times `τ(t_i)`, by
induction on `i` (`indepFun_restart_alloc`), then the cell path as the restarted arms read at the
own times `s b_{ik}` (`cellPath_obs_eq`) and Brownian scaling (`map_scaledPath_drift`). The
hypothesis `[Nontrivial α]` is not used (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem discrete_cell_law
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (h : α → ℝ) (i : Fin π.grid.m) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
        (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i))
      (fun ω k ↦ Incognita.StochasticBandits.LimitGame.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k)) P ∧
    ProbabilityTheory.IdentDistrib
      (fun ω k ↦ Incognita.StochasticBandits.LimitGame.restartPath
        (Real.toNNReal
          (π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
            (π.grid.t i.castSucc) k))
        (Incognita.StochasticBandits.LimitGame.drift α h (Y ω) k))
      (fun ω ↦ Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) P P ∧
    ∀ (φ : ℝ × C(unitInterval, α → ℝ) → ℝ) (ψ : C(unitInterval, α → ℝ) → ℝ),
      Measurable φ → Measurable ψ → (∃ C, ∀ z, |φ z| ≤ C) → (∃ C, ∀ x, |ψ x| ≤ C) →
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ψ (π.grid.cellPath i
          (π.obs (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)))) ∂P =
      ∫ ω, φ (U ω, π.obsFrom (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))
          (π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) i) *
        ∫ ω', ψ (Incognita.StochasticBandits.LimitGame.scaledDriftPath h
          (fun k ↦ ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) *
            π.props (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω)) i k)
          (Y ω')) ∂P ∂P := by
  have hPr := hM.isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := indepFun_restart_alloc hM π h i i.isLt.le
  have halloc : ∀ ω k, π.alloc (U ω) (drift α h (Y ω)) (π.grid.t i.castSucc) k =
      π.allocFrom (π.props (U ω) (drift α h (Y ω))) i (π.grid.time i) k := fun ω k ↦ by
    simp only [DiscretePolicy.alloc, ContinuousMap.coe_mk]
    rw [grid_time_castSucc, allocFrom_of_le π _ i.isLt.le le_rfl]
  simp only [halloc]
  have hZ := measurable_drift hM h
  have hq : Measurable fun ω ↦ π.props (U ω) (drift α h (Y ω)) :=
    (π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hZ)
  have hV : Measurable fun ω ↦
      (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i) :=
    hM.measurable_U.prodMk ((π.measurable_obsFrom i).comp (hZ.prodMk hq))
  have hR : Measurable fun ω k ↦ restartPath (Real.toNNReal
      (π.allocFrom (π.props (U ω) (drift α h (Y ω))) i (π.grid.time i) k)) (drift α h (Y ω) k) :=
    measurable_restartPaths.comp ((Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
      ((π.measurable_allocFrom_apply i _ k).comp hq)).prodMk hZ)
  refine ⟨hind, ⟨hR.aemeasurable, hZ.aemeasurable, hlaw⟩, ?_⟩
  rintro φ ψ hφ hψ ⟨Cφ, hCφ⟩ ⟨Cψ, hCψ⟩
  set Δ : ℝ := (π.grid.t i.succ : ℝ) - π.grid.t i.castSucc with hΔ
  have hΔ0 : 0 ≤ Δ :=
    sub_nonneg.2 (Subtype.coe_le_coe.2 (π.grid.strictMono.monotone (Fin.castSucc_le_succ i)))
  set B : ℝ × C(I, α → ℝ) → α → ℝ := fun v k ↦ Δ * π.rule i v k with hBdef
  have hB : Measurable B := Measurable.of_eval fun k ↦
    measurable_const.mul ((measurable_pi_apply k).comp (π.measurable_rule i))
  have hB0 : ∀ v k, 0 ≤ B v k := fun v k ↦
    mul_nonneg hΔ0 ((LMLExplore.mem_simplex_iff.1 (π.rule_mem i v)).1 k)
  set G : (α → ℝ) → (α → C(ℝ≥0, ℝ)) → C(I, α → ℝ) := fun b w ↦
    ⟨fun s k ↦ w k (Real.toNNReal (s * b k)),
      continuous_pi fun k ↦ (w k).continuous.comp (continuous_real_toNNReal.comp
        (continuous_subtypeVal.mul continuous_const))⟩ with hGdef
  have hG : Measurable fun p : (α → ℝ) × (α → C(ℝ≥0, ℝ)) ↦ G p.1 p.2 := measurable_scaledPath
  set H : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → ℝ := fun p ↦ φ p.1 * ψ (G (B p.1) p.2)
  have hH : Measurable H :=
    (hφ.comp measurable_fst).mul
      (hψ.comp (hG.comp ((hB.comp measurable_fst).prodMk measurable_snd)))
  have hHC : ∀ p, |H p| ≤ Cφ * Cψ := fun p ↦ by
    simp only [H, abs_mul]
    exact mul_le_mul (hCφ _) (hCψ _) (abs_nonneg _) ((abs_nonneg _).trans (hCφ p.1))
  have hprop : ∀ ω, π.props (U ω) (drift α h (Y ω)) i =
      π.rule i (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i) :=
    fun ω ↦ props_of_lt π _ _ i.isLt
  have hlhs : (fun ω ↦ φ (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i) *
      ψ (π.grid.cellPath i (π.obs (U ω) (drift α h (Y ω))))) =
      fun ω ↦ H ((U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i),
        fun k ↦ restartPath (Real.toNNReal
          (π.allocFrom (π.props (U ω) (drift α h (Y ω))) i (π.grid.time i) k))
            (drift α h (Y ω) k)) := by
    ext ω
    simp only [H]
    congr 2
    ext s k
    rw [cellPath_obs_eq, hprop ω]
    rfl
  rw [hlhs, integral_comp_of_indepFun hV hR hind hH hHC, hlaw]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [H]
  rw [integral_const_mul]
  congr 1
  have hb : (fun k ↦ Δ * π.props (U ω) (drift α h (Y ω)) i k) =
      B (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i) := by
    ext k
    rw [hprop ω]
  rw [hb]
  set b := B (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) i)
  have hGb : Measurable (G b) := hG.comp (measurable_const.prodMk measurable_id)
  have hSb : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ scaledDriftPath h b y := by
    rw [ContinuousMap.measurable_iff_eval]
    intro s
    exact Measurable.of_eval fun k ↦ measurable_const.add (measurable_const.mul
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply k)))
  have key : P.map (fun ω' ↦ G b (drift α h (Y ω'))) =
      P.map fun ω' ↦ scaledDriftPath h b (Y ω') :=
    map_scaledPath_drift hM h b (hB0 _)
  calc ∫ w, ψ (G b w) ∂(P.map fun ω ↦ drift α h (Y ω))
      = ∫ ω', ψ (G b (drift α h (Y ω'))) ∂P :=
        integral_map hZ.aemeasurable (hψ.comp hGb).aestronglyMeasurable
    _ = ∫ x, ψ x ∂(P.map fun ω' ↦ G b (drift α h (Y ω'))) :=
        (integral_map (hGb.comp hZ).aemeasurable hψ.aestronglyMeasurable).symm
    _ = ∫ x, ψ x ∂(P.map fun ω' ↦ scaledDriftPath h b (Y ω')) := by rw [key]
    _ = ∫ ω', ψ (scaledDriftPath h b (Y ω')) ∂P :=
        integral_map (hSb.comp hM.measurable_Y).aemeasurable hψ.aestronglyMeasurable

end Incognita.P001
