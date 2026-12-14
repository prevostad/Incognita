/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteCellLaw
public import Incognita.StochasticBandits.LimitGameChecks

/-! # P001, `lem:g-disc`(b): discrete policies are limit policies

The proof of the frozen statement `Incognita.Statements.P001.discrete_isLimitPolicy`, following
Step 2 of the paper's proof of `lem:g-disc`.

* For every discrete policy `π`, the allocation `π.alloc u y` belongs to `allocations α`
  (`alloc_mem_allocations`), and each proportion `π.props u y j` (`j ≤ n`) factors measurably
  through `(u, π.obsFrom y (π.props u y) n)` (`props_eq_rule_stop`).
* Inside a single cell `t_i ≤ u ≤ t ≤ t_{i+1}`, freezing the restarted arms `Y^{(i)}` at the
  `𝒢_i`-measurable time `(u - t_i) p_i` (`indepFun_freeze`) produces arms `R_u` independent of
  `V_u = (H_i, Y^{(i)} stopped at (u - t_i) p_i)` with the law of `Y`, such that `(X(r), τ(r))` for
  `r ≤ u` is `σ(V_u)`-measurable, `X_k(t) - X_k(u) = R_u(k) ((t - u) p_{ik})`, and
  `τ_k(t) - τ_k(u) = (t - u) p_{ik}` (`cell_freeze`).
* Computing the Gaussian moments of `R_u` conditional on `V_u` gives `X_k(t) ∈ L²(P)` and the
  martingale set-integral identities for `X_k` and `X_k X_j - 1{k = j} τ_k` inside each cell
  (`setIntegral_cell_eq_zero`), which chain across cells to all `u ≤ t` (`martingale_map`).

## Main statements

* `Incognita.P001.discrete_isLimitPolicy` [INC-P001, Lemma `lem:g-disc`(b)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section DiscretePaths

variable {α : Type*} [Fintype α]

omit [Fintype α] in
lemma drift_zero (y : α → C(ℝ≥0, ℝ)) : drift α 0 y = y := by
  ext k s; simp [drift]

/-- The sum of the cell times over the first `n` cells up to `r ≥ 0` is `min r (t_n)`. -/
lemma sum_cellTime_eq (g : TimeGrid) {n : ℕ} (hn : n ≤ g.m) {r : ℝ} (hr : 0 ≤ r) :
    ∑ j ∈ Finset.range n, g.cellTime j r = min r (g.time n) := by
  induction n with
  | zero => simp [time_zero, min_eq_right hr]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
    have hmono : g.time n ≤ g.time (n + 1) := time_mono g (Nat.le_succ n)
    rcases le_total r (g.time n) with h | h
    · rw [cellTime_of_le g h, add_zero, min_eq_left h, min_eq_left (h.trans hmono)]
    · rw [min_eq_right h, TimeGrid.cellTime, max_eq_right (le_min h hmono)]; ring

lemma cellTime_mono (g : TimeGrid) (j : ℕ) : Monotone (g.cellTime j) := fun _ _ h ↦
  sub_le_sub_right (max_le_max_left _ (min_le_min_right _ h)) _

/-- The allocation of a discrete policy always belongs to `allocations α`. -/
lemma alloc_mem_allocations (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) :
    π.alloc u y ∈ allocations α := by
  refine ⟨fun k s t hst ↦ ?_, ?_, fun t ↦ ?_⟩
  · simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (cellTime_mono π.grid j hst) (props_nonneg π u y j k)
  · ext k
    simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : ((0 : I) : ℝ) ≤ π.grid.time j := by
      simpa [time_zero] using time_mono π.grid (Nat.zero_le j)
    rw [cellTime_of_le π.grid h0, zero_mul]
  · simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hsum : ∀ j ∈ Finset.range π.grid.m,
        ∑ k : α, π.grid.cellTime j (t : ℝ) * π.props u y j k = π.grid.cellTime j (t : ℝ) := by
      intro j hj
      have hj' : j < π.grid.m := Finset.mem_range.1 hj
      rw [← Finset.mul_sum, props_of_lt π u y hj',
        (LMLExplore.mem_simplex_iff.1 (π.rule_mem ⟨j, hj'⟩ _)).2, mul_one]
    rw [Finset.sum_congr rfl hsum, sum_cellTime_eq π.grid le_rfl t.property.1, time_m,
      min_eq_left t.property.2]

/-- Stopping `obsFrom` at an earlier decision time `t_j` recovers `obsFrom` at step `j`. -/
lemma obsFrom_eq_stop (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ)
    {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ π.grid.m) :
    π.obsFrom y q j =
      ⟨fun s ↦ π.obsFrom y q n (min s (π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩)),
        by fun_prop⟩ := by
  ext s k
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
  congr 2
  have htj : (π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩ : ℝ) = π.grid.time j :=
    (time_eq π.grid (hjn.trans hn)).symm
  rcases le_total (s : ℝ) (π.grid.time j) with hs | hs
  · have hmin : min s (π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩) = s :=
      min_eq_left (Subtype.coe_le_coe.1 (by rwa [htj]))
    rw [hmin, allocFrom_of_le π q hjn hs]
  · have hmin : min s (π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩) =
        π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩ :=
      min_eq_right (Subtype.coe_le_coe.1 (by rwa [htj]))
    rw [hmin, htj, allocFrom_of_ge π q hs, allocFrom_of_le π q hjn le_rfl]

/-- For `j ≤ n ≤ m` with `j < m`, the proportion `p_j` is a Borel function of `(u, obsFrom n)`. -/
lemma props_eq_rule_stop (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ))
    {j n : ℕ} (hjn : j ≤ n) (hj : j < π.grid.m) (hn : n ≤ π.grid.m) :
    π.props u y j = π.rule ⟨j, hj⟩ (u,
      ⟨fun s ↦ π.obsFrom y (π.props u y) n
        (min s (π.grid.t ⟨j, Nat.lt_succ_of_le (hjn.trans hn)⟩)), by fun_prop⟩) := by
  rw [props_of_lt π u y hj, obsFrom_eq_stop π y (π.props u y) hjn hn]

omit [Fintype α] in
/-- Stopping a continuous path on `[0, 1]` at a fixed time `r` is measurable. -/
lemma measurable_stop_unitInterval [Finite α] (r : I) :
    Measurable fun x : C(I, α → ℝ) ↦ (⟨fun s ↦ x (min s r), by fun_prop⟩ : C(I, α → ℝ)) := by
  have := Fintype.ofFinite α
  rw [ContinuousMap.measurable_iff_eval]
  exact fun s ↦ (continuous_eval_const (min s r)).measurable

/-- On `r ≤ t_n`, the allocation `allocFrom n` is a measurable function of `(u, obsFrom n)`. -/
lemma exists_measurable_allocFrom (π : DiscretePolicy α) {n : ℕ} (hn : n ≤ π.grid.m) :
    ∃ A : ℝ × C(I, α → ℝ) → C(I, α → ℝ), Measurable A ∧
      ∀ u y (s : I), π.allocFrom (π.props u y) n s = A (u, π.obsFrom y (π.props u y) n) s := by
  classical
  refine ⟨fun v ↦ ⟨fun s ↦ ∑ j ∈ Finset.range n,
      if hj : j < π.grid.m then
        π.grid.cellTime j s • π.rule ⟨j, hj⟩ (v.1,
          ⟨fun r ↦ v.2 (min r (π.grid.t ⟨j, Nat.lt_succ_of_le hj.le⟩)), by fun_prop⟩)
      else 0, by
        have hct : ∀ j, Continuous fun s : I ↦
            if hj : j < π.grid.m then
              π.grid.cellTime j s • π.rule ⟨j, hj⟩ (v.1,
                ⟨fun r ↦ v.2 (min r (π.grid.t ⟨j, Nat.lt_succ_of_le hj.le⟩)), by fun_prop⟩)
            else 0 := fun j ↦ by
          split_ifs
          · exact ((continuous_cellTime π.grid j).comp continuous_subtypeVal).smul continuous_const
          · exact continuous_const
        fun_prop⟩, ?_, ?_⟩
  · rw [ContinuousMap.measurable_iff_eval]
    intro s
    refine Measurable.of_eval fun k ↦ ?_
    simp only [ContinuousMap.coe_mk, Finset.sum_apply]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    split_ifs with hj
    · exact measurable_const.mul ((measurable_pi_apply k).comp ((π.measurable_rule ⟨j, hj⟩).comp
        (measurable_fst.prodMk ((measurable_stop_unitInterval _).comp measurable_snd))))
    · exact measurable_const
  · intro u y s
    simp only [DiscretePolicy.allocFrom, ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.1 hj
    have hjm : j < π.grid.m := hjn.trans_le hn
    simp only [hjm, ↓reduceDIte]
    rw [props_eq_rule_stop π u y hjn.le hjm hn]

/-- The full allocation `π.alloc u y` is a measurable function of `(u, π.obs u y)`. -/
lemma exists_measurable_alloc (π : DiscretePolicy α) :
    ∃ A : ℝ × C(I, α → ℝ) → C(I, α → ℝ), Measurable A ∧
      ∀ u y, π.alloc u y = A (u, π.obs u y) := by
  obtain ⟨A, hA, hEq⟩ := exists_measurable_allocFrom π le_rfl
  exact ⟨A, hA, fun u y ↦ by ext s k; exact congrFun (hEq u y s) k⟩

end DiscretePaths

section Moments

variable {α : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

lemma integral_paths_mul_of_ne (hM : IsStrongModel α P U Y) {k j : α} (hkj : k ≠ j)
    (a b : ℝ≥0) : ∫ ω, Y ω k a * Y ω j b ∂P = 0 := by
  have := hM.isProbabilityMeasure
  have hcov := covariance_paths_of_ne hM hkj a b
  rw [covariance_eq_sub (memLp_paths hM k a) (memLp_paths hM j b),
    (hM.brownian k).integral_eval a, (hM.brownian j).integral_eval b, mul_zero, sub_zero] at hcov
  exact hcov

lemma lintegral_enorm_paths_sq (hM : IsStrongModel α P U Y) (k : α) (a : ℝ≥0) :
    ∫⁻ ω, ‖Y ω k a‖ₑ ^ 2 ∂P = ENNReal.ofReal (a : ℝ) := by
  have hmem := memLp_paths hM k a
  have hint : Integrable (fun ω ↦ Y ω k a ^ 2) P := by
    have hmul : Integrable (fun ω ↦ Y ω k a * Y ω k a) P := hmem.integrable_mul hmem
    simpa only [sq] using hmul
  rw [← (hM.brownian k).integral_sq_eval a, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω ↦ sq_nonneg _)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end Moments

section CellMartingale

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- Inside cell `i` (`t_i ≤ u ≤ t ≤ t_{i+1}`), the increment `X_k(t) - X_k(u)` is the restarted arm
`R_u(k)` evaluated at `B_{u,t}(H_i) k = (t - u) p_{ik}`, and `τ_k(t) - τ_k(u) = (t - u) p_{ik}`. -/
lemma cell_increment_eq (π : DiscretePolicy α) (u_rand : ℝ) (y : α → C(ℝ≥0, ℝ))
    (i : Fin π.grid.m) {u t : I} (hiu : π.grid.t i.castSucc ≤ u) (hut : u ≤ t)
    (hti : t ≤ π.grid.t i.succ) (k : α) :
    let H := (u_rand, π.obsFrom y (π.props u_rand y) i)
    let R := restartPath (Real.toNNReal (π.allocFrom (π.props u_rand y) i (π.grid.time i) k)) (y k)
    let au : ℝ≥0 := Real.toNNReal (((u : ℝ) - π.grid.time i) * π.rule i H k)
    let b : ℝ≥0 := Real.toNNReal (((t : ℝ) - u) * π.rule i H k)
    π.obs u_rand y t k - π.obs u_rand y u k = restartPath au R b ∧
      π.alloc u_rand y t k - π.alloc u_rand y u k = (b : ℝ) := by
  intro H R au b
  have hiu' : π.grid.time i ≤ (u : ℝ) := by
    rw [← grid_time_castSucc]; exact Subtype.coe_le_coe.2 hiu
  have hti' : (t : ℝ) ≤ π.grid.time (i + 1) := by
    rw [← grid_time_succ]; exact Subtype.coe_le_coe.2 hti
  have hut' : (u : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.2 hut
  have hp : 0 ≤ π.rule i H k := (LMLExplore.mem_simplex_iff.1 (π.rule_mem i H)).1 k
  have hprop : π.props u_rand y i = π.rule i H := props_of_lt π u_rand y i.isLt
  have hcu : π.grid.cellTime i u = (u : ℝ) - π.grid.time i :=
    cellTime_of_mem π.grid hiu' (hut'.trans hti')
  have hct : π.grid.cellTime i t = (t : ℝ) - π.grid.time i :=
    cellTime_of_mem π.grid (hiu'.trans hut') hti'
  have hadd : Real.toNNReal (((t : ℝ) - π.grid.time i) * π.rule i H k) = au + b := by
    rw [← Real.toNNReal_add (mul_nonneg (sub_nonneg.2 hiu') hp)
      (mul_nonneg (sub_nonneg.2 hut') hp)]
    congr 1; ring
  constructor
  · have ht_obs : π.obs u_rand y t k = π.obsFrom y (π.props u_rand y) (i + 1) t k := by
      simp only [DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
      rw [allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) hti']
    have hu_obs : π.obs u_rand y u k = π.obsFrom y (π.props u_rand y) (i + 1) u k := by
      simp only [DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
      rw [allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) (hut'.trans hti')]
    have hH_eq : π.obsFrom y (π.props u_rand y) i t k = π.obsFrom y (π.props u_rand y) i u k := by
      simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
      rw [allocFrom_of_ge π _ (hiu'.trans hut'), allocFrom_of_ge π _ hiu']
    rw [ht_obs, hu_obs, obsFrom_succ_eq π u_rand y i t k, obsFrom_succ_eq π u_rand y i u k,
      hH_eq, hct, hcu, hprop, hadd]
    simp only [R, au, restartPath, ContinuousMap.coe_mk]; ring
  · simp only [DiscretePolicy.alloc, ContinuousMap.coe_mk]
    rw [allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) hti',
      allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) (hut'.trans hti'),
      allocFrom_succ, allocFrom_succ, allocFrom_of_ge π _ (hiu'.trans hut'),
      allocFrom_of_ge π _ hiu', Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hct, hcu, hprop,
      Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hut') hp)]; ring

/-- **Freezing inside a cell**: for `t_i ≤ u ≤ t ≤ t_{i+1}`, there exist a past summary `V_u`,
restarted arms `R_u` independent of `V_u` with the law of `Y`, and cell increment times `B(V_u) ≤ 1`
such that `(X(r), τ(r))` for `r ≤ u` factors measurably through `V_u`,
`X_k(t) - X_k(u) = R_u(k)(B(V_u) k)`, and `τ_k(t) - τ_k(u) = B(V_u) k`. -/
lemma cell_freeze (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (i : Fin π.grid.m)
    {u t : I} (hiu : π.grid.t i.castSucc ≤ u) (hut : u ≤ t) (hti : t ≤ π.grid.t i.succ) :
    ∃ (Vu : Ω → (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ))) (Ru : Ω → α → C(ℝ≥0, ℝ))
      (B : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → α → ℝ≥0),
      Measurable Vu ∧ Measurable Ru ∧ Measurable B ∧ (∀ z k, (B z k : ℝ) ≤ 1) ∧
      IndepFun Vu Ru P ∧ P.map Ru = P.map Y ∧
      (∀ ω k, π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k = Ru ω k (B (Vu ω) k) ∧
        π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k = (B (Vu ω) k : ℝ)) ∧
      (∀ r ≤ u, ∃ Φr : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → (α → ℝ) × (α → ℝ),
        Measurable Φr ∧ ∀ ω, ((π.run (U ω) (Y ω)).1 r, (π.run (U ω) (Y ω)).2 r) = Φr (Vu ω)) := by
  have hPr := hM.isProbabilityMeasure
  set H := fun ω ↦ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i)
  set R := fun ω k ↦ restartPath
    (Real.toNNReal (π.allocFrom (π.props (U ω) (Y ω)) i (π.grid.time i) k)) (Y ω k)
  set Au : ℝ × C(I, α → ℝ) → α → ℝ≥0 :=
    fun v k ↦ Real.toNNReal (((u : ℝ) - π.grid.time i) * π.rule i v k)
  set Vu := fun ω ↦
    (H ω, fun k ↦ (⟨fun s ↦ R ω k (min s (Au (H ω) k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
  set Ru := fun ω k ↦ restartPath (Au (H ω) k) (R ω k)
  set B : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → α → ℝ≥0 :=
    fun z k ↦ Real.toNNReal (((t : ℝ) - u) * π.rule i z.1 k)
  have hq : Measurable fun ω ↦ π.props (U ω) (Y ω) :=
    (π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hH : Measurable H :=
    hM.measurable_U.prodMk ((π.measurable_obsFrom i).comp (hM.measurable_Y.prodMk hq))
  have hR : Measurable R :=
    measurable_restartPaths.comp ((Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
      ((π.measurable_allocFrom_apply i _ k).comp hq)).prodMk hM.measurable_Y)
  have hAu : Measurable Au := Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
    (measurable_const.mul ((measurable_pi_apply k).comp (π.measurable_rule i)))
  have hVu : Measurable Vu := hH.prodMk (measurable_stopPaths.comp ((hAu.comp hH).prodMk hR))
  have hRu : Measurable Ru := measurable_restartPaths.comp ((hAu.comp hH).prodMk hR)
  have hB : Measurable B := Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
    (measurable_const.mul
      ((measurable_pi_apply k).comp ((π.measurable_rule i).comp measurable_fst)))
  have hB_le : ∀ z k, (B z k : ℝ) ≤ 1 := fun z k ↦ by
    have hp := LMLExplore.mem_simplex_iff.1 (π.rule_mem i z.1)
    have hp1 : π.rule i z.1 k ≤ 1 := by
      have := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k); linarith [hp.2]
    rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hut)) (hp.1 k))]
    exact (mul_le_of_le_one_left (hp.1 k) (by linarith [u.property.1, t.property.2])).trans hp1
  have hbase := indepFun_restart_alloc hM π 0 i i.isLt.le
  simp only [drift_zero] at hbase
  have hfr := indepFun_freeze hH hR hbase.1 hAu
    (f := fun a w k ↦ (⟨fun s ↦ w k (min s (a k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
    (g := fun a w k ↦ restartPath (a k) (w k)) measurable_stopPaths measurable_restartPaths
    (ν := P.map Y)
    (fun a ↦ by rw [hbase.2]; simpa [drift_zero] using (fixedTime_markov hM 0 a).1)
    (fun a ↦ by rw [hbase.2]; simpa [drift_zero] using (fixedTime_markov hM 0 a).2)
  refine ⟨Vu, Ru, B, hVu, hRu, hB, hB_le, hfr.1, hfr.2,
    fun ω k ↦ cell_increment_eq π (U ω) (Y ω) i hiu hut hti k, fun r hr ↦ ?_⟩
  obtain ⟨Ai, hAi, hAi_eq⟩ := exists_measurable_allocFrom π i.isLt.le
  have hui : u ≤ π.grid.t i.succ := hut.trans hti
  have hri : (r : ℝ) ≤ π.grid.time (i + 1) := by
    rw [← grid_time_succ]; exact Subtype.coe_le_coe.2 (hr.trans hui)
  have hcell_le : π.grid.cellTime i r ≤ (u : ℝ) - π.grid.time i := by
    rw [← cellTime_of_mem π.grid (by rw [← grid_time_castSucc]; exact Subtype.coe_le_coe.2 hiu)
      (by rw [← grid_time_succ]; exact Subtype.coe_le_coe.2 hui)]
    exact cellTime_mono π.grid i (Subtype.coe_le_coe.2 hr)
  refine ⟨fun z ↦
    (fun k ↦ z.1.2 r k + z.2 k (Real.toNNReal (π.grid.cellTime i r * π.rule i z.1 k)),
     fun k ↦ Ai z.1 r k + π.grid.cellTime i r * π.rule i z.1 k), ?_, ?_⟩
  · refine Measurable.prodMk (Measurable.of_eval fun k ↦ ?_) (Measurable.of_eval fun k ↦ ?_)
    · have h1 : Measurable fun z : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ z.1.2 r k :=
        (measurable_pi_apply k).comp ((continuous_eval_const r).measurable.comp
          (measurable_snd.comp measurable_fst))
      have h2 : Measurable fun z : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          Real.toNNReal (π.grid.cellTime i r * π.rule i z.1 k) :=
        measurable_real_toNNReal.comp (measurable_const.mul
          ((measurable_pi_apply k).comp ((π.measurable_rule i).comp measurable_fst)))
      exact h1.add (continuous_eval.measurable.comp
        (((measurable_pi_apply k).comp measurable_snd).prodMk h2))
    · exact ((measurable_pi_apply k).comp ((continuous_eval_const r).measurable.comp
        (hAi.comp measurable_fst))).add (measurable_const.mul
        ((measurable_pi_apply k).comp ((π.measurable_rule i).comp measurable_fst)))
  · intro ω
    ext k
    · simp only [Vu, DiscretePolicy.run, DiscretePolicy.obs, DiscretePolicy.obsFrom,
        ContinuousMap.coe_mk]
      have hprop := props_of_lt π (U ω) (Y ω) i.isLt
      have ha_eq : π.allocFrom (π.props (U ω) (Y ω)) π.grid.m r =
          π.allocFrom (π.props (U ω) (Y ω)) (i + 1) r :=
        allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) hri
      have hobs := obsFrom_succ_eq π (U ω) (Y ω) i r k
      simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk] at hobs
      rw [ha_eq, hobs, ← hprop]
      congr 2
      have hle : Real.toNNReal (π.grid.cellTime i r * π.props (U ω) (Y ω) i k) ≤ Au (H ω) k := by
        simp only [Au]; rw [← hprop]
        exact Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_right hcell_le (props_nonneg π _ _ i k))
      exact (min_eq_left hle).symm
    · simp only [Vu, DiscretePolicy.run, DiscretePolicy.alloc, ContinuousMap.coe_mk]
      rw [allocFrom_of_le π _ (Nat.succ_le_of_lt i.isLt) hri, allocFrom_succ, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hAi_eq (U ω) (Y ω) r, props_of_lt π _ _ i.isLt]

/-- Inside a cell `t_i ≤ u ≤ t ≤ t_{i+1}`, the increment `X_k(t) - X_k(u)` is in `L²(P)`. -/
lemma memLp_obs_sub_cell (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (i : Fin π.grid.m)
    {u t : I} (hiu : π.grid.t i.castSucc ≤ u) (hut : u ≤ t) (hti : t ≤ π.grid.t i.succ) (k : α) :
    MemLp (fun ω ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) 2 P := by
  have hPr := hM.isProbabilityMeasure
  obtain ⟨Vu, Ru, B, hVu, hRu, hB, hB_le, hind, hlaw, hinc, _⟩ :=
    cell_freeze hM π i hiu hut hti
  have hΦ : Measurable fun ω ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k := by
    have hrun := π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
    exact ((measurable_pi_apply k).comp ((continuous_eval_const t).measurable.comp
      (measurable_fst.comp hrun))).sub ((measurable_pi_apply k).comp
        ((continuous_eval_const u).measurable.comp (measurable_fst.comp hrun)))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hΦ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hEq : (fun ω ↦ ‖π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k‖ₑ ^ 2) =
      fun ω ↦ ‖Ru ω k (B (Vu ω) k)‖ₑ ^ 2 := by ext ω; rw [(hinc ω k).1]
  rw [hEq]
  have hFm : Measurable fun p : ((ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ))) × (α → C(ℝ≥0, ℝ)) ↦
      ‖p.2 k (B p.1 k)‖ₑ ^ 2 := by
    have hp : Measurable fun p : ((ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ))) × (α → C(ℝ≥0, ℝ)) ↦
        (p.2 k, B p.1 k) :=
      ((measurable_pi_apply (a := k)).comp measurable_snd).prodMk
        (((measurable_pi_apply (a := k)).comp hB).comp measurable_fst)
    exact (continuous_eval.measurable.comp hp).eNorm.pow_const 2
  have hprod : P.map (fun ω ↦ (Vu ω, Ru ω)) = (P.map Vu).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVu.aemeasurable hRu.aemeasurable).1 hind, hlaw]
  have hlint : ∫⁻ ω, ‖Ru ω k (B (Vu ω) k)‖ₑ ^ 2 ∂P =
      ∫⁻ v, ENNReal.ofReal (B v k : ℝ) ∂(P.map Vu) := by
    rw [← lintegral_map hFm (hVu.prodMk hRu), hprod, lintegral_prod _ hFm.aemeasurable]
    refine lintegral_congr fun v ↦ ?_
    have hm : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ ‖y k (B v k)‖ₑ ^ 2 :=
      (((continuous_eval_const (B v k)).measurable.comp (measurable_pi_apply k)).eNorm).pow_const 2
    rw [lintegral_map hm hM.measurable_Y, lintegral_enorm_paths_sq hM k (B v k)]
  rw [hlint]
  refine lt_of_le_of_lt (lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal (hB_le v k)) ?_
  have : IsProbabilityMeasure (P.map Vu) :=
    ⟨by rw [Measure.map_apply hVu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simp

/-- At every time `t ∈ [0, 1]`, the observed coordinate `X_k(t)` is in `L²(P)`. -/
lemma memLp_obs (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (t : I) (k : α) :
    MemLp (fun ω ↦ π.obs (U ω) (Y ω) t k) 2 P := by
  have hPr := hM.isProbabilityMeasure
  have h0 : ∀ᵐ ω ∂P, π.obs (U ω) (Y ω) 0 k = 0 := by
    filter_upwards [(hM.brownian k).eval_zero_ae_eq_zero] with ω hω
    have hall : π.alloc (U ω) (Y ω) 0 = 0 := (alloc_mem_allocations π (U ω) (Y ω)).2.1
    simp only [DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
    have h0' : π.allocFrom (π.props (U ω) (Y ω)) π.grid.m (0 : I) k = 0 := by
      simpa [DiscretePolicy.alloc] using congrFun hall k
    rw [h0', Real.toNNReal_zero]; exact hω
  suffices ∀ n (hn : n ≤ π.grid.m),
      MemLp (fun ω ↦ π.obs (U ω) (Y ω) (min t (π.grid.t ⟨n, Nat.lt_succ_of_le hn⟩)) k) 2 P by
    have hlast : (⟨π.grid.m, Nat.lt_succ_self π.grid.m⟩ : Fin (π.grid.m + 1)) = Fin.last π.grid.m :=
      Fin.ext rfl
    have ht1 : t ≤ (1 : I) := Subtype.coe_le_coe.1 t.property.2
    simpa [hlast, π.grid.t_last, min_eq_left ht1] using this π.grid.m le_rfl
  intro n hn
  induction n with
  | zero =>
    have : (fun ω ↦ π.obs (U ω) (Y ω) (min t (π.grid.t ⟨0, Nat.lt_succ_of_le hn⟩)) k) =ᵐ[P] 0 := by
      filter_upwards [h0] with ω hω
      simpa [show (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (π.grid.m + 1)) = 0 from rfl,
        π.grid.t_zero, min_eq_right (unitInterval.nonneg t)] using hω
    exact (memLp_const (0 : ℝ)).ae_eq this.symm
  | succ n ih =>
    have hn' : n < π.grid.m := hn
    let i : Fin π.grid.m := ⟨n, hn'⟩
    have hcs : (⟨n, Nat.lt_succ_of_le hn'.le⟩ : Fin (π.grid.m + 1)) = i.castSucc := Fin.ext rfl
    have hsc : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (π.grid.m + 1)) = i.succ := Fin.ext rfl
    have hstep := ih hn'.le
    rw [hcs] at hstep; rw [hsc]
    rcases le_total t (π.grid.t i.castSucc) with ht | ht
    · have hle : t ≤ π.grid.t i.succ :=
        ht.trans (π.grid.strictMono.monotone (Fin.castSucc_le_succ i))
      simpa [min_eq_left ht, min_eq_left hle] using hstep
    · have hinc := memLp_obs_sub_cell hM π i le_rfl
        (le_min ht (π.grid.strictMono.monotone (Fin.castSucc_le_succ i))) (min_le_right _ _) k
      have heq : (fun ω ↦ π.obs (U ω) (Y ω) (min t (π.grid.t i.succ)) k) =
          (fun ω ↦ π.obs (U ω) (Y ω) (min t (π.grid.t i.castSucc)) k) +
            fun ω ↦ π.obs (U ω) (Y ω) (min t (π.grid.t i.succ)) k -
              π.obs (U ω) (Y ω) (π.grid.t i.castSucc) k := by
        ext ω; simp only [Pi.add_apply]; rw [min_eq_right ht]; ring
      rw [heq]; exact hstep.add hinc

lemma integrable_alloc_apply (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (t : I) (k : α) :
    Integrable (fun ω ↦ π.alloc (U ω) (Y ω) t k) P := by
  have hPr := hM.isProbabilityMeasure
  have hΦ : Measurable fun ω ↦ π.run (U ω) (Y ω) :=
    π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hm : Measurable fun ω ↦ π.alloc (U ω) (Y ω) t k :=
    (measurable_pi_apply (a := k)).comp
      ((continuous_eval_const t).measurable.comp (measurable_snd.comp hΦ))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  have h := mem_Icc_of_mem_allocations α (alloc_mem_allocations π (U ω) (Y ω)) t k
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

/-- **Conditional zero-mean inside a cell**: if `g(X(u), τ(t) - τ(u), X(t) - X(u))` is integrable
and `𝔼[g(x, b, Y(b))] = 0` for all deterministic `x, b`, then its set integral over `Φ ⁻¹' A`
(`A ∈ 𝓕_u`) vanishes for `t_i ≤ u ≤ t ≤ t_{i+1}`. -/
lemma setIntegral_cell_eq_zero (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (i : Fin π.grid.m) {u t : I} (hiu : π.grid.t i.castSucc ≤ u) (hut : u ≤ t)
    (hti : t ≤ π.grid.t i.succ) {A : Set (Omega α)} (hA : MeasurableSet[filtration α u] A)
    (g : (α → ℝ) × (α → ℝ≥0) × (α → ℝ) → ℝ) (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (π.obs (U ω) (Y ω) u,
      fun k ↦ Real.toNNReal (π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k),
      fun k ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k)) P)
    (hzero : ∀ x b, ∫ ω, g (x, b, fun k ↦ Y ω k (b k)) ∂P = 0) :
    ∫ ω in (fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A,
      g (π.obs (U ω) (Y ω) u,
        fun k ↦ Real.toNNReal (π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k),
        fun k ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) ∂P = 0 := by
  have hPr := hM.isProbabilityMeasure
  obtain ⟨Vu, Ru, B, hVu, hRu, hB, _, hind, hlaw, hinc, hcoord⟩ := cell_freeze hM π i hiu hut hti
  obtain ⟨E, hE, hAE⟩ := measurableSet_preimage_of_coord (fun r hr ↦ by
    obtain ⟨Φr, hΦr, hEq⟩ := hcoord r hr
    exact (show (fun ω ↦ ((π.run (U ω) (Y ω)).1 r, (π.run (U ω) (Y ω)).2 r)) = Φr ∘ Vu from
      funext hEq) ▸ hΦr.comp (comap_measurable Vu)) hA
  obtain ⟨Φu, hΦu, hΦu_eq⟩ := hcoord u le_rfl
  have hA' : MeasurableSet ((fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A) :=
    (π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)) ((filtration α).le u A hA)
  set G : ((ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ))) × (α → C(ℝ≥0, ℝ)) → ℝ := fun p ↦
    E.indicator (fun _ ↦ (1 : ℝ)) p.1 * g ((Φu p.1).1, B p.1, fun k ↦ p.2 k (B p.1 k))
  have hGm : Measurable G := by
    refine ((measurable_const.indicator hE).comp measurable_fst).mul (hg.comp ?_)
    refine ((measurable_fst.comp (hΦu.comp measurable_fst)).prodMk
      ((hB.comp measurable_fst).prodMk (Measurable.of_eval fun k ↦ ?_)))
    have hp : Measurable fun p : ((ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ))) × (α → C(ℝ≥0, ℝ)) ↦
        (p.2 k, B p.1 k) :=
      ((measurable_pi_apply (a := k)).comp measurable_snd).prodMk
        (((measurable_pi_apply (a := k)).comp hB).comp measurable_fst)
    exact continuous_eval.measurable.comp hp
  have e : (fun ω ↦ ((fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A).indicator
      (fun ω ↦ g (π.obs (U ω) (Y ω) u,
        fun k ↦ Real.toNNReal (π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k),
        fun k ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k)) ω) = fun ω ↦ G (Vu ω, Ru ω) := by
    ext ω; rw [← hAE]
    by_cases hω : Vu ω ∈ E
    · simp only [Set.mem_preimage, hω, Set.indicator_of_mem, G, one_mul]
      have hd : (fun k ↦ π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) =
          fun k ↦ Ru ω k (B (Vu ω) k) := funext fun k ↦ (hinc ω k).1
      have hb : (fun k ↦ Real.toNNReal (π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k)) =
          B (Vu ω) := funext fun k ↦ by rw [(hinc ω k).2, Real.toNNReal_coe]
      have hxu : π.obs (U ω) (Y ω) u = (Φu (Vu ω)).1 := congrArg Prod.fst (hΦu_eq ω)
      rw [hd, hb, hxu]
    · simp [G, hω]
  have hprod : P.map (fun ω ↦ (Vu ω, Ru ω)) = (P.map Vu).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVu.aemeasurable hRu.aemeasurable).1 hind, hlaw]
  have hintG : Integrable G ((P.map Vu).prod (P.map Y)) := by
    rw [← hprod]
    exact (integrable_map_measure hGm.aestronglyMeasurable (hVu.prodMk hRu).aemeasurable).2
      (show Integrable (fun ω ↦ G (Vu ω, Ru ω)) P by rw [← e]; exact hint.indicator hA')
  rw [← integral_indicator hA', e, ← integral_map (hVu.prodMk hRu).aemeasurable
    hGm.aestronglyMeasurable, hprod, integral_prod G hintG]
  refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
  change ∫ y, G (v, y) ∂(P.map Y) = 0
  rw [integral_map (f := fun y ↦ G (v, y)) hM.measurable_Y.aemeasurable
    (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  simp only [G, integral_const_mul, hzero, mul_zero]

/-- Quadratic martingale set-integral identity inside a cell `t_i ≤ u ≤ t ≤ t_{i+1}`. -/
lemma setIntegral_cell_quad [DecidableEq α] (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (i : Fin π.grid.m) {u t : I} (hiu : π.grid.t i.castSucc ≤ u) (hut : u ≤ t)
    (hti : t ≤ π.grid.t i.succ) {A : Set (Omega α)} (hA : MeasurableSet[filtration α u] A)
    (k j : α) :
    ∫ ω in (fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A,
      ((π.obs (U ω) (Y ω) t k * π.obs (U ω) (Y ω) t j -
          if k = j then π.alloc (U ω) (Y ω) t k else 0) -
        (π.obs (U ω) (Y ω) u k * π.obs (U ω) (Y ω) u j -
          if k = j then π.alloc (U ω) (Y ω) u k else 0)) ∂P = 0 := by
  have hPr := hM.isProbabilityMeasure
  have hlin : ∀ a b, ∫ ω in (fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A,
      π.obs (U ω) (Y ω) u a * (π.obs (U ω) (Y ω) t b - π.obs (U ω) (Y ω) u b) ∂P = 0 := fun a b ↦
    setIntegral_cell_eq_zero hM π i hiu hut hti hA (fun p ↦ p.1 a * p.2.2 b)
      (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)))
      ((memLp_obs hM π u a).integrable_mul (memLp_obs_sub_cell hM π i hiu hut hti b))
      (fun _ c ↦ by simp only [integral_const_mul, (hM.brownian b).integral_eval (c b), mul_zero])
  have h1 : Integrable (fun ω ↦ (π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) *
      (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j) -
      if k = j then π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k else 0) P := by
    refine ((memLp_obs_sub_cell hM π i hiu hut hti k).integrable_mul
      (memLp_obs_sub_cell hM π i hiu hut hti j)).sub ?_
    split_ifs
    · exact (integrable_alloc_apply hM π t k).sub (integrable_alloc_apply hM π u k)
    · exact integrable_zero _ _ _
  have hq : ∫ ω in (fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A,
      ((π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) *
        (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j) -
        if k = j then π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k else 0) ∂P = 0 := by
    have hnn : ∀ ω, ((Real.toNNReal (π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k) : ℝ≥0) :
        ℝ) = π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k := fun ω ↦
      Real.coe_toNNReal _ (sub_nonneg.2 ((alloc_mem_allocations π (U ω) (Y ω)).1 k hut))
    have hgm : Measurable fun p : (α → ℝ) × (α → ℝ≥0) × (α → ℝ) ↦
        p.2.2 k * p.2.2 j - if k = j then (p.2.1 k : ℝ) else 0 := by
      refine (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).mul
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))).sub ?_
      split_ifs
      · exact measurable_subtypeVal.comp ((measurable_pi_apply k).comp
          (measurable_fst.comp measurable_snd))
      · exact measurable_const
    have hres := setIntegral_cell_eq_zero hM π i hiu hut hti hA _ hgm (by simpa only [hnn] using h1)
      fun _ c ↦ by
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          have hsq : Integrable (fun ω ↦ Y ω k (c k) * Y ω k (c k)) P :=
            (memLp_paths hM k _).integrable_mul (memLp_paths hM k _)
          rw [integral_sub hsq (integrable_const _),
            show (fun ω ↦ Y ω k (c k) * Y ω k (c k)) = fun ω ↦ Y ω k (c k) ^ 2 from by ext; ring,
            (hM.brownian k).integral_sq_eval (c k), integral_const, probReal_univ, one_smul,
            sub_self]
        · simp only [hkj, ↓reduceIte, sub_zero]
          exact integral_paths_mul_of_ne hM hkj (c k) (c j)
    simpa only [hnn] using hres
  have hdecomp : (fun ω ↦ (π.obs (U ω) (Y ω) t k * π.obs (U ω) (Y ω) t j -
          if k = j then π.alloc (U ω) (Y ω) t k else 0) -
        (π.obs (U ω) (Y ω) u k * π.obs (U ω) (Y ω) u j -
          if k = j then π.alloc (U ω) (Y ω) u k else 0)) =
      fun ω ↦ ((π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) *
          (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j) -
          if k = j then π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k else 0) +
        π.obs (U ω) (Y ω) u k * (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j) +
        π.obs (U ω) (Y ω) u j * (π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) := by
    ext ω; split_ifs <;> ring
  have h2 : Integrable (fun ω ↦ π.obs (U ω) (Y ω) u k *
      (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j)) P :=
    (memLp_obs hM π u k).integrable_mul (memLp_obs_sub_cell hM π i hiu hut hti j)
  have h3 : Integrable (fun ω ↦ π.obs (U ω) (Y ω) u j *
      (π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k)) P :=
    (memLp_obs hM π u j).integrable_mul (memLp_obs_sub_cell hM π i hiu hut hti k)
  have h12 : Integrable (fun ω ↦ ((π.obs (U ω) (Y ω) t k - π.obs (U ω) (Y ω) u k) *
        (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j) -
        if k = j then π.alloc (U ω) (Y ω) t k - π.alloc (U ω) (Y ω) u k else 0) +
      π.obs (U ω) (Y ω) u k * (π.obs (U ω) (Y ω) t j - π.obs (U ω) (Y ω) u j)) P := h1.add h2
  rw [hdecomp, integral_add h12.integrableOn h3.integrableOn,
    integral_add h1.integrableOn h2.integrableOn, hq, hlin k j, hlin j k, add_zero, add_zero]

/-- Chaining a set-integral equality across cells of a grid: if `f t = f u` on `Φ ⁻¹' A` whenever
`u, t` lie in one cell and `A ∈ 𝓕_u`, then the same holds for every `u ≤ t`. -/
lemma setIntegral_chain_cells {g : TimeGrid} {Φ : Ω → Omega α} {f : I → Omega α → ℝ}
    (hcell : ∀ (i : Fin g.m) (u t : I), g.t i.castSucc ≤ u → u ≤ t → t ≤ g.t i.succ →
      ∀ A, MeasurableSet[filtration α u] A →
        ∫ ω in Φ ⁻¹' A, f t (Φ ω) ∂P = ∫ ω in Φ ⁻¹' A, f u (Φ ω) ∂P)
    {u t : I} (hut : u ≤ t) {A : Set (Omega α)} (hA : MeasurableSet[filtration α u] A) :
    ∫ ω in Φ ⁻¹' A, f t (Φ ω) ∂P = ∫ ω in Φ ⁻¹' A, f u (Φ ω) ∂P := by
  set p : Fin (g.m + 1) → I := fun j ↦ max u (min t (g.t j))
  have hp0 : p 0 = u := by simp [p, g.t_zero]
  have hpm : p (Fin.last g.m) = t := by
    have ht1 : t ≤ (1 : I) := Subtype.coe_le_coe.1 t.property.2
    simp only [p, g.t_last, min_eq_left ht1, max_eq_right hut]
  rw [← hpm, ← hp0]
  suffices ∀ j : Fin (g.m + 1),
      ∫ ω in Φ ⁻¹' A, f (p j) (Φ ω) ∂P = ∫ ω in Φ ⁻¹' A, f (p 0) (Φ ω) ∂P from this (Fin.last g.m)
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have hstep : p i.castSucc ≤ p i.succ :=
      max_le_max_left _ (min_le_min_left _ (g.strictMono.monotone (Fin.castSucc_le_succ i)))
    by_cases h1 : t ≤ g.t i.castSucc
    · have : p i.succ = p i.castSucc := by
        have h1' := h1.trans (g.strictMono.monotone (Fin.castSucc_le_succ i))
        simp [p, min_eq_left h1, min_eq_left h1']
      rw [this]
    · by_cases h2 : g.t i.succ ≤ u
      · have : p i.succ = p i.castSucc := by
          have h2' := (g.strictMono.monotone (Fin.castSucc_le_succ i)).trans h2
          simp [p, max_eq_left ((min_le_right _ _).trans h2),
            max_eq_left ((min_le_right _ _).trans h2')]
        rw [this]
      · push Not at h1 h2
        exact hcell i (p i.castSucc) (p i.succ)
          (le_max_of_le_right (le_min h1.le le_rfl)) hstep (max_le h2.le (min_le_right _ _))
          A ((filtration α).mono (le_max_left u _) A hA)

end CellMartingale

/-- [INC-P001, Lemma `lem:g-disc`(b)] For every discrete policy `π`, the law `Q^π` of `(X, τ)`
under `ℙ_0` is a limit policy: `Q^π ∈ 𝒲`.

The proof follows Step 2 of the paper's proof: `π.alloc` is always an allocation and `X(0) = 0`
a.s., and inside each cell `[t_i, t_{i+1}]` the increments `X(t) - X(u)` are independent centered
Gaussians of variance `(t - u) p_{ik} = τ_k(t) - τ_k(u)` given `(U, X|_{[0, u]})` (by freezing
`Y^{(i)}` at `(u - t_i) p_i`), giving `X_k(t) ∈ L²(P)` and the martingale set-integral identities
for `X_k` and `X_k X_j - 1{k = j} τ_k` across cells (`martingale_map`). The hypothesis
`[Nontrivial α]` is not used (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem discrete_isLimitPolicy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (π.law P U Y) := by
  have hPr := hM.isProbabilityMeasure
  have hΦ : Measurable fun ω ↦ π.run (U ω) (Y ω) :=
    π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hMemX : ∀ t k, MemLp (fun ω ↦ π.obs (U ω) (Y ω) t k) 2 P := fun t k ↦ memLp_obs hM π t k
  refine ⟨⟨by rw [DiscretePolicy.law, Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · refine (ae_map_iff hΦ.aemeasurable (measurableSet_setOf_mem_allocations α)).2 ?_
    have h0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := ae_all_iff.2 fun k ↦ by
      filter_upwards [(hM.brownian k).eval_zero_ae_eq_zero] with ω hω; simpa using hω
    filter_upwards [h0] with ω hω
    refine ⟨?_, alloc_mem_allocations π (U ω) (Y ω)⟩
    ext k
    simp only [DiscretePolicy.run, DiscretePolicy.obs, DiscretePolicy.obsFrom,
      ContinuousMap.coe_mk, Pi.zero_apply]
    have h0' : π.allocFrom (π.props (U ω) (Y ω)) π.grid.m (0 : I) k = 0 := by
      simpa [DiscretePolicy.alloc] using congrFun (alloc_mem_allocations π (U ω) (Y ω)).2.1 k
    rw [h0', Real.toNNReal_zero, hω k]
  · refine martingale_map hΦ (fun t ↦ stronglyMeasurable_comp_coord
        (g := fun p : (α → ℝ) × (α → ℝ) ↦ p.1 k) (by fun_prop) t)
      (fun t ↦ (hMemX t k).integrable one_le_two) fun u t hut A hA ↦ ?_
    refine setIntegral_chain_cells (g := π.grid) (Φ := fun ω ↦ π.run (U ω) (Y ω))
      (f := fun s ω ↦ ω.1 s k) (fun i u' t' hiu' hu't' ht'i A' hA' ↦ ?_) hut hA
    have hsub := setIntegral_cell_eq_zero hM π i hiu' hu't' ht'i hA' (fun p ↦ p.2.2 k)
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      ((memLp_obs_sub_cell hM π i hiu' hu't' ht'i k).integrable one_le_two)
      (fun _ c ↦ (hM.brownian k).integral_eval (c k))
    rw [integral_sub ((hMemX t' k).integrable one_le_two).integrableOn
      ((hMemX u' k).integrable one_le_two).integrableOn, sub_eq_zero] at hsub
    exact hsub
  · have hint : ∀ t, Integrable (fun ω ↦ π.obs (U ω) (Y ω) t k * π.obs (U ω) (Y ω) t j -
        if k = j then π.alloc (U ω) (Y ω) t k else 0) P := fun t ↦ by
      refine ((hMemX t k).integrable_mul (hMemX t j)).sub ?_
      split_ifs
      · exact integrable_alloc_apply hM π t k
      · exact integrable_zero _ _ _
    refine martingale_map hΦ (fun t ↦ stronglyMeasurable_comp_coord
        (g := fun p : (α → ℝ) × (α → ℝ) ↦ p.1 k * p.1 j - if k = j then p.2 k else 0)
        (by split_ifs <;> fun_prop) t) hint fun u t hut A hA ↦ ?_
    refine setIntegral_chain_cells (g := π.grid) (Φ := fun ω ↦ π.run (U ω) (Y ω))
      (f := fun s ω ↦ ω.1 s k * ω.1 s j - if k = j then ω.2 s k else 0)
      (fun i u' t' hiu' hu't' ht'i A' hA' ↦ ?_) hut hA
    have hsub := setIntegral_cell_quad hM π i hiu' hu't' ht'i hA' k j
    rw [integral_sub (hint t').integrableOn (hint u').integrableOn, sub_eq_zero] at hsub
    exact hsub

end Incognita.P001
