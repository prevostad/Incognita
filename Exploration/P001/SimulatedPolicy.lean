/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.LimitPoliciesClosed
public import Incognita.P001.RiskSemicontinuous
public import Incognita.P001.Staircase
public import Incognita.StochasticBandits.LimitGameSim

/-! # P001, `lem:simW`: simulated policies are limit policies (draft)

A draft of the frozen statement `simulated_isLimitPolicy` [INC-P001, Lemma `lem:simW`], kept in
`Exploration/` until the measurability of the decisions of Step 2 is proved: **every lemma below
is proved except `exists_decisions_round`** (with `sorry`), and the frozen statement is proved from
it (`simulated_isLimitPolicy_of_exists`, whose type is the frozen one). When
`exists_decisions_round` is proved, these lemmas move to `Incognita/P001/` and the proof of the
frozen statement is `simulated_isLimitPolicy_of_exists`.

* Step 1 (`le_ceil_div_pow`, `tendsto_ceil_div_pow`, `ceil_div_pow_mono`,
  `sum_range_lengths_eq`): the marks rounded up to `2^{-m} ℕ`,
  `ϱ^{k,m}_j = ⌈2^m ϱ^k_j⌉ 2^{-m}`; the rounded round lengths `ℓ^m → ℓ`, and the rounds start and
  end on the grid (telescoping over the rounds of each arm).
* Step 2 (`exists_discrete_round`): a discrete policy `π^m` on the grid `(i 2^{-m})_i` whose
  allocation is, almost surely, the staircase path `Γ(A, ℓ^m)` (same arms `A`). Proved from
  `exists_decisions_round` (**not proved**: the arm `κ_i` that `Γ(A, ℓ^m)` runs at `t_i` is a Borel
  function of `U` and of the path observed up to `t_i`), by `exists_policy_of_decisions` (Borel
  decisions are the rules of a discrete policy) and `allocFrom_eq_staircase` (the allocation of
  the cell arms is the staircase path when the rounds start and end on the grid).
* Step 3 (`tendsto_run_of_alloc_eq_staircase`, `exists_discrete_tendsto_simRun`): by
  `lem:staircase` (`staircase_properties`), `sup_t ‖Γ(A, ℓ^m)(t) - Γ(A, ℓ)(t)‖_1 → 0` on the event
  `F` that all the marks are finite, and the observed path is a continuous function of the
  allocation, so the runs of `π^m` converge to the simulated run almost surely.
* Step 4 (`isLimitPolicy_map_of_tendsto_run`), in a general form: an almost sure limit of runs of
  discrete policies has a law in `𝒲` (`lem:g-disc`(b), closedness of `𝒲`), and its risk is
  `E_0[M_h φ_h(τ(1))]` (`lem:g-disc`(c), continuity of the risk on `𝒲`, Cameron–Martin on
  `[0, 1]`: `risk_eq_lintegral_mul_loss`, and dominated convergence).

What `exists_decisions_round` needs (the paper's Step 2). The combinatorics are proved:
`findGreatest_first_incomplete` shows that `κ_i` is the arm of the first round that is not complete
at `t_i` (`ϱ^k_{N_k(n)+1} ≤ τ^m_k(t_i)` fails), and `hist_eq_of_eq_pulled`,
`action_eq_of_eq_pulled` that the learner's actions up to that round only read the rewards of the
complete rounds. What remains is measurability, by induction on `i` over the finitely many arm
sequences `c` of the cells before `i` (own times `o_k(c) ∈ 2^{-m} ℕ`): the completion events
`{ϱ^k_j ≤ o_k}` and the rewards read are `𝒢^k_{o_k}`-measurable, hence Borel functions of `U` and of
`(Y_k(q ∧ o_k))_{q ∈ ℚ}` (Mathlib's `Measurable.exists_eq_measurable_comp`); and on the event that
the cells before `i` went to `c`, each `Y_k(q ∧ o_k)` is the observed path at a deterministic time.
Then `f_i(u, x) = φ_{c(u, x)}(u, …)`, with `c(u, x)` given by `f_0, …, f_{i-1}`.

## Main statements

* `Incognita.Exploration.P001.risk_eq_lintegral_mul_loss`: for a discrete policy,
  `r(π, h) = E_0[M_h φ_h(τ(1))]`, with `M_h = ∏_k exp(h_k Y_k(1) - h_k²/2)`.
* `Incognita.Exploration.P001.isLimitPolicy_map_of_tendsto_run`: Step 4.
* `Incognita.Exploration.P001.allocFrom_eq_staircase`, `exists_policy_of_decisions`: Step 2.
* `Incognita.Exploration.P001.exists_discrete_tendsto_simRun`: Steps 1–3.
* `Incognita.Exploration.P001.simulated_isLimitPolicy_of_exists`: the frozen statement, from
  `exists_decisions_round` (`sorry`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame Incognita.P001

section Stop

variable {α : Type*} [Fintype α]

/-- The observed path only reads each arm on `[0, 1]` when the allocation stays below `1`. -/
lemma obsFrom_stop_one (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) (n : ℕ)
    (hq : ∀ (s : I) k, π.allocFrom q n s k ≤ 1) :
    π.obsFrom (fun k ↦ (⟨fun s ↦ y k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ))) q n =
      π.obsFrom y q n := by
  ext s k
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
  rw [min_eq_left (Real.toNNReal_le_one.2 (hq s k))]

lemma propsUpTo_eq_zero (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) :
    ∀ N j, N ≤ j → π.propsUpTo u y N j = 0 := by
  intro N
  induction N with
  | zero => intro j _; rfl
  | succ N ih =>
    intro j hj
    simp only [DiscretePolicy.propsUpTo, show j ≠ N by omega, ↓reduceIte]
    exact ih j (by omega)

/-- The allocation of the first `n ≤ m` cells stays below `1`. -/
lemma allocFrom_props_le_one (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) {n : ℕ}
    (hn : n ≤ π.grid.m) (s : I) (k : α) : π.allocFrom (π.props u y) n s k ≤ 1 := by
  have hmono : π.allocFrom (π.props u y) n s k ≤ π.alloc u y s k := by
    simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
      fun j _ _ ↦ mul_nonneg (cellTime_nonneg _ _ _) (props_nonneg π u y j k)
  obtain ⟨hmon, h0, hsum⟩ := alloc_mem_allocations π u y
  have hnn : ∀ i, 0 ≤ π.alloc u y s i := fun i ↦ by
    have := hmon i (unitInterval.nonneg' (t := s))
    simpa [h0] using this
  calc π.allocFrom (π.props u y) n s k ≤ π.alloc u y s k := hmono
    _ ≤ ∑ i, π.alloc u y s i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ k)
    _ = s := hsum s
    _ ≤ 1 := s.property.2

/-- The proportions of a discrete policy only depend on the arms on `[0, 1]`. -/
lemma props_stop_one (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) :
    π.props u (fun k ↦ (⟨fun s ↦ y k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ))) = π.props u y := by
  set y₁ : α → C(ℝ≥0, ℝ) := fun k ↦ ⟨fun s ↦ y k (min s 1), by fun_prop⟩
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j π.grid.m with hj | hj
    · rw [props_of_lt π u y₁ hj, props_of_lt π u y hj,
        obsFrom_congr π y₁ (q' := π.props u y) fun i hi ↦ ih i hi,
        obsFrom_stop_one π y _ j fun s k ↦ allocFrom_props_le_one π u y hj.le s k]
    · simp only [DiscretePolicy.props]
      rw [propsUpTo_eq_zero π u y₁ _ j hj, propsUpTo_eq_zero π u y _ j hj]

/-- The run of a discrete policy only depends on the arms on `[0, 1]`. -/
lemma run_stop_one (π : DiscretePolicy α) (u : ℝ) (y : α → C(ℝ≥0, ℝ)) :
    π.run u (fun k ↦ (⟨fun s ↦ y k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ))) = π.run u y := by
  simp only [DiscretePolicy.run, DiscretePolicy.obs, DiscretePolicy.alloc, props_stop_one]
  rw [obsFrom_stop_one π y _ _ fun s k ↦ allocFrom_props_le_one π u y le_rfl s k]

end Stop

section CameronMartin

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [Fintype α] in
lemma measurable_stop_one :
    Measurable fun y : α → C(ℝ≥0, ℝ) ↦
      fun k ↦ (⟨fun s ↦ y k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
  measurable_stopPaths.comp (measurable_const.prodMk measurable_id)

omit [Fintype α] in
lemma measurable_drift_fun (h : α → ℝ) : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ drift α h y :=
  measurable_pi_continuousMap_of_eval fun k s ↦ measurable_const.add
    ((continuous_eval_const s).measurable.comp (measurable_pi_apply k))

/-- **Cameron–Martin on `[0, 1]`, with the randomization**: integrating `F(U, ·)` on the drifted
arms stopped at `1` is integrating `M_h F(U, ·)` on the arms stopped at `1`, where
`M_h = exp(∑_k h_k Y_k(1) - ½ ∑_k h_k²)`. -/
lemma lintegral_drift_stop_one (hM : IsStrongModel α P U Y) (h : α → ℝ)
    {F : ℝ × (α → C(ℝ≥0, ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (U ω, fun k ↦ (⟨fun s ↦ drift α h (Y ω) k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2)) *
        F (U ω, fun k ↦ (⟨fun s ↦ Y ω k (min s 1), by fun_prop⟩ : C(ℝ≥0, ℝ))) ∂P := by
  have hPr := hM.isProbabilityMeasure
  set stop : (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) :=
    fun y k ↦ ⟨fun s ↦ y k (min s 1), by fun_prop⟩ with hstop_def
  set add : (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) :=
    fun y k ↦ ⟨fun t ↦ y k t + h k * ((min t ((fun _ : α ↦ (1 : ℝ≥0)) k) : ℝ≥0) : ℝ),
      by fun_prop⟩ with hadd_def
  set dens : (α → C(ℝ≥0, ℝ)) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (∑ k, h k * y k ((fun _ : α ↦ (1 : ℝ≥0)) k) -
      (∑ k, h k ^ 2 * (((fun _ : α ↦ (1 : ℝ≥0)) k : ℝ≥0) : ℝ)) / 2)) with hdens_def
  have hstop : Measurable stop := measurable_stop_one
  have hadd : Measurable add :=
    measurable_pi_continuousMap_of_eval fun k t ↦
      ((continuous_eval_const t).measurable.comp (measurable_pi_apply k)).add_const _
  have hdens : Measurable dens :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((continuous_eval_const _).measurable.comp (measurable_pi_apply k))).sub_const _))
  have hcomp : ∀ y, stop (drift α h y) = stop (add y) := fun y ↦ by
    ext k t
    simp only [hstop_def, hadd_def, drift, ContinuousMap.coe_mk]
    rw [min_eq_left (min_le_right t 1)]
    ring
  have hind : P.map (fun ω ↦ (U ω, Y ω)) = (P.map U).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hM.measurable_U.aemeasurable
      hM.measurable_Y.aemeasurable).1 hM.indep
  have hUY : Measurable fun ω ↦ (U ω, Y ω) := hM.measurable_U.prodMk hM.measurable_Y
  have hG1 : Measurable fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦ F (p.1, stop (add p.2)) :=
    hF.comp (measurable_fst.prodMk (hstop.comp (hadd.comp measurable_snd)))
  have hG2 : Measurable fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦ dens p.2 * F (p.1, stop p.2) :=
    (hdens.comp measurable_snd).mul (hF.comp (measurable_fst.prodMk (hstop.comp measurable_snd)))
  have hP_Y : IsProbabilityMeasure (P.map Y) := inferInstance
  have hP_U : IsProbabilityMeasure (P.map U) := inferInstance
  -- the left side as an integral over the product of the laws
  have hL : ∫⁻ ω, F (U ω, stop (drift α h (Y ω))) ∂P =
      ∫⁻ u, ∫⁻ y, F (u, stop (add y)) ∂(P.map Y) ∂(P.map U) := by
    simp_rw [hcomp]
    rw [← lintegral_prod _ hG1.aemeasurable, ← hind, lintegral_map hG1 hUY]
  have hR : ∫⁻ ω, dens (Y ω) * F (U ω, stop (Y ω)) ∂P =
      ∫⁻ u, ∫⁻ y, dens y * F (u, stop y) ∂(P.map Y) ∂(P.map U) := by
    rw [← lintegral_prod _ hG2.aemeasurable, ← hind, lintegral_map hG2 hUY]
  have hinner : ∀ u, ∫⁻ y, F (u, stop (add y)) ∂(P.map Y) =
      ∫⁻ y, dens y * F (u, stop y) ∂(P.map Y) := fun u ↦ by
    have hFu : Measurable fun y ↦ F (u, stop y) := hF.comp (measurable_const.prodMk hstop)
    rw [← lintegral_map hFu hadd, map_add_mul_min_Y hM h fun _ ↦ 1,
      lintegral_withDensity_eq_lintegral_mul _ hdens hFu]
    rfl
  change ∫⁻ ω, F (U ω, stop (drift α h (Y ω))) ∂P = _
  rw [hL, lintegral_congr hinner, ← hR]
  refine lintegral_congr fun ω ↦ ?_
  simp only [hdens_def, NNReal.coe_one, mul_one]
  rfl

/-- For a discrete policy, `r(π, h) = E_0[M_h φ_h(τ(1))]` with
`M_h = ∏_k exp(h_k Y_k(1) - h_k²/2)`: the risk under `ℙ_h` read under `ℙ_0` by Cameron–Martin
on `[0, 1]` (the run only reads the arms on `[0, 1]`, `run_stop_one`). -/
lemma risk_eq_lintegral_mul_loss (hM : IsStrongModel α P U Y)
    (π : DiscretePolicy α) (h : α → ℝ) :
    π.risk P U Y h = ∫⁻ ω, ENNReal.ofReal ((∏ k, Real.exp (h k * Y ω k 1 - h k ^ 2 / 2)) *
      loss α h (π.run (U ω) (Y ω))) ∂P := by
  have hlc : Continuous (loss α h) := by unfold loss; fun_prop
  have hF : Measurable fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦ ENNReal.ofReal (loss α h (π.run p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (hlc.measurable.comp π.measurable_run)
  have h1 := lintegral_drift_stop_one hM h hF
  simp only [run_stop_one] at h1
  rw [DiscretePolicy.risk, h1]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, Finset.sum_sub_distrib,
    Finset.sum_div]

end CameronMartin

section Limit

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **Step 4 of [INC-P001, Lemma `lem:simW`]**, in general: if the runs of discrete policies `π m`
converge almost surely to `G`, then the law of `G` is a limit policy (`lem:g-disc`(b) and the
closedness of `𝒲`) and its risk is `E_0[M_h φ_h(G)]` (`lem:g-disc`(c), the continuity of the risk
on `𝒲`, and dominated convergence). -/
lemma isLimitPolicy_map_of_tendsto_run (hM : IsStrongModel α P U Y) (π : ℕ → DiscretePolicy α)
    (G : Ω → Omega α)
    (hG : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (π m).run (U ω) (Y ω)) atTop (𝓝 (G ω))) :
    IsLimitPolicy α (P.map G) ∧ ∀ h : α → ℝ, risk α (P.map G) h =
      ∫⁻ ω, ENNReal.ofReal ((∏ k, Real.exp (h k * Y ω k 1 - h k ^ 2 / 2)) *
        loss α h (G ω)) ∂P := by
  have hPr := hM.isProbabilityMeasure
  have hrun : ∀ m, Measurable fun ω ↦ (π m).run (U ω) (Y ω) := fun m ↦
    (π m).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hGm : AEMeasurable G P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun m ↦ (hrun m).aemeasurable) hG
  let Qs : ℕ → ProbabilityMeasure (Omega α) := fun m ↦
    ⟨(π m).law P U Y, by rw [DiscretePolicy.law]; infer_instance⟩
  let Q : ProbabilityMeasure (Omega α) := ⟨P.map G, inferInstance⟩
  have hQs : ∀ m, IsLimitPolicy α (Qs m : Measure (Omega α)) := fun m ↦
    discrete_isLimitPolicy P U Y hM (π m)
  -- the laws converge weakly
  have htend : Tendsto Qs atTop (𝓝 Q) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_
    change Tendsto (fun m ↦ ∫ ω, φ ω ∂(P.map fun ω ↦ (π m).run (U ω) (Y ω))) atTop
      (𝓝 (∫ ω, φ ω ∂(P.map G)))
    simp_rw [integral_map (hrun _).aemeasurable φ.continuous.aestronglyMeasurable]
    rw [integral_map hGm φ.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun m ↦ (φ.continuous.measurable.comp (hrun m)).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun ω ↦ φ.norm_coe_le_norm _) ?_
    filter_upwards [hG] with ω hω using (φ.continuous.tendsto _).comp hω
  have hQ : IsLimitPolicy α (Q : Measure (Omega α)) := isLimitPolicy_of_tendsto htend hQs
  refine ⟨hQ, fun h ↦ ?_⟩
  -- the risks converge
  have hr : Tendsto (fun m ↦ risk α (Qs m : Measure (Omega α)) h) atTop
      (𝓝 (risk α (Q : Measure (Omega α)) h)) :=
    (continuousOn_risk_left h Q hQ).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hQs⟩)
  -- the risks of the discrete policies, read under `ℙ_0`
  set Mh : Ω → ℝ := fun ω ↦ ∏ k, Real.exp (h k * Y ω k 1 - h k ^ 2 / 2) with hMh
  have hMh_nn : ∀ ω, 0 ≤ Mh ω := fun ω ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le
  have hMh_m : Measurable Mh := Finset.measurable_prod _ fun k _ ↦ Real.measurable_exp.comp
    ((measurable_const.mul ((continuous_eval_const 1).measurable.comp
      ((measurable_pi_apply k).comp hM.measurable_Y))).sub_const _)
  have hrisk : ∀ m, risk α (Qs m : Measure (Omega α)) h =
      ∫⁻ ω, ENNReal.ofReal (Mh ω * loss α h ((π m).run (U ω) (Y ω))) ∂P := fun m ↦ by
    rw [← risk_eq_lintegral_mul_loss hM (π m) h]
    exact ((discrete_likelihood P U Y hM (π m) h).2.2).symm
  -- dominated convergence: `0 ≤ φ_h ≤ C` on the allocations
  set C : ℝ := ∑ k, ((⨆ i, h i) - h k) with hC
  have hloss_le : ∀ m ω, loss α h ((π m).run (U ω) (Y ω)) ≤ C := fun m ω ↦ by
    obtain ⟨hmon, h0, hsum⟩ := alloc_mem_allocations (π m) (U ω) (Y ω)
    have hnn : ∀ i, 0 ≤ (π m).alloc (U ω) (Y ω) 1 i := fun i ↦ by
      simpa [h0] using hmon i (unitInterval.nonneg' (t := 1))
    have hle1 : ∀ i, (π m).alloc (U ω) (Y ω) 1 i ≤ 1 := fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
      rw [hsum 1] at this
      simpa using this
    simp only [loss, DiscretePolicy.run, hC]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : 0 ≤ (⨆ i, h i) - h k := sub_nonneg.2 (le_ciSup (Finite.bddAbove_range h) k)
    calc ((⨆ i, h i) - h k) * (π m).alloc (U ω) (Y ω) 1 k ≤ ((⨆ i, h i) - h k) * 1 :=
          mul_le_mul_of_nonneg_left (hle1 k) hk
      _ = _ := mul_one _
  have hlossc : Continuous (loss α h) := by unfold loss; fun_prop
  have hlim : Tendsto (fun m ↦ ∫⁻ ω, ENNReal.ofReal (Mh ω * loss α h ((π m).run (U ω) (Y ω))) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (Mh ω * loss α h (G ω)) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal (Mh ω * C))
      (fun m ↦ ENNReal.measurable_ofReal.comp (hMh_m.mul (hlossc.measurable.comp (hrun m))))
      (fun m ↦ ae_of_all _ fun ω ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hloss_le m ω) (hMh_nn ω))) ?_ ?_
    · have h1 := lintegral_exp_cell_eq_one hM h fun _ ↦ 1
      have heq : ∀ ω, ENNReal.ofReal (Mh ω * C) = ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp (∑ k, h k * Y ω k ((fun _ : α ↦ (1 : ℝ≥0)) k) -
            (∑ k, h k ^ 2 * (((fun _ : α ↦ (1 : ℝ≥0)) k : ℝ≥0) : ℝ)) / 2)) := fun ω ↦ by
        rw [mul_comm, ENNReal.ofReal_mul' (hMh_nn ω)]
        congr 2
        simp only [hMh, NNReal.coe_one, mul_one]
        rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_div]
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [hG] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (((hlossc.tendsto _).comp hω).const_mul (Mh ω))
  simp_rw [hrisk] at hr
  exact tendsto_nhds_unique hr hlim

end Limit

section Staircase

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **Step 3 of [INC-P001, Lemma `lem:simW`]**, for one path: if the allocations of discrete
policies `π m` are the staircase paths `Γ(a, ℓ^m)` and `ℓ^m → ℓ`, then their runs converge to
`(y ∘ τ, τ)` for `τ = Γ(a, ℓ)` (`lem:staircase`: `Γ` is `2`-Lipschitz in the lengths, uniformly in
time; the observed path is a continuous function of the allocation). -/
lemma tendsto_run_of_alloc_eq_staircase {T : ℕ} (hT : 1 ≤ T) (a : Fin (T + 1) → α)
    {ℓ : Fin T → ℝ} (hℓ : ∀ r, 0 ≤ ℓ r) {ℓm : ℕ → Fin T → ℝ} (hℓm : ∀ m r, 0 ≤ ℓm m r)
    (hlim : ∀ r, Tendsto (fun m ↦ ℓm m r) atTop (𝓝 (ℓ r))) (π : ℕ → DiscretePolicy α) (u : ℝ)
    (y : α → C(ℝ≥0, ℝ)) (hπ : ∀ m (t : I), (π m).alloc u y t = staircase a (ℓm m) t)
    (τ : C(I, α → ℝ)) (hτ : ∀ t : I, τ t = staircase a ℓ t) :
    Tendsto (fun m ↦ (π m).run u y) atTop
      (𝓝 (⟨fun t k ↦ y k (Real.toNNReal (τ t k)), by
          refine continuous_pi fun k ↦ (y k).continuous.comp ?_
          exact continuous_real_toNNReal.comp ((continuous_apply k).comp τ.continuous)⟩, τ)) := by
  -- the observed path as a continuous function of the allocation
  let g : C(α → ℝ, α → ℝ) := ⟨fun v k ↦ y k (Real.toNNReal (v k)), by
    refine continuous_pi fun k ↦ (y k).continuous.comp ?_
    exact continuous_real_toNNReal.comp (continuous_apply k)⟩
  have hobs : ∀ m, (π m).obs u y = g.comp ((π m).alloc u y) := fun m ↦ by
    ext t k
    rfl
  -- the allocations converge uniformly
  have halloc : Tendsto (fun m ↦ (π m).alloc u y) atTop (𝓝 τ) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    have hsum : Tendsto (fun m ↦ 2 * ∑ r, |ℓm m r - ℓ r|) atTop (𝓝 0) := by
      have : Tendsto (fun m ↦ 2 * ∑ r, |ℓm m r - ℓ r|) atTop (𝓝 (2 * ∑ r : Fin T, |ℓ r - ℓ r|)) :=
        (tendsto_finsetSum _ fun r _ ↦ ((hlim r).sub tendsto_const_nhds).abs).const_mul 2
      simpa using this
    filter_upwards [(tendsto_order.1 hsum).2 ε hε] with m hm t
    rw [hπ m t, hτ t]
    refine lt_of_le_of_lt ?_ hm
    have hst := (staircase_properties T hT a ℓ hℓ).2.2.2.2 (ℓm m) (hℓm m) t t.property.1
    refine (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_
    calc dist (staircase a ℓ t k) (staircase a (ℓm m) t k)
        ≤ ∑ k, |staircase a ℓ t k - staircase a (ℓm m) t k| :=
          Finset.single_le_sum (f := fun k ↦ |staircase a ℓ t k - staircase a (ℓm m) t k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      _ ≤ 2 * ∑ r, |ℓ r - ℓm m r| := hst
      _ = 2 * ∑ r, |ℓm m r - ℓ r| := by simp_rw [abs_sub_comm]
  have hrun : ∀ m, (π m).run u y = (g.comp ((π m).alloc u y), (π m).alloc u y) := fun m ↦ by
    rw [DiscretePolicy.run, hobs]
  simp_rw [hrun]
  exact ((ContinuousMap.continuous_postcomp g).tendsto τ |>.comp halloc).prodMk_nhds halloc

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- On the uniform grid, `t_j = j / N` for `j ≤ N`. -/
lemma time_uniform {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) :
    (TimeGrid.uniform N hN).time j = j / N := by
  simp [TimeGrid.time, TimeGrid.uniform, min_eq_left hj]

/-- **The allocation of the cell arms is the staircase path** (Step 2 of [INC-P001, Lemma
`lem:simW`], second part): on the uniform grid `(j / N)_j`, if the rounds of a staircase path
start and end on the grid, the policy that gives the cell `j` to the arm that the staircase path
runs at `t_j` has the staircase path as allocation. -/
lemma allocFrom_eq_staircase {N : ℕ} (hN : 0 < N) (π : DiscretePolicy α)
    (hπ : π.grid = TimeGrid.uniform N hN) {T : ℕ} (hT : 1 ≤ T) (a : Fin (T + 1) → α)
    (ℓ : Fin T → ℝ) (hℓ : ∀ r, 0 ≤ ℓ r)
    (hgrid : ∀ n ≤ T, ∃ c : ℕ, ∑ r : Fin T with r.val < n, ℓ r = c / N) (t : I) :
    π.allocFrom (fun j ↦ Pi.single (a ⟨Nat.findGreatest
        (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (j : ℝ) / N) T,
        Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1) N t = staircase a ℓ t := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℕ → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r with hs_def
  set a' : ℕ → α := fun n ↦ if h : n < T + 1 then a ⟨n, h⟩ else a 0 with ha'
  have ha'_eq : ∀ n (h : n < T + 1), a ⟨n, h⟩ = a' n := fun n h ↦ by
    simp only [ha']
    rw [dite_eq_left h]
  set FG : ℝ → ℕ := fun t ↦ Nat.findGreatest (fun n ↦ s n ≤ t) T with hFG
  set W : ℕ → α → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r • Pi.single (a r.castSucc) 1
    with hW
  set κ : ℕ → α := fun j ↦ a' (FG ((j : ℝ) / N)) with hκ
  have hq : (fun j : ℕ ↦ (Pi.single (a ⟨Nat.findGreatest
        (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (j : ℝ) / N) T,
        Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1 : α → ℝ)) =
      fun j ↦ (Pi.single (κ j) 1 : α → ℝ) := by
    funext j
    rw [ha'_eq]
  rw [hq]
  have hstair : ∀ t, staircase a ℓ t = W (FG t) + (t - s (FG t)) • Pi.single (a' (FG t)) 1 :=
    fun t ↦ by
      simp only [staircase]
      rw [ha'_eq]
  -- the partial sums are on the grid
  have hs : ∀ n, ∃ c : ℕ, s n = c / N := fun n ↦ by
    rcases le_or_gt n T with hn | hn
    · exact hgrid n hn
    · obtain ⟨c, hc⟩ := hgrid T le_rfl
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr (Finset.filter_congr fun r _ ↦ ?_) fun _ _ ↦ rfl
      have := r.isLt
      constructor <;> intro <;> omega
  -- inside a cell, the staircase path runs one arm
  have hkey : ∀ i : ℕ, ∀ t : ℝ, (i : ℝ) / N ≤ t → t < ((i : ℝ) + 1) / N →
      ∀ n, (s n ≤ t ↔ s n ≤ (i : ℝ) / N) := by
    intro i t h1 h2 n
    obtain ⟨c, hc⟩ := hs n
    rw [hc]
    refine ⟨fun h ↦ ?_, fun h ↦ h.trans h1⟩
    have h3 : (c : ℝ) / N < ((i : ℝ) + 1) / N := h.trans_lt h2
    rw [div_lt_div_iff_of_pos_right hNpos] at h3
    have h4 : c < i + 1 := by exact_mod_cast h3
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 h4) hNpos.le
  have hcell : ∀ i : ℕ, ∀ t : ℝ, (i : ℝ) / N ≤ t → t < ((i : ℝ) + 1) / N →
      staircase a ℓ t = staircase a ℓ ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1 := by
    intro i t h1 h2
    have hFGeq : FG t = FG ((i : ℝ) / N) := by
      simp only [hFG, hkey i t h1 h2]
    rw [hstair t, hstair ((i : ℝ) / N), hFGeq, add_assoc, ← add_smul]
    congr 2
    ring
  -- the allocation of the policy inside a cell
  set G : ℝ → α → ℝ := fun t ↦ π.allocFrom (fun j ↦ Pi.single (κ j) 1) N t with hGdef
  have hG : ∀ i < N, ∀ t : ℝ, (i : ℝ) / N ≤ t → t ≤ ((i : ℝ) + 1) / N →
      G t = G ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1 := by
    intro i hi t h1 h2
    have hterm : ∀ j ∈ Finset.range N,
        π.grid.cellTime j t • (Pi.single (κ j) 1 : α → ℝ) =
          π.grid.cellTime j ((i : ℝ) / N) • Pi.single (κ j) 1 +
            if j = i then (t - (i : ℝ) / N) • Pi.single (κ i) 1 else 0 := by
      intro j hj
      have hjN : j < N := Finset.mem_range.1 hj
      have htj : π.grid.time j = j / N := by rw [hπ]; exact time_uniform hN hjN.le
      have htj1 : π.grid.time (j + 1) = ((j : ℝ) + 1) / N := by
        rw [hπ, time_uniform hN hjN]
        push_cast
        ring
      rcases lt_trichotomy j i with hji | rfl | hji
      · have hle : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji) hNpos.le
        rw [cellTime_of_ge _ (by rw [htj1]; exact hle.trans h1),
          cellTime_of_ge _ (by rw [htj1]; exact hle), ite_eq_right hji.ne, add_zero]
      · rw [cellTime_of_mem _ (by rw [htj]; exact h1) (by rw [htj1]; exact h2),
          cellTime_of_le _ (by rw [htj]), htj, ite_eq_left rfl, zero_smul, zero_add]
      · have hle : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji) hNpos.le
        have hle' : (i : ℝ) / N ≤ (j : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji.le) hNpos.le
        rw [cellTime_of_le _ (by rw [htj]; exact h2.trans hle),
          cellTime_of_le _ (by rw [htj]; exact hle'), ite_eq_right hji.ne', add_zero]
    simp only [hGdef, DiscretePolicy.allocFrom]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 hi)]
  -- at the time `0`
  have hF0 : staircase a ℓ 0 = 0 := by
    obtain ⟨τ, hτ, hτeq⟩ := (staircase_properties T hT a ℓ hℓ).2.2.2.1
    have h := hτeq 0
    rw [hτ.2.1] at h
    simpa using h.symm
  have hG0 : G 0 = 0 := by
    simp only [hGdef, DiscretePolicy.allocFrom]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [cellTime_of_le _ (by simp only [TimeGrid.time]; exact (π.grid.t _).property.1), zero_smul]
  -- at the decision times
  have hpts : ∀ i ≤ N, G ((i : ℝ) / N) = staircase a ℓ ((i : ℝ) / N) := by
    intro i
    induction i with
    | zero => intro _; simp [hG0, hF0]
    | succ i ih =>
      intro hi
      have hiN : i < N := hi
      have hlt : (i : ℝ) / N < ((i : ℝ) + 1) / N :=
        div_lt_div_of_pos_right (by linarith) hNpos
      have hcast : ((i + 1 : ℕ) : ℝ) / N = ((i : ℝ) + 1) / N := by push_cast; ring
      rw [hcast, hG i hiN _ hlt.le le_rfl, ih hiN.le]
      -- the staircase path at the end of the cell, by continuity
      have hcont : ContinuousOn (staircase a ℓ) (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :=
        (staircase_properties T hT a ℓ hℓ).1.mono fun x hx ↦
          (div_nonneg (Nat.cast_nonneg _) hNpos.le).trans hx.1
      have hEq : Set.EqOn (staircase a ℓ)
          (fun t ↦ staircase a ℓ ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1)
          (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :=
        Set.EqOn.of_subset_closure
          (s := Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)) (fun t ht ↦ hcell i t ht.1 ht.2) hcont
          (by fun_prop) Set.Ico_subset_Icc_self (by rw [closure_Ico hlt.ne])
      exact (hEq ⟨hlt.le, le_rfl⟩).symm
  -- every time
  rcases eq_or_lt_of_le t.property.2 with h1 | h1
  · have hN1 : (t : ℝ) = (N : ℝ) / N := by rw [h1, div_self hNpos.ne']
    rw [hN1]
    exact hpts N le_rfl
  · set i := ⌊(t : ℝ) * N⌋₊ with hi
    have ht0 : 0 ≤ (t : ℝ) * N := mul_nonneg t.property.1 hNpos.le
    have hi1 : (i : ℝ) / N ≤ t := by
      rw [div_le_iff₀ hNpos]
      exact Nat.floor_le ht0
    have hi2 : (t : ℝ) < ((i : ℝ) + 1) / N := by
      rw [lt_div_iff₀ hNpos]
      exact Nat.lt_floor_add_one _
    have hiN : i < N := by
      have : (i : ℝ) < N := (Nat.floor_le ht0).trans_lt (by nlinarith)
      exact_mod_cast this
    change G t = _
    rw [hG i hiN t hi1 hi2.le, hpts i hiN.le, ← hcell i t hi1 hi2]

end Staircase

section Simulated

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω]

/-- The marks rounded up to `2^{-m} ℕ`: `x ≤ ⌈2^m x⌉ 2^{-m} ≤ x + 2^{-m}` (Step 1 of [INC-P001,
Lemma `lem:simW`]). -/
lemma le_ceil_div_pow (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (⌈(2 : ℝ) ^ m * x⌉₊ : ℝ) / 2 ^ m ∧ (⌈(2 : ℝ) ^ m * x⌉₊ : ℝ) / 2 ^ m ≤ x + (1 / 2) ^ m := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · rw [le_div_iff₀ h2, mul_comm]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ h2, add_mul, one_div_pow, one_div, inv_mul_cancel₀ h2.ne', mul_comm x]
    exact (Nat.ceil_lt_add_one (by positivity)).le

lemma tendsto_ceil_div_pow {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ ↦ (⌈(2 : ℝ) ^ m * x⌉₊ : ℝ) / 2 ^ m) atTop (𝓝 x) := by
  have hup : Tendsto (fun m : ℕ ↦ x + (1 / 2 : ℝ) ^ m) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun m ↦ (le_ceil_div_pow m hx).1) fun m ↦ (le_ceil_div_pow m hx).2

lemma ceil_div_pow_mono (m : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    (⌈(2 : ℝ) ^ m * x⌉₊ : ℝ) / 2 ^ m ≤ (⌈(2 : ℝ) ^ m * y⌉₊ : ℝ) / 2 ^ m := by
  gcongr

/-! ### Step 2: the pieces that do not need the measurability of the decisions -/

omit [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The observed path `obsFrom` only depends on the grid of the policy. -/
lemma obsFrom_eq_of_grid_eq {π π' : DiscretePolicy α} (h : π.grid = π'.grid)
    (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) (n : ℕ) : π.obsFrom y q n = π'.obsFrom y q n := by
  ext s k
  simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, h]

omit [Nontrivial α] [MeasurableSpace Ω] in
/-- **Realization of Borel decisions** (Step 2 of [INC-P001, Lemma `lem:simW`], first part): if
the arm `κ_i` given to the cell `i` is, on a set `S`, a Borel function `f_i` of `U` and of the path
observed up to `t_i` under the allocation of the arms `κ_0, …, κ_{i-1}`, then a discrete policy
gives the cell `i` to `κ_i` on `S` (its rule is `e_{f_i}`). -/
lemma exists_policy_of_decisions (π₀ : DiscretePolicy α) (κ : ℕ → Ω → α)
    (f : Fin π₀.grid.m → ℝ × C(I, α → ℝ) → α) (hf : ∀ i, Measurable (f i))
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (S : Set Ω)
    (hS : ∀ ω ∈ S, ∀ i : Fin π₀.grid.m,
      κ i ω = f i (U ω, π₀.obsFrom (Y ω) (fun j ↦ Pi.single (κ j ω) 1) i)) :
    ∃ π : DiscretePolicy α, π.grid = π₀.grid ∧ ∀ ω ∈ S, ∀ j < π.grid.m,
      π.props (U ω) (Y ω) j = Pi.single (κ j ω) 1 := by
  let π : DiscretePolicy α :=
    { grid := π₀.grid
      rule := fun i z ↦ Pi.single (f i z) 1
      measurable_rule := fun i ↦ (measurable_of_finite (fun a : α ↦ (Pi.single a 1 : α → ℝ))).comp
        (hf i)
      rule_mem := fun i z ↦ LMLExplore.mem_simplex_iff.2 ⟨fun k ↦ by
          by_cases hk : k = f i z
          · simp [hk]
          · simp [hk], by simp⟩ }
  refine ⟨π, rfl, fun ω hω j ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [props_of_lt π (U ω) (Y ω) hj]
    change Pi.single (f ⟨j, hj⟩ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) j)) 1 = _
    rw [obsFrom_congr π (Y ω) (q' := fun j ↦ Pi.single (κ j ω) 1) fun i hi ↦ ih i hi (hi.trans hj)]
    exact congrArg (fun a : α ↦ (Pi.single a 1 : α → ℝ)) (hS ω hω ⟨j, hj⟩).symm

omit [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Telescoping** (Step 1 of [INC-P001, Lemma `lem:simW`]): the round `r` runs the arm `A_r`
from its mark number `N_{A_r}(r)` to the next one, so the rounds before `n` last
`∑_k ρ(k, N_k(n))` in total, for any marks `ρ` with `ρ(k, 0) = 0`. -/
lemma sum_range_lengths_eq [Fintype α] {X : Type*} (A : ℕ → X → α) (x : X) (ρ : α → ℕ → ℝ)
    (hρ0 : ∀ k, ρ k 0 = 0) (n : ℕ) :
    ∑ r ∈ Finset.range n, (ρ (A r x) (Learning.pullCount A (A r x) r x + 1) -
        ρ (A r x) (Learning.pullCount A (A r x) r x)) =
      ∑ k, ρ k (Learning.pullCount A k n x) := by
  induction n with
  | zero => simp [hρ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : ∀ k, ρ k (Learning.pullCount A k (n + 1) x) = ρ k (Learning.pullCount A k n x) +
        if A n x = k then ρ k (Learning.pullCount A k n x + 1) - ρ k (Learning.pullCount A k n x)
        else 0 := fun k ↦ by
      rw [Learning.pullCount_add_one]
      split_ifs <;> simp
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma sum_fin_filter_lt {T n : ℕ} (hn : n ≤ T) (f : ℕ → ℝ) :
    ∑ r : Fin T with r.val < n, f r = ∑ r ∈ Finset.range n, f r := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun r ↦ if r < n then f r else 0) T,
    ← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-! ### Step 2: the arm of a cell is the arm of the first incomplete round -/

omit [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Telescoping for one arm**: the rounds of the arm `k` before `n` last `ρ(k, N_k(n))` in
total. -/
lemma sum_range_lengths_arm [DecidableEq α] {X : Type*} (A : ℕ → X → α) (x : X)
    (ρ : α → ℕ → ℝ) (hρ0 : ∀ k, ρ k 0 = 0) (k : α) (n : ℕ) :
    ∑ r ∈ Finset.range n, (if A r x = k then ρ k (Learning.pullCount A k r x + 1) -
        ρ k (Learning.pullCount A k r x) else 0) = ρ k (Learning.pullCount A k n x) := by
  induction n with
  | zero => simp [hρ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Learning.pullCount_add_one]
    split_ifs <;> simp

omit [Fintype α] [Nontrivial α] [MeasurableSingletonClass α] in
/-- **The arm of the staircase path at a decision time is the arm of the first incomplete round**
(Step 2 of [INC-P001, Lemma `lem:simW`]): with the marks `ϱ` rounded up to `2^{-m} ℕ` (here
`1/N ℕ`), let `n_i` be the round that the staircase path `Γ(A, ℓ^m)` runs at `t_i = i/N` and `o`
its own times there. Every round before `n_i` is complete (`ϱ^k_{N_k(n)+1} ≤ o_k` for its arm
`k`), and the round `n_i`, if `n_i < T`, is not. -/
lemma findGreatest_first_incomplete [StandardBorelSpace α] [Nonempty α] {N : ℕ} (hN : 0 < N)
    {T : ℕ} (alg : Learning.Algorithm Unit α ℝ) (x : Bandits.ArrayModel.ProbSpace α ℝ)
    (ϱr : α → ℕ → ℝ) (hϱr0 : ∀ k, ϱr k 0 = 0) (hϱr_nonneg : ∀ k j, 0 ≤ ϱr k j)
    (hϱr_mono : ∀ k j, j < T → ϱr k j ≤ ϱr k (j + 1))
    (a : Fin (T + 1) → α)
    (ha : ∀ n (hn : n < T), a ⟨n, by omega⟩ = Bandits.ArrayModel.action alg n x)
    (ℓ : Fin T → ℝ) (hℓ : ∀ n : Fin T, ℓ n =
      (⌈(N : ℝ) * ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount
        (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg n x) n x + 1)⌉₊ : ℝ) / N -
      (⌈(N : ℝ) * ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount
        (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg n x) n x)⌉₊ : ℝ) / N)
    (i : ℕ) :
    (∀ n < Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T,
      ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount (Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg n x) n x + 1) ≤
        staircase a ℓ ((i : ℝ) / N) (Bandits.ArrayModel.action alg n x)) ∧
    (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T < T →
      ¬ ϱr (Bandits.ArrayModel.action alg
          (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)
          (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg
            (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)
            (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x + 1) ≤
        staircase a ℓ ((i : ℝ) / N) (Bandits.ArrayModel.action alg
          (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set Act : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → α := Bandits.ArrayModel.action alg with hAct
  set pc : α → ℕ → ℕ := fun k n ↦ Learning.pullCount Act k n x with hpc
  set ρ : α → ℕ → ℝ := fun k j ↦ (⌈(N : ℝ) * ϱr k j⌉₊ : ℝ) / N with hρ
  have hρ0 : ∀ k, ρ k 0 = 0 := fun k ↦ by simp [hρ, hϱr0]
  have hρ_ge : ∀ k j, ϱr k j ≤ ρ k j := fun k j ↦ by
    rw [hρ, le_div_iff₀ hNpos, mul_comm]
    exact Nat.le_ceil _
  have hρ_mono : ∀ k j j', j ≤ j' → j' ≤ T → ρ k j ≤ ρ k j' := by
    intro k j j' hjj' hj'
    induction j', hjj' using Nat.le_induction with
    | base => exact le_rfl
    | succ j' hj ih =>
      refine (ih (by omega)).trans ?_
      simp only [hρ]
      gcongr
      exact hϱr_mono k j' (by omega)
  set t : ℝ := (i : ℝ) / N with ht
  have ht0 : 0 ≤ t := by positivity
  set s : ℕ → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r with hs
  set ni := Nat.findGreatest (fun n ↦ s n ≤ t) T with hni
  have hniT : ni ≤ T := Nat.findGreatest_le T
  have hℓ_nonneg : ∀ r, 0 ≤ ℓ r := fun r ↦ by
    rw [hℓ r, sub_nonneg]
    exact hρ_mono _ _ _ (Nat.le_succ _)
      ((Learning.pullCount_le (A := Act) _ _ _).trans_lt r.isLt)
  -- the partial sums: `s n = ∑_k ρ(k, N_k(n))`, and per arm
  have hsum : ∀ n ≤ T, s n = ∑ r ∈ Finset.range n, (ρ (Act r x) (pc (Act r x) r + 1) -
      ρ (Act r x) (pc (Act r x) r)) := fun n hn ↦ by
    rw [← sum_fin_filter_lt hn
      (fun r ↦ ρ (Act r x) (pc (Act r x) r + 1) - ρ (Act r x) (pc (Act r x) r))]
    exact Finset.sum_congr rfl fun r _ ↦ hℓ r
  have hs_mono : Monotone s := fun n n' h ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr ↦ by
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans_le h⟩)
    fun r _ _ ↦ hℓ_nonneg r
  have hs_ni : s ni ≤ t :=
    Nat.findGreatest_spec (P := fun n ↦ s n ≤ t) (Nat.zero_le _) (by simp [hs, ht0])
  -- the own times at `t`
  have hown : ∀ k, staircase a ℓ t k =
      ρ k (pc k ni) + if a ⟨ni, by omega⟩ = k then t - s ni else 0 := by
    intro k
    have e1 : staircase a ℓ t = (∑ r : Fin T with r.val < ni, ℓ r • Pi.single (a r.castSucc) 1) +
        (t - s ni) • Pi.single (a ⟨ni, by omega⟩) 1 := rfl
    rw [e1, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · have e2 : ∀ r : Fin T, (ℓ r • (Pi.single (a r.castSucc) 1 : α → ℝ)) k =
          if Act r x = k then ρ k (pc k r + 1) - ρ k (pc k r) else 0 := fun r ↦ by
        have har : a r.castSucc = Act r x := ha r r.isLt
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, har]
        by_cases hk : Act r x = k
        · rw [ite_eq_left hk.symm, ite_eq_left hk, mul_one, hℓ r]
          subst hk
          rfl
        · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
      rw [Finset.sum_congr rfl fun r _ ↦ e2 r, sum_fin_filter_lt hniT
        (fun r ↦ if Act r x = k then ρ k (pc k r + 1) - ρ k (pc k r) else 0)]
      exact sum_range_lengths_arm Act x ρ hρ0 k ni
    · simp only [Pi.single_apply]
      by_cases hk : a ⟨ni, by omega⟩ = k
      · rw [ite_eq_left hk.symm, ite_eq_left hk, mul_one]
      · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
  have hown_ge : ∀ k, ρ k (pc k ni) ≤ staircase a ℓ t k := fun k ↦ by
    rw [hown k]
    split_ifs
    · linarith
    · linarith
  have hpc_ni : ∀ k, pc k ni ≤ T := fun k ↦
    (Learning.pullCount_le (A := Act) _ _ _).trans hniT
  refine ⟨fun n hn ↦ ?_, fun hni_lt hle ↦ ?_⟩
  · -- a round before `n_i` is complete
    set k := Act n x
    have h1 : pc k (n + 1) = pc k n + 1 := Learning.pullCount_action_eq_pullCount_add_one n x
    have h2 : pc k (n + 1) ≤ pc k ni :=
      Learning.pullCount_mono (A := Act) k (Nat.succ_le_of_lt hn) x
    calc ϱr k (pc k n + 1) ≤ ρ k (pc k n + 1) := hρ_ge _ _
      _ ≤ ρ k (pc k ni) := hρ_mono k _ _ (h1 ▸ h2) (hpc_ni k)
      _ ≤ staircase a ℓ t k := hown_ge k
  · -- the round `n_i` is not complete
    set k := Act ni x with hk
    have hak : a ⟨ni, by omega⟩ = k := ha ni hni_lt
    have hok : staircase a ℓ t k = ρ k (pc k ni) + (t - s ni) := by
      rw [hown k, ite_eq_left hak]
    have hnext : ¬ s (ni + 1) ≤ t :=
      Nat.findGreatest_is_greatest (P := fun n ↦ s n ≤ t) (Nat.lt_succ_self ni)
        (Nat.succ_le_of_lt hni_lt)
    have hsucc : s (ni + 1) = s ni + (ρ k (pc k ni + 1) - ρ k (pc k ni)) := by
      rw [hsum _ hni_lt, hsum _ hniT, Finset.sum_range_succ]
    have hlt : staircase a ℓ t k < ρ k (pc k ni + 1) := by
      rw [hok]
      linarith [not_le.1 hnext]
    -- the own time is on the grid
    set D : ℤ := (⌈(N : ℝ) * ϱr k (pc k ni)⌉₊ : ℤ) + i -
      ∑ r ∈ Finset.range ni, ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℤ) -
        ⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊) with hD
    have hDo : staircase a ℓ t k = (D : ℝ) / N := by
      rw [hok, hsum _ hniT, hD, ht]
      simp only [hρ]
      push_cast
      rw [eq_div_iff hNpos.ne']
      have hS : ∑ r ∈ Finset.range ni,
          ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℝ) / N -
            (⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊ : ℝ) / N) =
          (∑ r ∈ Finset.range ni, ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℝ) -
            (⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊ : ℝ))) / N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ ↦ (sub_div _ _ _).symm
      rw [hS]
      field_simp
      ring
    have hD0 : (0 : ℝ) ≤ D := by
      have : 0 ≤ staircase a ℓ t k := (hρ_ge k _).trans' (hϱr_nonneg _ _) |>.trans (hown_ge k)
      rw [hDo] at this
      exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hNpos)
    have hceil : (⌈(N : ℝ) * ϱr k (pc k ni + 1)⌉₊ : ℝ) ≤ D := by
      have hy : (N : ℝ) * ϱr k (pc k ni + 1) ≤ D := by
        rw [hDo, le_div_iff₀ hNpos, mul_comm] at hle
        exact hle
      have h1 : ⌈(N : ℝ) * ϱr k (pc k ni + 1)⌉ ≤ D := Int.ceil_le.2 hy
      rw [← Int.natCast_ceil_eq_ceil (mul_nonneg hNpos.le (hϱr_nonneg _ _))] at h1
      exact_mod_cast h1
    have : ρ k (pc k ni + 1) ≤ staircase a ℓ t k := by
      rw [hDo]
      exact div_le_div_of_nonneg_right hceil hNpos.le
    exact absurd hlt (not_lt.2 this)

/-! ### Step 2: the learner only reads the rewards already pulled -/

omit [Fintype α] [Nontrivial α] [MeasurableSingletonClass α] in
/-- In LML's array model, the history before the round `n` only reads the entries `(j, k)` of the
reward array with `j` below the number of pulls of `k` before `n`: two arrays that agree there (and
the same randomization) give the same history. -/
lemma hist_eq_of_eq_pulled [StandardBorelSpace α] [Nonempty α]
    (alg : Learning.Algorithm Unit α ℝ) (u : ℕ → I) (Z Z' : ℕ → α → ℝ) (n : ℕ)
    (h : ∀ k j, j < Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z) →
      Z j k = Z' j k) :
    Bandits.ArrayModel.hist alg (u, Z) n = Bandits.ArrayModel.hist alg (u, Z') n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih fun k j hj ↦ h k j (hj.trans_le
      (Learning.pullCount_mono (A := Bandits.ArrayModel.action alg) k n.le_succ _))
    rw [Bandits.ArrayModel.hist_add_one, Bandits.ArrayModel.hist_add_one, ← hn]
    congr 3
    set a := Bandits.ArrayModel.algFunction alg n (Bandits.ArrayModel.hist alg (u, Z) n) (u n)
    have ha : Bandits.ArrayModel.action alg n (u, Z) = a := rfl
    refine h a _ ?_
    have h1 := Learning.pullCount_action_eq_pullCount_add_one
      (A := Bandits.ArrayModel.action alg) n (u, Z)
    rw [ha, ← Bandits.ArrayModel.pullCount_action_eq] at *
    omega

omit [Fintype α] [Nontrivial α] [MeasurableSingletonClass α] in
/-- The actions and the pull counts up to the round `n` only read the rewards already pulled. -/
lemma action_eq_of_eq_pulled [StandardBorelSpace α] [Nonempty α]
    (alg : Learning.Algorithm Unit α ℝ) (u : ℕ → I) (Z Z' : ℕ → α → ℝ) (n : ℕ)
    (h : ∀ k j, j < Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z) →
      Z j k = Z' j k) :
    Bandits.ArrayModel.action alg n (u, Z) = Bandits.ArrayModel.action alg n (u, Z') ∧
      ∀ k, Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z) =
        Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z') := by
  have hh := hist_eq_of_eq_pulled alg u Z Z' n h
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [Bandits.ArrayModel.action, hh]
  · rw [Bandits.ArrayModel.pullCount_action_eq, Bandits.ArrayModel.pullCount_action_eq, hh]

/-- **Step 2 of [INC-P001, Lemma `lem:simW`], the measurability of the decisions** (not proved):
on the uniform grid `(i 2^{-m})_i`, the arm `κ_i` that the staircase path `Γ(A, ℓ^m)` runs at
`t_i` (`A` the simulated arms, `ℓ^m` the round lengths of the marks rounded up to `2^{-m} ℕ`) is,
almost surely, a Borel function `f_i` of `U` and of the path observed up to `t_i` when the cells
`0, …, i - 1` are given to `κ_0, …, κ_{i-1}`.

The paper's proof: at `t_i` the rule runs the learner while the current round is complete
(`ϱ^k_{N_k(n)+1} ≤ τ^m_k(t_i)`, a `𝒢^k`-event of the own time `τ^m_k(t_i) ∈ 2^{-m} ℕ`), reading
the rewards of the complete rounds (the learner's action at round `n` reads only the rewards
already pulled: LML's `measurable_hist_truncRowPullCount`), and gives the cell to the arm of the
first incomplete round, which is `κ_i` (`Nat.findGreatest`: the last round started by `t_i`). The
stopping-time events and the rewards are `𝒢^k_s`-measurable, hence Borel functions of `U` and of
`Y_k` on `[0, s]` (Doob–Dynkin), and on the event that the cells before `i` went to a given
sequence of arms, `Y_k` on `[0, τ^m_k(t_i)]` is a continuous function of the observed path. -/
lemma exists_decisions_round (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y) (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ)
    (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) (m : ℕ)
    (ℓm : Ω → Fin T → ℝ) (hℓm : ∀ ω n, ℓm ω n =
      let ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω)
      let k := Bandits.ArrayModel.action alg n.val ap
      let cnt := Learning.pullCount (Bandits.ArrayModel.action alg) k n.val ap
      (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k (cnt + 1) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m -
        (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k cnt ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m)
    (π₀ : DiscretePolicy α) (hπ₀ : π₀.grid = TimeGrid.uniform (2 ^ m) (by positivity)) :
    ∃ f : Fin π₀.grid.m → ℝ × C(I, α → ℝ) → α, (∀ i, Measurable (f i)) ∧
      ∀ᵐ ω ∂P, ∀ i : Fin π₀.grid.m,
        simArms T alg k₀ U Y ϱ z u₀ u' ω ⟨Nat.findGreatest
            (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ ((i : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
            Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩ =
          f i (U ω, π₀.obsFrom (Y ω) (fun j ↦ Pi.single (simArms T alg k₀ U Y ϱ z u₀ u' ω
            ⟨Nat.findGreatest
              (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ (j : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
              Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1) i) := by
  sorry

/-- **Step 2 of [INC-P001, Lemma `lem:simW`]**: for every `m`, a discrete policy `π^m` on the grid
`(i 2^{-m})_{i ≤ 2^m}` whose allocation is, almost surely, the staircase path `Γ(A, ℓ^m)` of the
simulated arms `A` and of the round lengths `ℓ^m` computed with the marks rounded up to
`2^{-m} ℕ` (the rewards, hence the arms, are still read at the true marks). From the measurability
of the decisions (`exists_decisions_round`, not proved): the realization of the decisions
(`exists_policy_of_decisions`) and, since the rounds start and end on the grid
(`sum_range_lengths_eq`), the identity of the allocation with the staircase path
(`allocFrom_eq_staircase`). -/
lemma exists_discrete_round (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y) (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ)
    (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) (m : ℕ) :
    ∃ π : DiscretePolicy α, π.grid = TimeGrid.uniform (2 ^ m) (by positivity) ∧
      ∀ᵐ ω ∂P, ∀ t : I, π.alloc (U ω) (Y ω) t = staircase (simArms T alg k₀ U Y ϱ z u₀ u' ω)
        (fun n ↦
          let ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω)
          let k := Bandits.ArrayModel.action alg n.val ap
          let cnt := Learning.pullCount (Bandits.ArrayModel.action alg) k n.val ap
          (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k (cnt + 1) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m -
            (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k cnt ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m) t := by
  have hN : 0 < 2 ^ m := by positivity
  set ℓm : Ω → Fin T → ℝ := fun ω n ↦
    let ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω)
    let k := Bandits.ArrayModel.action alg n.val ap
    let cnt := Learning.pullCount (Bandits.ArrayModel.action alg) k n.val ap
    (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k (cnt + 1) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m -
      (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k cnt ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m with hℓm_def
  set A := fun ω ↦ simArms T alg k₀ U Y ϱ z u₀ u' ω with hA
  -- a reference policy on the uniform grid
  let π₀ : DiscretePolicy α :=
    { grid := TimeGrid.uniform (2 ^ m) hN
      rule := fun _ _ ↦ Pi.single k₀ 1
      measurable_rule := fun _ ↦ measurable_const
      rule_mem := fun _ _ ↦ LMLExplore.mem_simplex_iff.2 ⟨fun k ↦ by
          by_cases hk : k = k₀
          · simp [hk]
          · simp [hk], by simp⟩ }
  obtain ⟨f, hf, hae⟩ := exists_decisions_round P U Y hM T hT alg k₀ ϱ hϱ0 hϱ_mono hϱ_stop hϱ_fin
    z hz u₀ hu₀ u' hu' m ℓm (fun _ _ ↦ rfl) π₀ rfl
  set κ : ℕ → Ω → α := fun j ω ↦ A ω ⟨Nat.findGreatest
    (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ (j : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
    Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩ with hκ
  obtain ⟨π, hπg, hπ⟩ := exists_policy_of_decisions π₀ κ f hf U Y
    {ω | ∀ i : Fin π₀.grid.m, κ i ω = f i (U ω, π₀.obsFrom (Y ω)
      (fun j ↦ Pi.single (κ j ω) 1) i)} fun ω hω ↦ hω
  refine ⟨π, hπg, ?_⟩
  have hF : ∀ᵐ ω ∂P, ∀ k j, j ≤ T → ϱ k j ω ≠ ⊤ := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ≤ T
    · filter_upwards [hϱ_fin k j hj] with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hj
  filter_upwards [hae, hF] with ω hω hfin t
  have hm : π.grid.m = 2 ^ m := by rw [hπg]; rfl
  -- the rounded marks and the lengths
  set ρ : α → ℕ → ℝ := fun k j ↦
    (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m with hρ
  have hρ0 : ∀ k, ρ k 0 = 0 := fun k ↦ by simp [hρ, hϱ0]
  set ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω) with hap
  have hcnt : ∀ n : Fin T, Learning.pullCount (Bandits.ArrayModel.action alg)
      (Bandits.ArrayModel.action alg n.val ap) n.val ap < T := fun n ↦
    (Learning.pullCount_le _ _ _).trans_lt n.isLt
  have hmono : ∀ k j, j < T →
      ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ) ≤ ((WithTop.untopD 0 (ϱ k (j + 1) ω) : ℝ≥0) : ℝ) :=
    fun k j hj ↦ by exact_mod_cast WithTop.untopD_mono (hfin k (j + 1) hj) (hϱ_mono k j hj ω)
  have hℓ : ∀ r, 0 ≤ ℓm ω r := fun r ↦ sub_nonneg.2 (ceil_div_pow_mono m (hmono _ _ (hcnt r)))
  have hgrid : ∀ n ≤ T, ∃ c : ℕ, ∑ r : Fin T with r.val < n, ℓm ω r = c / ((2 ^ m : ℕ) : ℝ) := by
    intro n hn
    refine ⟨∑ k, ⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k
      (Learning.pullCount (Bandits.ArrayModel.action alg) k n ap) ω) : ℝ≥0) : ℝ)⌉₊, ?_⟩
    rw [sum_fin_filter_lt hn (fun r ↦ ρ (Bandits.ArrayModel.action alg r ap)
        (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r ap) r
          ap + 1) - ρ (Bandits.ArrayModel.action alg r ap)
        (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r ap) r
          ap)),
      sum_range_lengths_eq (Bandits.ArrayModel.action alg) ap ρ hρ0 n]
    simp only [hρ]
    push_cast
    rw [Finset.sum_div]
  -- the allocation
  have hprops : ∀ j < π.grid.m, π.props (U ω) (Y ω) j = Pi.single (κ j ω) 1 := hπ ω hω
  change π.allocFrom (π.props (U ω) (Y ω)) π.grid.m t = _
  rw [allocFrom_congr π hprops, hm]
  exact allocFrom_eq_staircase hN π (hπg.trans rfl) hT (A ω) (ℓm ω) hℓ hgrid t

/-- **Steps 1–3 of [INC-P001, Lemma `lem:simW`]**, from Step 2 (`exists_discrete_round`, not
proved): there are discrete policies whose runs converge almost surely to the simulated run
`(X, τ)`. On the event `F` that all the marks are finite, the round lengths are nonnegative (the
marks are nondecreasing), the rounded lengths converge to them (`tendsto_ceil_div_pow`), and
`tendsto_run_of_alloc_eq_staircase` applies. -/
lemma exists_discrete_tendsto_simRun (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y) (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ)
    (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) :
    ∃ π : ℕ → DiscretePolicy α, ∀ᵐ ω ∂P, Tendsto (fun m ↦ (π m).run (U ω) (Y ω)) atTop
      (𝓝 (simRun T alg k₀ U Y ϱ z u₀ u' ω)) := by
  choose π _ hπ using fun m ↦ exists_discrete_round P U Y hM T hT alg k₀ ϱ hϱ0 hϱ_mono hϱ_stop
    hϱ_fin z hz u₀ hu₀ u' hu' m
  refine ⟨π, ?_⟩
  have hF : ∀ᵐ ω ∂P, ∀ k j, j ≤ T → ϱ k j ω ≠ ⊤ := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ≤ T
    · filter_upwards [hϱ_fin k j hj] with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hj
  filter_upwards [hF, ae_all_iff.2 hπ] with ω hω hπω
  set a := simArms T alg k₀ U Y ϱ z u₀ u' ω
  set ℓ := simLengths T alg U Y ϱ z u₀ u' ω with hℓ_def
  -- the marks used by a round: `cnt + 1 ≤ T`
  have hcnt : ∀ n : Fin T,
      Learning.pullCount (Bandits.ArrayModel.action alg)
        (Bandits.ArrayModel.action alg n.val (u₀ (U ω), simReward T U Y ϱ z u' ω)) n.val
        (u₀ (U ω), simReward T U Y ϱ z u' ω) < T := fun n ↦
    (Learning.pullCount_le _ _ _).trans_lt n.isLt
  have hmono : ∀ k j, j < T →
      ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ) ≤ ((WithTop.untopD 0 (ϱ k (j + 1) ω) : ℝ≥0) : ℝ) :=
    fun k j hj ↦ by
      exact_mod_cast WithTop.untopD_mono (hω k (j + 1) hj) (hϱ_mono k j hj ω)
  have hℓ : ∀ r, 0 ≤ ℓ r := fun r ↦ sub_nonneg.2 (hmono _ _ (hcnt r))
  refine tendsto_run_of_alloc_eq_staircase hT a hℓ (fun m r ↦ sub_nonneg.2
      (ceil_div_pow_mono m (hmono _ _ (hcnt r)))) (fun r ↦ ?_) π (U ω) (Y ω) hπω
      (simAlloc T alg k₀ U Y ϱ z u₀ u' ω) fun t ↦ ?_
  · exact (tendsto_ceil_div_pow (NNReal.coe_nonneg _)).sub
      (tendsto_ceil_div_pow (NNReal.coe_nonneg _))
  · have hc : Continuous fun t : I ↦ staircase a ℓ t :=
      (staircase_properties T hT a ℓ hℓ).1.comp_continuous continuous_subtypeVal
        fun t ↦ t.property.1
    simp only [simAlloc]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hω, hc⟩)]
    rfl

/-- [INC-P001, Lemma `lem:simW`], from Steps 1–3 (`exists_discrete_tendsto_simRun`, not proved)
and Step 4 (`isLimitPolicy_map_of_tendsto_run`). The type is the frozen statement
`Incognita.Statements.P001.simulated_isLimitPolicy`. -/
theorem simulated_isLimitPolicy_of_exists
    (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y) (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ)
    (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) :
    IsLimitPolicy α (simLaw P T alg k₀ U Y ϱ z u₀ u') ∧
      ∀ h : α → ℝ, risk α (simLaw P T alg k₀ U Y ϱ z u₀ u') h =
        ∫⁻ ω, ENNReal.ofReal ((∏ k, Real.exp (h k * Y ω k 1 - h k ^ 2 / 2)) *
          loss α h (simRun T alg k₀ U Y ϱ z u₀ u' ω)) ∂P := by
  obtain ⟨π, hπ⟩ := exists_discrete_tendsto_simRun P U Y hM T hT alg k₀ ϱ hϱ0 hϱ_mono hϱ_stop
    hϱ_fin z hz u₀ hu₀ u' hu'
  exact isLimitPolicy_map_of_tendsto_run hM π _ hπ

end Simulated

end Incognita.Exploration.P001
