/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.EmbedGaussian
public import Incognita.P001.TransferAlloc
public import Incognita.P001.TransferPerturbationCoupling
public import Incognita.P017.ScalingTranslate
public import Incognita.P017.ValueAttained
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.WorstCaseRegret
public import Mathlib.Algebra.Order.Group.CompleteLattice
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# P017, `lem:transfer`: the regrets at all times converge to the risks of one limit policy

Draft (complete, without `sorry`, not reviewed, namespace `Incognita.Exploration.P017`): it waits
for its own proof pull request, which moves it to `Incognita/P017/` with the proof marker of the
frozen statement. The pull request that adds it already holds the proof of `lem:local`, and both do
not fit in the size limit (AGENTS.md §6.1).

Proof of [INC-P017, Lemma `lem:transfer`]. One strong model `(P, U, Y)` carries, for every `j`, the
simulated policy `Q_j ∈ 𝒲` of the learner `π_j` at the horizon `T_j` (INC-P001, Definition
`def:lowsim`), whose rewards have the law `ν₀` and the scores `√T_j (Y_k(ϱ_{i+1}) - Y_k(ϱ_i))`.

* `riskAt_map_eq_of_tendsto_run`: the risk of the simulated policy at the time `u` is
  `E[M_h ∑_k (max h - h_k) τ_k(u)]`, `M_h = exp(∑_k h_k Y_k(1) - ½ ∑_k h_k²)`.
* `abs_pullCount_sub_simAlloc_le`: the pull counts at the round `⌊u T⌋` are close to `T τ(u)`.
* `lintegral_prod_density_mul_eq`, `integral_regret_eq_sum_gap_mul_lintegral_density`: the regret
  over `n ≤ T` rounds, read under `P` with the likelihood ratio `L` of the first `T` rows.
* `tendsto_integral_mul_sub`: Scheffé's argument. `L_j` and `M_h` have mean `1` and `L_j` is close
  to `M_h` in probability, so `E[L_j φ_j] - E[M_h ψ_j] → 0` for bounded `φ_j`, `ψ_j` that are close
  in probability.
* `transfer_regret`: the frozen statement. The subsequence comes from the compactness of `𝒲` and
  the continuity of the risks (`exists_tendsto_riskAt_unit`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Risk

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [DecidableEq α] in
/-- **The risk at time `u` of a limit of discrete policies**: if the runs of discrete policies
converge almost surely to `G`, the risk at time `u > 0` of the law of `G` is
`E[M_h ∑_k (max h - h_k) τ_k(u)]`, with `M_h = exp(∑_k h_k Y_k(1) - ½ ∑_k h_k²)`. It is
`Incognita.P001.isLimitPolicy_map_of_tendsto_run` at a time `u ≤ 1`. -/
lemma riskAt_map_eq_of_tendsto_run (hM : IsStrongModel α P U Y) (π : ℕ → DiscretePolicy α)
    (G : Ω → Omega α)
    (hG : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (π m).run (U ω) (Y ω)) atTop (𝓝 (G ω)))
    {u : I} (hu : 0 < u) (h : α → ℝ) :
    riskAt (P.map G) h u = ∫⁻ ω, ENNReal.ofReal
      (Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) * lossAt h u (G ω)) ∂P := by
  classical
  have hPr := hM.isProbabilityMeasure
  have hrun : ∀ m, Measurable fun ω ↦ (π m).run (U ω) (Y ω) := fun m ↦
    (π m).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hGm : AEMeasurable G P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun m ↦ (hrun m).aemeasurable) hG
  let Qs : ℕ → ProbabilityMeasure (Omega α) := fun m ↦
    ⟨(π m).law P U Y, by rw [DiscretePolicy.law]; infer_instance⟩
  let Q : ProbabilityMeasure (Omega α) := ⟨P.map G, inferInstance⟩
  have hQs : ∀ m, IsLimitPolicy α (Qs m : Measure (Omega α)) := fun m ↦
    Incognita.P001.discrete_isLimitPolicy P U Y hM (π m)
  have htend : Tendsto Qs atTop (𝓝 Q) :=
    (tendstoInDistribution_of_ae_tendsto (fun m ↦ (hrun m).aemeasurable) hGm hG).tendsto
  have hr := tendsto_riskAt_unit (Q := Q) hQs
    (Incognita.P001.isLimitPolicy_map_of_tendsto_run hM π G hG).1 htend hu h
  set Mh : Ω → ℝ := fun ω ↦ Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) with hMh
  have hMh_m : Measurable Mh := Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      ((continuous_eval_const 1).measurable.comp
        ((measurable_pi_apply k).comp hM.measurable_Y))).sub_const _)
  have hlc : Continuous fun ω : Omega α ↦ lossAt h u ω := by unfold lossAt; fun_prop
  have hlm : Measurable[filtration α u] fun ω : Omega α ↦ ENNReal.ofReal (lossAt h u ω) :=
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_comp_coord (g := fun p ↦
      ∑ k, ((⨆ i, h i) - h k) * p.2 k) (by fun_prop) u).measurable
  have hlm' : Measurable fun ω : Omega α ↦ ENNReal.ofReal (lossAt h u ω) :=
    ENNReal.measurable_ofReal.comp hlc.measurable
  -- the risks of the discrete policies, read under `ℙ_0`
  have hrisk : ∀ m, riskAt (Qs m : Measure (Omega α)) h u =
      ∫⁻ ω, ENNReal.ofReal (Mh ω * lossAt h u ((π m).run (U ω) (Y ω))) ∂P := fun m ↦ by
    have h1 := lintegral_likelihood_mul (hQs m) h u hlm
    have h2 := (Incognita.P001.discrete_likelihood P U Y hM (π m) h).2.1
    have hlik : Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihood α h ω) :=
      Incognita.P001.measurable_ofReal_likelihood h
    have hdr : Measurable fun ω ↦ (π m).run (U ω) (drift α h (Y ω)) :=
      (π m).measurable_run.comp
        (hM.measurable_U.prodMk (Incognita.P001.measurable_drift hM h))
    have h3 := Incognita.P001.lintegral_drift_stop_one hM h
      (F := fun p ↦ ENNReal.ofReal (lossAt h u ((π m).run p.1 p.2)))
      (hlm'.comp (π m).measurable_run)
    simp only [Incognita.P001.run_stop_one] at h3
    calc riskAt (Qs m : Measure (Omega α)) h u
        = ∫⁻ ω, ENNReal.ofReal (likelihoodAt h u ω) * ENNReal.ofReal (lossAt h u ω)
            ∂(Qs m : Measure (Omega α)) :=
          lintegral_congr fun ω ↦ ENNReal.ofReal_mul (Real.exp_pos _).le
      _ = ∫⁻ ω, ENNReal.ofReal (lossAt h u ω) ∂((π m).law P U Y).withDensity
            (fun ω ↦ ENNReal.ofReal (likelihood α h ω)) := by
          rw [← h1, lintegral_withDensity_eq_lintegral_mul _ hlik hlm']
          rfl
      _ = ∫⁻ ω, ENNReal.ofReal (lossAt h u ((π m).run (U ω) (drift α h (Y ω)))) ∂P := by
          rw [← h2, lintegral_map hlm' hdr]
      _ = _ := by
          rw [h3]
          exact lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  -- dominated convergence
  set C : ℝ := (⨆ k, h k) - ⨅ k, h k
  have hloss_le : ∀ m ω, lossAt h u ((π m).run (U ω) (Y ω)) ≤ C := fun m ω ↦ by
    have hmem := Incognita.P001.alloc_mem_allocations (π m) (U ω) (Y ω)
    refine le_trans ?_ (Incognita.P001.loss_le (ω := (π m).run (U ω) (Y ω)) hmem h)
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (hmem.1 k unitInterval.le_one') (Incognita.P001.sub_iSup_nonneg h k)
  have hlim : Tendsto
      (fun m ↦ ∫⁻ ω, ENNReal.ofReal (Mh ω * lossAt h u ((π m).run (U ω) (Y ω))) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (Mh ω * lossAt h u (G ω)) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun ω ↦ ENNReal.ofReal C * ENNReal.ofReal (Mh ω))
      (fun m ↦ ENNReal.measurable_ofReal.comp (hMh_m.mul (hlc.measurable.comp (hrun m))))
      (fun m ↦ ae_of_all _ fun ω ↦ ?_) ?_ ?_
    · beta_reduce
      rw [← ENNReal.ofReal_mul' (show 0 ≤ Mh ω from (Real.exp_pos _).le), mul_comm C]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hloss_le m ω) (Real.exp_pos _).le)
    · have h1 := Incognita.P001.lintegral_exp_cell_eq_one hM h fun _ ↦ 1
      simp only [NNReal.coe_one, mul_one] at h1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [hG] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (((hlc.tendsto _).comp hω).const_mul (Mh ω))
  simp_rw [hrisk] at hr
  exact tendsto_nhds_unique hr hlim

end Risk

section Alloc

open Finset

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **The simulated allocation at the time `u` and the pull counts at the round `⌊u T⌋`** differ by
at most `2 ∑_i max_{n ≤ T} |ϱ^i_n - n/T| + 1/T` on each arm: the staircase path passes, at the end
of the round `n`, through the marks `ϱ^k_{N_k(n)}`, and it is monotone with coordinates of sum `t`
at the time `t`. The time `u = 1` is `Incognita.P001.sum_abs_simAlloc_one_sub_le`. -/
lemma abs_pullCount_sub_simAlloc_le {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) (k₀ : α) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω)
    (hϱ0 : ∀ k, ϱ k 0 ω = 0) (hϱ_mono : ∀ k j, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hF : ∀ k j, ϱ k j ω ≠ ⊤) (u : I) (k : α) :
    |(Learning.pullCount (Bandits.ArrayModel.action alg) k ⌊(u : ℝ) * T⌋₊
        (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T -
      simAlloc T alg k₀ U Y ϱ z u₀ u' ω u k| ≤
      2 * ∑ i, (⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ i n ω) : ℝ≥0) : ℝ) - n / T|) +
        1 / T := by
  set ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω) with hap
  set A := Bandits.ArrayModel.action alg with hA
  set a := simArms T alg k₀ U Y ϱ z u₀ u' ω with ha
  set ℓ := simLengths T alg U Y ϱ z u₀ u' ω with hℓ_def
  set m : α → ℕ → ℝ := fun k j ↦ ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ) with hm
  set n := ⌊(u : ℝ) * T⌋₊ with hn_def
  set D : α → ℝ := fun i ↦ ⨆ n : Fin (T + 1), |m i n - n / T| with hD
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hu0 : (0 : ℝ) ≤ u := u.property.1
  have hnT : n ≤ T := by
    refine (Nat.floor_le_floor (mul_le_of_le_one_left hT0.le u.property.2)).trans_eq ?_
    exact Nat.floor_natCast T
  have hmono : ∀ k j, m k j ≤ m k (j + 1) := fun k j ↦ by
    exact_mod_cast WithTop.untopD_mono (hF k (j + 1)) (hϱ_mono k j)
  set L : ℕ → ℝ := fun r ↦ m (A r ap) (Learning.pullCount A (A r ap) r ap + 1) -
    m (A r ap) (Learning.pullCount A (A r ap) r ap) with hL_def
  have hL0 : ∀ r, 0 ≤ L r := fun r ↦ sub_nonneg.2 (hmono _ _)
  have hL : ∀ r : Fin T, L r = ℓ r := fun _ ↦ rfl
  have hℓ : ∀ r, 0 ≤ ℓ r := fun r ↦ hL r ▸ hL0 r
  obtain ⟨hcont, hmon, hsum, -, -⟩ := Incognita.P001.staircase_properties T hT a ℓ hℓ
  have hτ : simAlloc T alg k₀ U Y ϱ z u₀ u' ω u = staircase a ℓ u := by
    have hc : Continuous fun t : I ↦ staircase a ℓ t :=
      hcont.comp_continuous continuous_subtypeVal fun t ↦ t.property.1
    simp only [simAlloc]
    rw [dite_eq_left_of_eq_true (eq_true ⟨fun k j _ ↦ hF k j, hc⟩)]
    rfl
  -- the path at the end of the round `n`
  set S : ℕ → ℝ := fun r ↦ ∑ i ∈ range r, L i with hS
  have hSmono : Monotone S := fun i j hij ↦
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hij) fun i _ _ ↦ hL0 i
  have hs0 : 0 ≤ S n := sum_nonneg fun i _ ↦ hL0 i
  have hpass : ∀ k, staircase a ℓ (S n) k = m k (Learning.pullCount A k n ap) := fun k ↦ by
    rw [Incognita.P001.staircase_eq_formula a hL hL0 hs0]
    have hlast : max (S n - S T) 0 = 0 := max_eq_right (sub_nonpos.2 (hSmono hnT))
    have hcoef : ∀ r, max (S n - S r) 0 - max (S n - S (r + 1)) 0 = if r < n then L r else 0 :=
      fun r ↦ by
        have hSr : S (r + 1) = S r + L r := sum_range_succ _ _
        split_ifs with hr
        · rw [max_eq_left (sub_nonneg.2 (hSmono hr.le)), max_eq_left (sub_nonneg.2 (hSmono hr)),
            hSr]
          ring
        · have h1 := hSmono (not_lt.1 hr)
          have h2 := hSmono ((not_lt.1 hr).trans (Nat.le_succ r))
          rw [max_eq_right (sub_nonpos.2 h1), max_eq_right (sub_nonpos.2 h2), sub_zero]
    change ((∑ r : Fin T, (max (S n - S r) 0 - max (S n - S (r + 1)) 0) •
      (Pi.single (a r.castSucc) 1 : α → ℝ)) +
        max (S n - S T) 0 • (Pi.single (a (Fin.last T)) 1 : α → ℝ)) k = _
    rw [hlast, zero_smul, add_zero, ← Incognita.P001.sum_range_lengths_arm A ap m
      (fun k ↦ by simp [hm, hϱ0]) k n]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoef]
    have hterm : ∀ r : Fin T, (if (r : ℕ) < n then L r else 0) *
        (Pi.single (a r.castSucc) (1 : ℝ) : α → ℝ) k =
        (fun r : ℕ ↦ if r < n then (if A r ap = k then m k (Learning.pullCount A k r ap + 1) -
          m k (Learning.pullCount A k r ap) else 0) else 0) r := fun r ↦ by
      have har : a r.castSucc = A r.val ap := by
        simp [ha, simArms, r.isLt]
        rfl
      rw [har, Pi.single_apply]
      by_cases hk : A r.val ap = k
      · subst hk
        simp [hL_def]
      · simp [hk, Ne.symm hk]
    rw [sum_congr rfl fun r _ ↦ hterm r, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r < n then
      (if A r ap = k then m k (Learning.pullCount A k r ap + 1) -
          m k (Learning.pullCount A k r ap) else 0) else 0) T, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hDk : ∀ k, |m k (Learning.pullCount A k n ap) - (Learning.pullCount A k n ap : ℝ) / T| ≤
      D k := fun k ↦
    le_ciSup (f := fun n : Fin (T + 1) ↦ |m k n - n / T|) (Set.finite_range _).bddAbove
      ⟨Learning.pullCount A k n ap, Nat.lt_succ_of_le ((Learning.pullCount_le _ _ _).trans hnT)⟩
  -- the time at the end of the round `n`
  have hNsum : ∑ k, (Learning.pullCount A k n ap : ℝ) = n := by
    exact_mod_cast Learning.sum_pullCount (A := A) (t := n) (ω := ap)
  have hSn : S n = ∑ k, m k (Learning.pullCount A k n ap) := by
    rw [← hsum (S n) hs0]
    exact sum_congr rfl fun k _ ↦ hpass k
  have h1 : |S n - n / T| ≤ ∑ k, D k := by
    rw [hSn, ← hNsum, sum_div, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ hDk k)
  have h2 : |(u : ℝ) - n / T| ≤ 1 / T := by
    have hf1 := Nat.floor_le (mul_nonneg hu0 hT0.le)
    have hf2 := Nat.lt_floor_add_one ((u : ℝ) * T)
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hT0]; exact hf1), sub_le_iff_le_add,
      ← add_div, le_div_iff₀ hT0]
    linarith
  -- the path is `1`-Lipschitz
  have hlip : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      |staircase a ℓ t k - staircase a ℓ s k| ≤ t - s := fun s t hs hst ↦ by
    have hinc : ∀ i, 0 ≤ staircase a ℓ t i - staircase a ℓ s i := fun i ↦
      sub_nonneg.2 (hmon i (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst)
    have h := single_le_sum (f := fun i ↦ staircase a ℓ t i - staircase a ℓ s i)
      (fun i _ ↦ hinc i) (mem_univ k)
    rw [sum_sub_distrib, hsum t (hs.trans hst), hsum s hs] at h
    rwa [abs_of_nonneg (hinc k)]
  have h3 : |staircase a ℓ (S n) k - staircase a ℓ u k| ≤ |S n - u| := by
    rcases le_total (u : ℝ) (S n) with h | h
    · exact (hlip _ _ hu0 h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (S n)]
      exact (hlip _ _ hs0 h).trans (le_abs_self _)
  have h4 : D k ≤ ∑ i, D i := single_le_sum (f := D) (fun i _ ↦
    (abs_nonneg _).trans (hDk i)) (mem_univ k)
  have h5 : |S n - u| ≤ ∑ k, D k + 1 / T := by
    calc |S n - u| ≤ |S n - n / T| + |(n : ℝ) / T - u| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 (by rw [abs_sub_comm]; exact h2)
  rw [hτ]
  calc |(Learning.pullCount A k n ap : ℝ) / T - staircase a ℓ u k|
      ≤ |(Learning.pullCount A k n ap : ℝ) / T - staircase a ℓ (S n) k| +
        |staircase a ℓ (S n) k - staircase a ℓ u k| := abs_sub_le _ _ _
    _ ≤ D k + |S n - u| := add_le_add (by rw [hpass, abs_sub_comm]; exact hDk k) h3
    _ ≤ 2 * ∑ i, D i + 1 / T := by linarith

end Alloc

section Stack

variable {α : Type*} [Fintype α] [MeasurableSpace α] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] {T : ℕ} {U : Ω → ℝ}
  {u₀ : ℝ → ℕ → I} {Z : Ω → ℕ → α → ℝ}

/-- **Change of measure on a reward stack**: if the rows of `Z` have the law `ν₀` under `P`, then
integrating `G` in the array model of an instance `ν'` with the densities `f_k` with respect to
`ν₀` is integrating `L G` under `P`, with `L = ∏_k ∏_{i < T} f_k(Z_{i,k})`. -/
lemma lintegral_prod_density_mul_eq (ν' : Kernel α ℝ) [IsMarkovKernel ν'] {f : α → ℝ → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) (hν' : ∀ a, ν' a = ν₀.withDensity (f a))
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
    {G : (ℕ → I) × (α → Fin T → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, (∏ a, ∏ j : Fin T, f a (Z ω j a)) * G (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P =
      ∫⁻ ω, G (ω.1, fun a (j : Fin T) ↦ ω.2 j a) ∂Bandits.ArrayModel.arrayMeasure ν' := by
  have hR : Measurable fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦
      (ω.1, fun a (j : Fin T) ↦ ω.2 j a) := by fun_prop
  have hF : ∀ a, Measurable fun y : Fin T → ℝ ↦ ∏ j, f a (y j) := fun a ↦
    Finset.measurable_prod _ fun j _ ↦ (hf a).comp (measurable_pi_apply j)
  have hD : Measurable fun y : α → Fin T → ℝ ↦ ∏ a, ∏ j, f a (y a j) :=
    Finset.measurable_prod _ fun a _ ↦ (hF a).comp (measurable_pi_apply a)
  have hD' : Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦ ∏ a, ∏ j, f a (x.2 a j) :=
    hD.comp measurable_snd
  have hp : ∀ a, IsProbabilityMeasure (ν₀.withDensity (f a)) := fun a ↦ hν' a ▸ inferInstance
  have h1 : ∀ a, (Measure.pi fun _ : Fin T ↦ ν' a) =
      (Measure.pi fun _ : Fin T ↦ ν₀).withDensity fun y ↦ ∏ j, f a (y j) := fun a ↦ by
    rw [hν']
    exact TauCeti.pi_withDensity _ fun _ ↦ hf a
  have hp' : ∀ a, IsProbabilityMeasure
      ((Measure.pi fun _ : Fin T ↦ ν₀).withDensity fun y ↦ ∏ j, f a (y j)) := fun a ↦
    h1 a ▸ inferInstance
  rw [← lintegral_map hG hR, Incognita.P001.map_rows_arrayMeasure]
  simp_rw [h1]
  rw [TauCeti.pi_withDensity _ hF, prod_withDensity_right hD,
    lintegral_withDensity_eq_lintegral_mul _ hD' hG, ← hlaw,
    lintegral_map (hD'.mul hG) hm]
  rfl

omit [MeasurableSpace α] in
/-- The law of a row of a reward stack: a Borel event of the first `T` rewards of the arm `k` has
the probability it has for the first `T` terms of an i.i.d. sequence of law `ν₀`. -/
lemma measure_row_mem_eq (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
    (k : α) {A : Set (Fin T → ℝ)} (hA : MeasurableSet A) :
    P {ω | (fun j : Fin T ↦ Z ω j k) ∈ A} =
      Measure.infinitePi (fun _ : ℕ ↦ ν₀) {ζ | (fun j : Fin T ↦ ζ j) ∈ A} := by
  have hmp := ((measurePreserving_eval (fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀) k).comp
    (measurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
      (ν := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))).comp
    (⟨hm, hlaw⟩ : MeasurePreserving _ P _)
  have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν₀)
    (Fin.val_injective (n := T))
  rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin T ↦ ν₀)] at hmap
  have h1 := hmp.measure_preimage hA.nullMeasurableSet
  have h2 : Measure.infinitePi (fun _ : ℕ ↦ ν₀) {ζ | (fun j : Fin T ↦ ζ j) ∈ A} =
      (Measure.pi fun _ : Fin T ↦ ν₀) A := by
    rw [← hmap, Measure.map_apply (by fun_prop) hA]
    rfl
  rw [h2, ← h1]
  rfl

variable [DecidableEq α] [Nonempty α] [MeasurableSingletonClass α]

/-- **The regret over `n ≤ T` rounds read on a stack of `T` rows**: it is `∑_k Δ_k E_P[L N_k(n)]`
with the likelihood ratio `L = ∏_k ∏_{i < T} f_k(Z_{i,k})` of all the rows. The case `n = T` is
`Incognita.P001.integral_regret_eq_sum_gap_mul_lintegral_stack`. -/
lemma integral_regret_eq_sum_gap_mul_lintegral_density (alg : Learning.Algorithm Unit α ℝ)
    (ν' : Kernel α ℝ) [IsMarkovKernel ν'] {f : α → ℝ → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) (hν' : ∀ a, ν' a = ν₀.withDensity (f a))
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀)) {n : ℕ} (hn : n ≤ T) :
    ∫ ω, Bandits.regret ν' Learning.IT.action n ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν')) =
      ∑ k, Bandits.gap ν' k * (∫⁻ ω, (∏ a, ∏ j : Fin T, f a (Z ω j a)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k n (u₀ (U ω), Z ω) : ℝ≥0∞)
          ∂P).toReal := by
  have hseq := Learning.IT.isAlgEnvSeq_trajMeasure alg (Learning.Environment.bandit ν')
  rw [Bandits.integral_regret_eq_sum_gap_mul_integral_pullCount hseq.measurable_action]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  -- the pull counts before the round `n` read the first `n` rows
  have hG : Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦
      (Learning.pullCount (Bandits.ArrayModel.action alg) k n
        (x.1, fun j a ↦ if h : j < n then x.2 a ⟨j, h.trans_le hn⟩ else 0) : ℝ≥0∞) :=
    measurable_from_top.comp
      (((Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action alg) k n).comp
        (Incognita.P001.measurable_extendRows n)).comp
          (show Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦
            (x.1, fun a (j : Fin n) ↦ x.2 a (Fin.castLE hn j)) by fun_prop))
  have h := lintegral_prod_density_mul_eq ν' hf hν' hm hlaw hG
  have hGR := fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦
    (Incognita.P001.pullCount_eq_extendRows alg k n ω).symm
  simp only [dite_eq_ite, hGR, fun ω ↦ hGR (u₀ (U ω), Z ω)] at h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (measurable_from_top.comp
        (Learning.measurable_pullCount hseq.measurable_action k n)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [hseq.lintegral_pullCount_eq_arrayMeasure alg ν' k n]
  exact congrArg ENNReal.toReal h.symm

end Stack

section Coupling

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **The simulated policy of a learner, with all its estimates**: on a strong model, for a law
`ν₀` with a score `s` (centred, of variance `1`, with a fourth moment), there is `V` such that every
learner has, at every horizon `T ≥ 1`, a limit policy `Q`, a stack `Z` of rewards of law `ν₀`, an
allocation `τ` and errors `D`, `W` with

* `∑_{i < T} s(Z_{i,k}) = √T W_k`, `E[(W_k - Y_k(1))²] ≤ √(V/T)`, `E[D_k²] ≤ V/T`;
* `|N_k(⌊uT⌋)/T - τ_k(u)| ≤ 2 ∑_i D_i + 1/T` for all `u` and `k`;
* `r_u(Q, h) = E[M_h ∑_k (max h - h_k) τ_k(u)]` for all `u > 0` and `h`. -/
lemma exists_simulated_coupling (hM : IsStrongModel α P U Y) (ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₀] {s : ℝ → ℝ} (hs : Measurable s) (h1 : ∫ z, s z ∂ν₀ = 0)
    (h2 : ∫ z, s z ^ 2 ∂ν₀ = 1) (h4 : Integrable (fun z ↦ s z ^ 4) ν₀) :
    ∃ V : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ (Q : Measure (Omega α)) (u₀ : ℝ → ℕ → I) (Z : Ω → ℕ → α → ℝ) (τ : I → α → Ω → ℝ)
        (D W : α → Ω → ℝ), IsLimitPolicy α Q ∧
        (Measurable fun ω ↦ (u₀ (U ω), Z ω)) ∧
        P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
            (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀) ∧
        (∀ k, Measurable (D k)) ∧ (∀ k, Measurable (W k)) ∧ (∀ u k, AEMeasurable (τ u k) P) ∧
        (∀ k, ∫⁻ ω, ENNReal.ofReal (D k ω ^ 2) ∂P ≤ ENNReal.ofReal (V / T)) ∧
        (∀ k, ∫⁻ ω, ENNReal.ofReal ((W k ω - Y ω k 1) ^ 2) ∂P ≤ ENNReal.ofReal √(V / T)) ∧
        (∀ᵐ ω ∂P, ∀ k, ∑ j : Fin T, s (Z ω j k) = √T * W k ω) ∧
        (∀ᵐ ω ∂P, ∀ u k, 0 ≤ τ u k ω ∧ τ u k ω ≤ 1 ∧
          |(Learning.pullCount (Bandits.ArrayModel.action alg) k ⌊(u : ℝ) * T⌋₊
            (u₀ (U ω), Z ω) : ℝ) / T - τ u k ω| ≤ 2 * ∑ i, D i ω + 1 / T) ∧
        ∀ u : I, 0 < u → ∀ h : α → ℝ, riskAt Q h u = ∫⁻ ω, ENNReal.ofReal
          (Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) *
            ∑ k, ((⨆ i, h i) - h k) * τ u k ω) ∂P := by
  have hPr := hM.isProbabilityMeasure
  obtain ⟨k₀⟩ : Nonempty α := inferInstance
  have e1 : ∫ y, y ∂(ν₀.map s) = 0 := by
    rw [integral_map hs.aemeasurable (by fun_prop)]; exact h1
  have e2 : ∫ y, y ^ 2 ∂(ν₀.map s) = 1 := by
    rw [integral_map hs.aemeasurable (by fun_prop)]; exact h2
  have e4 : Integrable (fun y ↦ y ^ 4) (ν₀.map s) :=
    (integrable_map_measure (by fun_prop) hs.aemeasurable).2 h4
  set v : ℝ := (5 / 3 + 2 * Real.sqrt (2 / 3)) * ∫ y, y ^ 4 ∂(ν₀.map s) with hv
  have hv0 : 0 ≤ v := mul_nonneg (by positivity)
    (integral_nonneg fun y ↦ (show Even 4 by decide).pow_nonneg y)
  refine ⟨4 * v, fun T hT alg ↦ ?_⟩
  obtain ⟨u₀, ϱ, z, u', hu₀, hz, hu', hϱ0, hmono, hst, hfin, hlaw, hscore, hb5, hb6⟩ :=
    Incognita.P001.exists_embedded_stack_score hM ν₀ hs e1 e2 e4 v hv T hT
  obtain ⟨π, hπ⟩ := Incognita.P001.exists_discrete_tendsto_simRun P U Y hM T hT alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hmono k j ω) (fun k j _ ↦ hst k j) (fun k j _ ↦ hfin k j) z hz u₀ hu₀ u' hu'
  have hQ := (Incognita.P001.isLimitPolicy_map_of_tendsto_run hM π _ hπ).1
  have hsim := aemeasurable_of_tendsto_metrizable_ae atTop (fun m ↦
    ((π m).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)).aemeasurable) hπ
  have hτ := ae_of_ae_map hsim (hQ.ae_mem.mono fun _ h ↦ h.2)
  have hF : ∀ᵐ ω ∂P, ∀ k j, ϱ k j ω ≠ ⊤ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hfin k j
  have hϱm : ∀ k j, Measurable (ϱ k j) := fun k j ↦ (hst k j).measurable'
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨P.map (simRun T alg k₀ U Y ϱ z u₀ u'), u₀, simReward T U Y ϱ z u',
    fun u k ω ↦ simAlloc T alg k₀ U Y ϱ z u₀ u' ω u k,
    fun k ω ↦ ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|,
    fun k ω ↦ Y ω k (WithTop.untopD 0 (ϱ k T ω)), hQ, ?_, hlaw, fun k ↦ ?_, fun k ↦ ?_,
    fun u k ↦ ?_, hb5, fun k ↦ (hb6 k).trans ?_, ?_, ?_, fun u hu h ↦ ?_⟩
  · exact (hu₀.comp hM.measurable_U).prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2
      fun k ↦ Incognita.P001.measurable_simReward hM.measurable_U hM.measurable_Y hϱm hz hu' T j k)
  · exact Measurable.iSup fun n ↦ (((hϱm k n).untopD 0).coe_nnreal_real.sub_const _).abs
  · exact continuous_eval.measurable.comp
      (((measurable_pi_apply k).comp hM.measurable_Y).prodMk ((hϱm k T).untopD 0))
  · exact ((measurable_pi_apply k).comp ((continuous_eval_const u).measurable.comp
      measurable_snd)).comp_aemeasurable hsim
  · refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    gcongr
    linarith
  · have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 :=
      ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero
    filter_upwards [hscore, hY0] with ω hω h0 k
    rw [Finset.sum_congr rfl fun j _ ↦ hω k j, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j ↦ Y ω k (WithTop.untopD 0 (ϱ k (j + 1) ω)) - Y ω k (WithTop.untopD 0 (ϱ k j ω))) T,
      Finset.sum_range_sub (fun j ↦ Y ω k (WithTop.untopD 0 (ϱ k j ω)))]
    simp [hϱ0, h0]
  · filter_upwards [hF, hτ] with ω hω hmem u k
    have hnn : ∀ i, 0 ≤ simAlloc T alg k₀ U Y ϱ z u₀ u' ω u i := fun i ↦ by
      have h := hmem.1 i (unitInterval.nonneg' (t := u))
      have h0 : simAlloc T alg k₀ U Y ϱ z u₀ u' ω 0 = 0 := hmem.2.1
      simpa [simRun, h0] using h
    refine ⟨hnn k, ?_, abs_pullCount_sub_simAlloc_le hT alg k₀ U Y ϱ z u₀ u' ω
      (fun k ↦ hϱ0 k ω) (fun k j ↦ hmono k j ω) hω u k⟩
    calc simAlloc T alg k₀ U Y ϱ z u₀ u' ω u k
        ≤ ∑ i, simAlloc T alg k₀ U Y ϱ z u₀ u' ω u i :=
          Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ k)
      _ = u := hmem.2.2 u
      _ ≤ 1 := u.property.2
  · exact riskAt_map_eq_of_tendsto_run hM π _ hπ hu h

end Coupling

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Chebyshev's inequality along a sequence: if `E[X_j²] ≤ e_j → 0`, then `X_j → 0` in
probability. -/
lemma tendsto_measure_le_abs_of_lintegral_sq_le {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hXe : ∀ j, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P ≤ ENNReal.ofReal (e j)) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun j ↦ P {ω | δ ≤ |X j ω|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (e j) / ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (δ ^ 2))
      ((ENNReal.continuous_ofReal.tendsto 0).comp he)
      (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun j ↦ ?_
  have hmk := meas_ge_le_lintegral_div (μ := P)
    (ENNReal.measurable_ofReal.comp ((hX j).pow_const 2)).aemeasurable
    (ENNReal.ofReal_pos.2 (show 0 < δ ^ 2 by positivity)).ne' ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω ↦ ?_).trans (hmk.trans (by gcongr; exact hXe j))
  refine ENNReal.ofReal_le_ofReal ?_
  change δ ^ 2 ≤ X j ω ^ 2
  rw [← sq_abs (X j ω)]
  exact pow_le_pow_left₀ hδ.le hω 2

/-- **Scheffé's argument**: let `M ≥ 0` and `L_j ≥ 0` have mean `1`, let `|φ_j|, |ψ_j| ≤ B`, and
suppose that, for every `η > 0`, `M - L_j ≤ η M` and `|φ_j - ψ_j| ≤ η` outside sets of probability
tending to `0`. Then `E[L_j φ_j] - E[M ψ_j] → 0`. -/
lemma tendsto_integral_mul_sub {M : Ω → ℝ} (hM : Integrable M P)
    (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∫ ω, M ω ∂P = 1) {L φ ψ : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ j in atTop, Integrable (L j) P ∧ (∀ᵐ ω ∂P, 0 ≤ L j ω) ∧ ∫ ω, L j ω ∂P = 1 ∧
      AEStronglyMeasurable (φ j) P ∧ AEStronglyMeasurable (ψ j) P ∧
      ∀ᵐ ω ∂P, |φ j ω| ≤ B ∧ |ψ j ω| ≤ B)
    (hS : ∀ η > 0, ∃ S : ℕ → Set Ω, Tendsto (fun j ↦ P (S j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ω ∉ S j → M ω - L j ω ≤ η * M ω ∧ |φ j ω - ψ j ω| ≤ η) :
    Tendsto (fun j ↦ ∫ ω, L j ω * φ j ω ∂P - ∫ ω, M ω * ψ j ω ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (2 * (2 * B + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨S, hS0, hSj⟩ := hS η hη0
  have hSM : Tendsto (fun j ↦ 3 * B * ∫ ω in toMeasurable P (S j), M ω ∂P) atTop (𝓝 0) := by
    have := (hM.tendsto_setIntegral_nhds_zero (s := fun j ↦ toMeasurable P (S j))
      (by simpa only [Function.comp_def, measure_toMeasurable] using hS0)).const_mul (3 * B)
    simpa using this
  filter_upwards [h, hSj, (tendsto_order.1 hSM).2 (ε / 2) (by positivity)] with j
    ⟨hL, hL0, hL1, hφ, hψ, hb⟩ hj hsmall
  have hLφ : Integrable (fun ω ↦ L j ω * φ j ω) P :=
    hL.mul_bdd (c := B) hφ (hb.mono fun ω hω ↦ hω.1)
  have hMψ : Integrable (fun ω ↦ M ω * ψ j ω) P :=
    hM.mul_bdd (c := B) hψ (hb.mono fun ω hω ↦ hω.2)
  have hSm : MeasurableSet (toMeasurable P (S j)) := measurableSet_toMeasurable _ _
  have hbound : ∀ᵐ ω ∂P, |L j ω * φ j ω - M ω * ψ j ω| ≤
      B * (L j ω - M ω) + (2 * B + 1) * η * M ω +
        3 * B * (toMeasurable P (S j)).indicator M ω := by
    filter_upwards [hL0, hb, hj] with ω h0 ⟨hb1, hb2⟩ hgood
    have hm := hM0 ω
    by_cases hω : ω ∈ toMeasurable P (S j)
    · rw [Set.indicator_of_mem hω]
      have h1 : |L j ω * φ j ω| ≤ L j ω * B := by
        rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hb1 h0
      have h2 : |M ω * ψ j ω| ≤ M ω * B := by
        rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left hb2 hm
      have h3 : 0 ≤ (2 * B + 1) * η * M ω := by positivity
      have h4 : 0 ≤ B * M ω := by positivity
      linarith [abs_sub (L j ω * φ j ω) (M ω * ψ j ω)]
    · rw [Set.indicator_of_notMem hω]
      obtain ⟨g1, g2⟩ := hgood fun hmem ↦ hω (subset_toMeasurable _ _ hmem)
      have hηM : 0 ≤ η * M ω := by positivity
      have h1 : |L j ω - M ω| ≤ (L j ω - M ω) + 2 * (η * M ω) := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : |(L j ω - M ω) * φ j ω| ≤ ((L j ω - M ω) + 2 * (η * M ω)) * B := by
        rw [abs_mul]
        exact mul_le_mul h1 hb1 (abs_nonneg _) ((abs_nonneg _).trans h1)
      have h3 : |M ω * (φ j ω - ψ j ω)| ≤ M ω * η := by
        rw [abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left g2 hm
      have h4 : L j ω * φ j ω - M ω * ψ j ω =
          (L j ω - M ω) * φ j ω + M ω * (φ j ω - ψ j ω) := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
      ring
  have hi1 : Integrable (fun ω ↦ B * (L j ω - M ω)) P := (hL.sub hM).const_mul B
  have hi2 : Integrable (fun ω ↦ (2 * B + 1) * η * M ω) P := hM.const_mul _
  have hi12 : Integrable (fun ω ↦ B * (L j ω - M ω) + (2 * B + 1) * η * M ω) P := hi1.add hi2
  have hi3 : Integrable (fun ω ↦ 3 * B * (toMeasurable P (S j)).indicator M ω) P :=
    (hM.indicator hSm).const_mul _
  rw [Real.dist_eq, sub_zero, ← integral_sub hLφ hMψ]
  calc |∫ ω, (L j ω * φ j ω - M ω * ψ j ω) ∂P|
      ≤ ∫ ω, |L j ω * φ j ω - M ω * ψ j ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (B * (L j ω - M ω) + (2 * B + 1) * η * M ω +
          3 * B * (toMeasurable P (S j)).indicator M ω) ∂P :=
        integral_mono_ae (hLφ.sub hMψ).abs (hi12.add hi3) hbound
    _ = (2 * B + 1) * η + 3 * B * ∫ ω in toMeasurable P (S j), M ω ∂P := by
        rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_sub hL hM, hL1, hM1,
          integral_indicator hSm]
        ring
    _ < ε := by
        have : (2 * B + 1) * η = ε / 2 := by rw [hη]; field_simp
        linarith

/-- If `r_j - R_j → 0` and `ofReal r_j → ℓ` in `[0, ∞]`, then `ofReal R_j → ℓ`. -/
lemma tendsto_ofReal_of_sub {r R : ℕ → ℝ} (h : Tendsto (fun j ↦ R j - r j) atTop (𝓝 0))
    {ℓ : ℝ≥0∞} (hr : Tendsto (fun j ↦ ENNReal.ofReal (r j)) atTop (𝓝 ℓ)) :
    Tendsto (fun j ↦ ENNReal.ofReal (R j)) atTop (𝓝 ℓ) := by
  have h0 : Tendsto (fun j ↦ ENNReal.ofReal |R j - r j|) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h.abs)
    simpa [Function.comp_def] using this
  have hlow := ENNReal.Tendsto.sub hr h0 (Or.inr ENNReal.zero_ne_top)
  have hup := hr.add h0
  rw [tsub_zero] at hlow
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun j ↦ ?_) fun j ↦ ?_
  · refine tsub_le_iff_right.2 (le_trans ?_ ENNReal.ofReal_add_le)
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (R j - r j)])
  · refine le_trans ?_ ENNReal.ofReal_add_le
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (R j - r j)])

end Limits

section Main

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ}
  {c : ℝ} {p : ℕ → ℝ → ℝ → ℝ}

omit [Fintype α] [DecidableEq α] in
/-- The gaps of the local instance `h` are `c (max h - h_k)/√T + o(1/√T)`. -/
lemma tendsto_sqrt_mul_gap [Finite α] (hloc : IsLocalFamily C ν₀ D s c p) {h : α → ℝ}
    (hh : ∀ k, h k ∈ D) (k : α) :
    Tendsto (fun T : ℕ ↦ √T * Bandits.gap (localInstance ν₀ p T h) k) atTop
      (𝓝 (c * ((⨆ i, h i) - h k))) := by
  have := Fintype.ofFinite α
  have hm := fun i ↦ hloc.tendsto_mean (h i) (hh i)
  have hsup : Continuous fun x : α → ℝ ↦ ⨆ i, x i := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  have h1 := ((hsup.tendsto _).comp (tendsto_pi_nhds.2 hm)).sub (hm k)
  have e : c * ((⨆ i, h i) - h k) = (⨆ i, c * h i) - c * h k := by
    rw [mul_sub, Real.mul_iSup_of_nonneg hloc.pos.le]
  rw [e]
  refine h1.congr fun T ↦ ?_
  change (⨆ i, √T * (∫ z, z ∂localLaw ν₀ p T (h i) - ∫ z, z ∂ν₀)) -
      √T * (∫ z, z ∂localLaw ν₀ p T (h k) - ∫ z, z ∂ν₀) =
    √T * ((⨆ i, ∫ z, z ∂localLaw ν₀ p T (h i)) - ∫ z, z ∂localLaw ν₀ p T (h k))
  rw [← Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _), ← ciSup_sub (Finite.bddAbove_range _)]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **The coupling estimate of [INC-P017, Lemma `lem:transfer`] at one time**: along simulated
policies as in `exists_simulated_coupling`, the regrets `R_j` over `n_j ≤ T_j` rounds in the local
instance `h`, divided by `√T_j`, and `c` times the risks `r_j` have the same limits. -/
lemma exists_tendsto_regret_sub (hM : IsStrongModel α P U Y) (hloc : IsLocalFamily C ν₀ D s c p)
    {h : α → ℝ} (hh : ∀ k, h k ∈ D) {T : ℕ → ℕ} (hT1 : ∀ j, 1 ≤ T j)
    (hT : Tendsto T atTop atTop) (alg : ℕ → Learning.Algorithm Unit α ℝ) {n : ℕ → ℕ}
    (hn : ∀ j, n j ≤ T j) {V : ℝ} {u₀ : ℕ → ℝ → ℕ → I} {Z : ℕ → Ω → ℕ → α → ℝ}
    {τ E W : ℕ → α → Ω → ℝ} (hm : ∀ j, Measurable fun ω ↦ (u₀ j (U ω), Z j ω))
    (hlaw : ∀ j, P.map (fun ω ↦ (u₀ j (U ω), fun a (i : Fin (T j)) ↦ Z j ω i a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin (T j) ↦ ν₀))
    (hEm : ∀ j k, Measurable (E j k)) (hWm : ∀ j k, Measurable (W j k))
    (hτm : ∀ j k, AEMeasurable (τ j k) P)
    (hE : ∀ j k, ∫⁻ ω, ENNReal.ofReal (E j k ω ^ 2) ∂P ≤ ENNReal.ofReal (V / T j))
    (hW : ∀ j k, ∫⁻ ω, ENNReal.ofReal ((W j k ω - Y ω k 1) ^ 2) ∂P ≤
      ENNReal.ofReal √(V / T j))
    (hsc : ∀ j, ∀ᵐ ω ∂P, ∀ k, ∑ i : Fin (T j), s (Z j ω i k) = √(T j) * W j k ω)
    (hτ : ∀ j, ∀ᵐ ω ∂P, ∀ k, 0 ≤ τ j k ω ∧ τ j k ω ≤ 1 ∧
      |(Learning.pullCount (Bandits.ArrayModel.action (alg j)) k (n j)
        (u₀ j (U ω), Z j ω) : ℝ) / T j - τ j k ω| ≤ 2 * ∑ i, E j i ω + 1 / T j) :
    ∃ R r : ℕ → ℝ, (∀ᶠ j in atTop, worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) /
        ENNReal.ofReal √(T j) = ENNReal.ofReal (R j)) ∧
      (∀ j, ENNReal.ofReal (r j) = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal
        (Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) *
          ∑ k, ((⨆ i, h i) - h k) * τ j k ω) ∂P) ∧
      Tendsto (fun j ↦ R j - r j) atTop (𝓝 0) := by
  have hPr := hM.isProbabilityMeasure
  have hν₀ := hloc.isProbabilityMeasure
  have hc := hloc.pos
  have hTr : ∀ j, (0 : ℝ) < T j := fun j ↦ by exact_mod_cast hT1 j
  set M : Ω → ℝ := fun ω ↦ Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) with hMdef
  have hYm : ∀ k, Measurable fun ω ↦ Y ω k 1 := fun k ↦
    (continuous_eval_const 1).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y)
  have hMm : Measurable M := Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun k _ ↦ (hYm k).const_mul _).sub_const _)
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω ↦ (Real.exp_pos _).le
  have hMl : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P = 1 := by
    simpa using Incognita.P001.lintegral_exp_cell_eq_one hM h fun _ ↦ 1
  have hint : ∀ {F : Ω → ℝ}, Measurable F → (∀ ω, 0 ≤ F ω) →
      ∫⁻ ω, ENNReal.ofReal (F ω) ∂P = 1 → Integrable F P ∧ ∫ ω, F ω ∂P = 1 :=
    fun hFm hF0 hF ↦ ⟨(lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable
      (ae_of_all _ hF0)).1 (by simp [hF]), by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable, hF]
      simp⟩
  obtain ⟨hMi, hM1⟩ := hint hMm hM0 hMl
  set Δ : α → ℝ := fun k ↦ (⨆ i, h i) - h k with hΔ
  have hΔ0 : ∀ k, 0 ≤ Δ k := Incognita.P001.sub_iSup_nonneg h
  set L : ℕ → Ω → ℝ := fun j ω ↦ ∏ a, ∏ i : Fin (T j), p (T j) (h a) (Z j ω i a) with hL
  set N : ℕ → α → Ω → ℝ := fun j k ω ↦ (Learning.pullCount
    (Bandits.ArrayModel.action (alg j)) k (n j) (u₀ j (U ω), Z j ω) : ℝ) with hN
  have hNm : ∀ j k, Measurable (N j k) := fun j k ↦ measurable_from_top.comp
    ((Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action (alg j)) k (n j)).comp
      (hm j))
  have hN0 : ∀ j k ω, 0 ≤ N j k ω := fun j k ω ↦ Nat.cast_nonneg _
  have hNT : ∀ j k ω, N j k ω ≤ T j := fun j k ω ↦ by
    exact Nat.cast_le.2 ((Learning.pullCount_le _ _ _).trans (hn j))
  have hNT1 : ∀ j k ω, N j k ω / T j ≤ 1 := fun j k ω ↦ (div_le_one (hTr j)).2 (hNT j k ω)
  set g : ℕ → α → ℝ := fun j k ↦ √(T j) * Bandits.gap (localInstance ν₀ p (T j) h) k with hg
  have hglim : ∀ k, Tendsto (fun j ↦ g j k) atTop (𝓝 (c * Δ k)) := fun k ↦
    (tendsto_sqrt_mul_gap hloc hh k).comp hT
  set φ : ℕ → Ω → ℝ := fun j ω ↦ ∑ k, g j k * (N j k ω / T j) with hφ
  set ψ : ℕ → Ω → ℝ := fun j ω ↦ c * ∑ k, Δ k * τ j k ω with hψ
  have hφm : ∀ j, Measurable (φ j) := fun j ↦
    Finset.measurable_sum _ fun k _ ↦ ((hNm j k).div_const _).const_mul _
  have hψm : ∀ j, AEMeasurable (ψ j) P := fun j ↦
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hτm j k).const_mul _).const_mul _
  -- the laws of the instance, for `j` large
  have hev : ∀ᶠ j in atTop, ∀ a, Measurable (p (T j) (h a)) ∧ (∀ z, 0 ≤ p (T j) (h a) z) ∧
      IsProbabilityMeasure (localLaw ν₀ p (T j) (h a)) := eventually_all.2 fun a ↦
    (hT.eventually (hloc.eventually_law (h a) (hh a))).mono fun j hj ↦ ⟨hj.1, hj.2.1, hj.2.2.1⟩
  have hrow : ∀ j, Measurable fun ω ↦ (u₀ j (U ω), fun a (i : Fin (T j)) ↦ Z j ω i a) :=
    fun j ↦ (show Measurable fun x : (ℕ → I) × (ℕ → α → ℝ) ↦
      (x.1, fun a (i : Fin (T j)) ↦ x.2 i a) by fun_prop).comp (hm j)
  have hZm : ∀ j (i : ℕ) a, Measurable fun ω ↦ Z j ω i a := fun j i a ↦
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (measurable_snd.comp (hm j)))
  have hLprop : ∀ᶠ j in atTop, Integrable (L j) P ∧ (∀ ω, 0 ≤ L j ω) ∧ ∫ ω, L j ω ∂P = 1 ∧
      worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) / ENNReal.ofReal √(T j) =
        ENNReal.ofReal (∫ ω, L j ω * φ j ω ∂P) := by
    filter_upwards [hev] with j hj
    have hL0 : ∀ ω, 0 ≤ L j ω := fun ω ↦
      Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun i _ ↦ (hj a).2.1 _
    have hLm : Measurable (L j) := Finset.measurable_prod _ fun a _ ↦
      Finset.measurable_prod _ fun i _ ↦ (hj a).1.comp (hZm j i a)
    have hLo : ∀ ω, ∏ a, ∏ i : Fin (T j), ENNReal.ofReal (p (T j) (h a) (Z j ω i a)) =
        ENNReal.ofReal (L j ω) := fun ω ↦ by
      rw [hL, ENNReal.ofReal_prod_of_nonneg fun a _ ↦ Finset.prod_nonneg fun i _ ↦ (hj a).2.1 _]
      exact Finset.prod_congr rfl fun a _ ↦
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hj a).2.1 _).symm
    have hMk : IsMarkovKernel (localInstance ν₀ p (T j) h) := ⟨fun a ↦ (hj a).2.2⟩
    have hfm : ∀ a, Measurable fun z ↦ ENNReal.ofReal (p (T j) (h a) z) := fun a ↦
      ENNReal.measurable_ofReal.comp (hj a).1
    have hone := lintegral_prod_density_mul_eq (localInstance ν₀ p (T j) h) hfm (fun a ↦ rfl)
      (hrow j) (hlaw j) (G := fun _ ↦ 1) measurable_const
    simp only [mul_one, hLo, lintegral_const, measure_univ] at hone
    obtain ⟨hLi, hL1⟩ := hint hLm hL0 hone
    refine ⟨hLi, hL0, hL1, ?_⟩
    have hreg := integral_regret_eq_sum_gap_mul_lintegral_density (alg j)
      (localInstance ν₀ p (T j) h) hfm (fun a ↦ rfl) (hrow j) (hlaw j) (hn j)
    have hX : ∀ k, (∫⁻ ω, (∏ a, ∏ i : Fin (T j), ENNReal.ofReal (p (T j) (h a) (Z j ω i a))) *
        (Learning.pullCount (Bandits.ArrayModel.action (alg j)) k (n j)
          (u₀ j (U ω), Z j ω) : ℝ≥0∞) ∂P).toReal = ∫ ω, L j ω * N j k ω ∂P := fun k ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ mul_nonneg (hL0 ω) (hN0 j k ω))
        (hLm.mul (hNm j k)).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      rw [hLo, ENNReal.ofReal_mul (hL0 ω), hN, ENNReal.ofReal_natCast]
    simp only [hX] at hreg
    have hw : worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) =
        ENNReal.ofReal (∑ k, Bandits.gap (localInstance ν₀ p (T j) h) k *
          ∫ ω, L j ω * N j k ω ∂P) := by
      rw [worstCaseRegret, iSup_singleton, iSup_pos hMk, ← hreg]
    have hLN : ∀ k, Integrable (fun ω ↦ L j ω * N j k ω) P := fun k ↦
      hLi.mul_bdd (c := T j) (hNm j k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hN0 j k ω)]
        exact hNT j k ω)
    have hR : ∫ ω, L j ω * φ j ω ∂P = ∑ k, g j k / T j * ∫ ω, L j ω * N j k ω ∂P := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ ↦ (hLN k).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw, ← ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 (hTr j)), hR, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : √(T j : ℝ) / T j = 1 / √(T j : ℝ) := Real.sqrt_div_self'
    calc Bandits.gap (localInstance ν₀ p (T j) h) k * (∫ ω, L j ω * N j k ω ∂P) / √(T j : ℝ)
        = Bandits.gap (localInstance ν₀ p (T j) h) k * (1 / √(T j : ℝ)) *
          ∫ ω, L j ω * N j k ω ∂P := by ring
      _ = _ := by rw [← hsq, hg]; ring
  refine ⟨fun j ↦ ∫ ω, L j ω * φ j ω ∂P, fun j ↦ ∫ ω, M ω * ψ j ω ∂P,
    hLprop.mono fun j hj ↦ hj.2.2.2, fun j ↦ ?_, ?_⟩
  · -- the risk
    have hnn : ∀ᵐ ω ∂P, 0 ≤ M ω * ψ j ω := (hτ j).mono fun ω hω ↦ mul_nonneg (hM0 ω)
      (mul_nonneg hc.le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΔ0 k) (hω k).1))
    have hψB : ∀ᵐ ω ∂P, ‖ψ j ω‖ ≤ c * ∑ k, Δ k := (hτ j).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΔ0 k) (hω k).1))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (hΔ0 k) (hω k).2.1) hc.le
    rw [ofReal_integral_eq_lintegral_ofReal
      (hMi.mul_bdd (hψm j).aestronglyMeasurable hψB) hnn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    simp only [hψ]
    ring
  -- the bounds of `φ` and `ψ`
  have hgB : ∀ᶠ j in atTop, ∀ k, |g j k| ≤ c * Δ k + 1 := eventually_all.2 fun k ↦ by
    have h1 := (hglim k).abs
    rw [abs_of_nonneg (mul_nonneg hc.le (hΔ0 k))] at h1
    exact (h1.eventually (gt_mem_nhds (lt_add_one _))).mono fun j hj ↦ le_of_lt hj
  refine tendsto_integral_mul_sub hMi hM0 hM1 (B := ∑ k, (c * Δ k + 1))
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg hc.le (hΔ0 k)) zero_le_one) ?_ ?_
  · filter_upwards [hLprop, hgB] with j hj hgj
    refine ⟨hj.1, ae_of_all _ hj.2.1, hj.2.2.1, (hφm j).aestronglyMeasurable,
      (hψm j).aestronglyMeasurable, (hτ j).mono fun ω hω ↦ ⟨?_, ?_⟩⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg (hN0 j k ω) (hTr j).le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hNT1 j k ω)).trans (hgj k)
    · rw [abs_of_nonneg (mul_nonneg hc.le
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΔ0 k) (hω k).1)), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : c * (Δ k * τ j k ω) ≤ c * Δ k :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hΔ0 k) (hω k).2.1) hc.le
      linarith
  -- the exceptional events
  intro η hη
  set K : ℝ := (Fintype.card α : ℝ) with hK
  set H : ℝ := ∑ k, |h k| with hH
  set S : ℝ := ∑ k, Δ k with hS
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hΔ0 k
  set A : ℝ := K + H + 2 * c * S * K + 1 with hA
  have hcSK : 0 ≤ 2 * c * S * K := by positivity
  have hA0 : 0 < A := by positivity
  set δ : ℝ := η / (2 * A) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : δ * A = η / 2 := by rw [hδ]; field_simp
  let B₁ : ℕ → α → Set Ω := fun j k ↦ {ω | (fun i : Fin (T j) ↦ Z j ω i k) ∈
    {y : Fin (T j) → ℝ | (∃ i, p (T j) (h k) (y i) = 0) ∨ δ ≤ |∑ i, Real.log (p (T j) (h k) (y i)) -
      h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2|}}
  let B₂ : ℕ → α → Set Ω := fun j k ↦ {ω | δ ≤ |W j k ω - Y ω k 1|}
  let B₃ : ℕ → α → Set Ω := fun j k ↦ {ω | δ ≤ |E j k ω|}
  have hVT : Tendsto (fun j ↦ V / T j) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hT).const_div_atTop V
  have hB₁ : ∀ k, Tendsto (fun j ↦ P (B₁ j k)) atTop (𝓝 0) := fun k ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hloc.tendsto_logLikelihood (h k) (hh k) δ hδ0).comp hT)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev] with j hj
    have hpm := (hj k).1
    have hsm := hloc.measurable_score
    have hAm : MeasurableSet {y : Fin (T j) → ℝ | (∃ i, p (T j) (h k) (y i) = 0) ∨
        δ ≤ |∑ i, Real.log (p (T j) (h k) (y i)) -
          h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2|} := by
      have hf : Measurable fun y : Fin (T j) → ℝ ↦ |∑ i, Real.log (p (T j) (h k) (y i)) -
          h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2| := by fun_prop
      rw [Set.ofPred_or, Set.ofPred_exists]
      refine MeasurableSet.union ?_ (measurableSet_le measurable_const hf)
      exact MeasurableSet.iUnion fun i ↦
        measurableSet_eq_fun (hpm.comp (measurable_pi_apply i)) measurable_const
    refine (measure_row_mem_eq (hrow j) (hlaw j) k hAm).trans_le (measure_mono fun ζ hζ ↦ ?_)
    refine ⟨T j, le_rfl, hζ.imp (fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩) fun h1 ↦ ?_⟩
    beta_reduce at h1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (p (T j) (h k) (ζ i))) (T j),
      Fin.sum_univ_eq_sum_range (fun i ↦ s (ζ i)) (T j)] at h1
    have hTj := (hTr j).ne'
    rwa [show h k ^ 2 * (T j : ℝ) / (2 * T j) = h k ^ 2 / 2 by field_simp]
  have hB₂ : ∀ k, Tendsto (fun j ↦ P (B₂ j k)) atTop (𝓝 0) := fun k ↦
    tendsto_measure_le_abs_of_lintegral_sq_le (fun j ↦ (hWm j k).sub (hYm k))
      (by simpa using hVT.sqrt) (fun j ↦ hW j k) hδ0
  have hB₃ : ∀ k, Tendsto (fun j ↦ P (B₃ j k)) atTop (𝓝 0) := fun k ↦
    tendsto_measure_le_abs_of_lintegral_sq_le (fun j ↦ hEm j k) hVT (fun j ↦ hE j k) hδ0
  refine ⟨fun j ↦ ⋃ k, (B₁ j k ∪ B₂ j k ∪ B₃ j k), ?_, ?_⟩
  · have hlim : Tendsto (fun j ↦ ∑ k, (P (B₁ j k) + P (B₂ j k) + P (B₃ j k))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ ((hB₁ k).add (hB₂ k)).add (hB₃ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun j ↦ (measure_iUnion_fintype_le _ _).trans ?_
    exact Finset.sum_le_sum fun k _ ↦ (measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)
  have herr : Tendsto (fun j ↦ ∑ k, |g j k - c * Δ k| + c * S / T j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ∑ k, |g j k - c * Δ k|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦
        ((hglim k).sub (tendsto_const_nhds (x := c * Δ k))).abs
    simpa using h1.add ((tendsto_natCast_atTop_atTop.comp hT).const_div_atTop (c * S))
  filter_upwards [hev, (tendsto_order.1 herr).2 (η / 2) (by positivity)] with j hj hjerr
  filter_upwards [hsc j, hτ j] with ω hs hτω hω
  simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hω
  constructor
  · -- the likelihood ratio
    have hpos : ∀ k (i : Fin (T j)), 0 < p (T j) (h k) (Z j ω i k) := fun k i ↦
      lt_of_le_of_ne ((hj k).2.1 _) fun h0 ↦ (hω k).1.1 (Or.inl ⟨i, h0.symm⟩)
    have hLexp : L j ω = Real.exp (∑ k, ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hpos k i)).symm
    have hk : ∀ k, h k * Y ω k 1 - h k ^ 2 / 2 - δ * (1 + |h k|) ≤
        ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) := fun k ↦ by
      have h1 : |∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) -
          h k / √(T j) * ∑ i : Fin (T j), s (Z j ω i k) + h k ^ 2 / 2| < δ :=
        not_le.1 fun hle ↦ (hω k).1.1 (Or.inr hle)
      have h2 : |W j k ω - Y ω k 1| < δ := not_le.1 (hω k).1.2
      have hsq : √(T j : ℝ) ≠ 0 := (Real.sqrt_pos.2 (hTr j)).ne'
      rw [hs k, ← mul_assoc, div_mul_cancel₀ _ hsq] at h1
      have h3 : |h k * (W j k ω - Y ω k 1)| ≤ |h k| * δ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
      have h4 := (abs_lt.1 h1).1
      have h5 := (abs_le.1 h3).1
      linarith
    have hsum : ∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2 - δ * (K + H) ≤
        ∑ k, ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ ↦ hk k)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_div]
      simp [hK, hH]
    have hLM : M ω * Real.exp (-(δ * (K + H))) ≤ L j ω := by
      rw [hLexp, hMdef, ← Real.exp_add, ← sub_eq_add_neg]
      exact Real.exp_le_exp.2 hsum
    have h1 : 1 - η ≤ Real.exp (-(δ * (K + H))) := by
      have h2 := Real.add_one_le_exp (-(δ * (K + H)))
      have h3 : δ * (K + H) ≤ δ * A := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
    linarith [mul_le_mul_of_nonneg_left h1 (hM0 ω)]
  · -- the allocations
    have hEs : ∑ i, E j i ω ≤ K * δ := by
      refine (Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (not_le.1 (hω i).2).le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hterm : ∀ k, |g j k * (N j k ω / T j) - c * (Δ k * τ j k ω)| ≤
        |g j k - c * Δ k| + c * Δ k * (2 * (K * δ) + 1 / T j) := fun k ↦ by
      have e : g j k * (N j k ω / T j) - c * (Δ k * τ j k ω) =
          (g j k - c * Δ k) * (N j k ω / T j) + c * Δ k * (N j k ω / T j - τ j k ω) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (div_nonneg (hN0 j k ω) (hTr j).le)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hNT1 j k ω)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le (hΔ0 k))]
        exact mul_le_mul_of_nonneg_left ((hτω k).2.2.trans (by linarith))
          (mul_nonneg hc.le (hΔ0 k))
    have hsum : |φ j ω - ψ j ω| ≤
        ∑ k, |g j k - c * Δ k| + c * S * (2 * (K * δ) + 1 / T j) := by
      simp only [hφ, hψ]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : δ * (2 * c * S * K) ≤ δ * A := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have h2 : c * S * (2 * (K * δ) + 1 / T j) = δ * (2 * c * S * K) + c * S / T j := by ring
    linarith

/-- [INC-P017, Lemma `lem:transfer`] Let `ν₀, D, s`, the constant `c > 0` and the laws `ν^{(T,y)}`
be as in Lemma `lem:local`, let `T_j → ∞` and let `π_j` be policies. There are `Q ∈ 𝒲` and a
subsequence along which, for all `u ∈ (0, 1]` and `h ∈ D^K`,
`R_{⌊u T_j⌋}(π_j, ν^{(T_j,h)}) / √T_j → c r_u(Q, h)`. -/
theorem transfer_regret
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {ν₀ : MeasureTheory.Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ}
    {c : ℝ} {p : ℕ → ℝ → ℝ → ℝ}
    (hloc : Incognita.StochasticBandits.IsLocalFamily C ν₀ D s c p)
    {T : ℕ → ℕ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (alg : ℕ → Learning.Algorithm Unit α ℝ) :
    ∃ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) (φ : ℕ → ℕ),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧ StrictMono φ ∧
      ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ, (∀ k, h k ∈ D) →
        Filter.Tendsto (fun j ↦
          Incognita.StochasticBandits.worstCaseRegret (alg (φ j))
              {Incognita.StochasticBandits.localInstance ν₀ p (T (φ j)) h}
              ⌊(u : ℝ) * T (φ j)⌋₊ /
            ENNReal.ofReal (Real.sqrt (T (φ j))))
          Filter.atTop
          (nhds (ENNReal.ofReal c * Incognita.StochasticBandits.LimitGame.riskAt Q h u)) := by
  have hν₀ := hloc.isProbabilityMeasure
  obtain ⟨P, U, Y, hM⟩ := Incognita.P001.exists_isStrongModel α
  obtain ⟨V, hV⟩ := exists_simulated_coupling hM ν₀ hloc.measurable_score hloc.integral_score
    hloc.integral_score_sq hloc.integrable_score_pow
  -- the horizons are at least `1` after a change of finitely many terms
  set T' : ℕ → ℕ := fun j ↦ max (T j) 1 with hT'
  have hT'1 : ∀ j, 1 ≤ T' j := fun j ↦ le_max_right _ _
  have hTT' : ∀ᶠ j in atTop, T' j = T j :=
    (hT.eventually_ge_atTop 1).mono fun j hj ↦ max_eq_left hj
  have hT'lim : Tendsto T' atTop atTop := hT.congr' (hTT'.mono fun j hj ↦ hj.symm)
  choose Qs u₀ Z τ E W hQs hm hlaw hEm hWm hτm hE hW hsc hτ hrisk using
    fun j ↦ hV (T' j) (hT'1 j) (alg j)
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_riskAt_unit Qs hQs
  refine ⟨Q, φ, hQ, hφ, fun u hu h hh ↦ ?_⟩
  have hn : ∀ j, ⌊(u : ℝ) * T' j⌋₊ ≤ T' j := fun j ↦
    (Nat.floor_le_floor (mul_le_of_le_one_left (Nat.cast_nonneg _) u.property.2)).trans_eq
      (Nat.floor_natCast _)
  obtain ⟨R, r, hR, hr, hsub⟩ := exists_tendsto_regret_sub hM hloc hh hT'1 hT'lim alg hn hm hlaw
    hEm hWm (fun j ↦ hτm j u) hE hW hsc (fun j ↦ (hτ j).mono fun ω hω ↦ hω u)
  have hr' : Tendsto (fun j ↦ ENNReal.ofReal (r (φ j))) atTop
      (𝓝 (ENNReal.ofReal c * riskAt Q h u)) := by
    simp_rw [hr, ← hrisk _ u hu h]
    exact ENNReal.Tendsto.const_mul (hlim u hu h) (Or.inr ENNReal.ofReal_ne_top)
  refine (tendsto_ofReal_of_sub (hsub.comp hφ.tendsto_atTop) hr').congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hR, hφ.tendsto_atTop.eventually hTT'] with j hj hTj
  rw [hTj] at hj
  exact hj.symm

end Main

end Incognita.Exploration.P017
