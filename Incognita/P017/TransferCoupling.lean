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
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# P017, `lem:transfer`: the simulated policy of a learner, at all times

First half of the proof of [INC-P017, Lemma `lem:transfer`]. One strong model `(P, U, Y)` carries,
for every learner and every horizon `T`, its simulated policy `Q ∈ 𝒲` (INC-P001, Definition
`def:lowsim`), whose rewards have the law `ν₀` and the scores `√T (Y_k(ϱ_{i+1}) - Y_k(ϱ_i))`.

* `riskAt_map_eq_of_tendsto_run`: the risk of the simulated policy at the time `u` is
  `E[M_h ∑_k (max h - h_k) τ_k(u)]`, `M_h = exp(∑_k h_k Y_k(1) - ½ ∑_k h_k²)`.
* `abs_pullCount_sub_simAlloc_le`: the pull counts at the round `⌊u T⌋` are close to `T τ(u)`.
* `lintegral_prod_density_mul_eq`, `integral_regret_eq_sum_gap_mul_lintegral_density`: the regret
  over `n ≤ T` rounds, read under `P` with the likelihood ratio `L` of the first `T` rows.
* `exists_simulated_coupling`: all the estimates of the simulated policy, in one statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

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
  have hYm : ∀ k, Measurable fun ω ↦ Y ω k 1 := fun k ↦
    (continuous_eval_const 1).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y)
  have hMh_m : Measurable Mh := by fun_prop
  have hlc : Continuous fun ω : Omega α ↦ lossAt h u ω := by unfold lossAt; fun_prop
  have hlm : Measurable[filtration α u] fun ω : Omega α ↦ ENNReal.ofReal (lossAt h u ω) :=
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_comp_coord (g := fun p ↦
      ∑ k, ((⨆ i, h i) - h k) * p.2 k) (by fun_prop) u).measurable
  have hlm' : Measurable fun ω : Omega α ↦ ENNReal.ofReal (lossAt h u ω) :=
    ENNReal.measurable_ofReal.comp hlc.measurable
  -- the risks of the discrete policies, read under `ℙ_0`
  have hrisk : ∀ m, riskAt (Qs m : Measure (Omega α)) h u =
      ∫⁻ ω, ENNReal.ofReal (Mh ω * lossAt h u ((π m).run (U ω) (Y ω))) ∂P := fun m ↦ by
    have h2 := (Incognita.P001.discrete_likelihood P U Y hM (π m) h).2.1
    have hdr : Measurable fun ω ↦ (π m).run (U ω) (drift α h (Y ω)) :=
      (π m).measurable_run.comp
        (hM.measurable_U.prodMk (Incognita.P001.measurable_drift hM h))
    have h3 := Incognita.P001.lintegral_drift_stop_one hM h
      (F := fun p ↦ ENNReal.ofReal (lossAt h u ((π m).run p.1 p.2)))
      (hlm'.comp (π m).measurable_run)
    simp only [Incognita.P001.run_stop_one] at h3
    calc riskAt (Qs m : Measure (Omega α)) h u
        = ∫⁻ ω, ENNReal.ofReal (lossAt h u ω) ∂((π m).law P U Y).withDensity
            (fun ω ↦ ENNReal.ofReal (likelihood α h ω)) := by
          rw [lintegral_withDensity_eq_lintegral_mul _
            (Incognita.P001.measurable_ofReal_likelihood h) hlm']
          exact (lintegral_congr fun ω ↦ ENNReal.ofReal_mul (Real.exp_pos _).le).trans
            (lintegral_likelihood_mul (hQs m) h u hlm).symm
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
  have hnT : n ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left hT0.le u.property.2)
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
  have h5 : |S n - u| ≤ ∑ k, D k + 1 / T :=
    (abs_sub_le _ _ _).trans (add_le_add h1 ((abs_sub_comm _ _).trans_le h2))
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
  have hF : ∀ a, Measurable fun y : Fin T → ℝ ↦ ∏ j, f a (y j) := by fun_prop
  have hD : Measurable fun y : α → Fin T → ℝ ↦ ∏ a, ∏ j, f a (y a j) := by fun_prop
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
  rw [← hmap, Measure.map_apply (by fun_prop) hA] at h1
  exact h1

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

end Incognita.P017
