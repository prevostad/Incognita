/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RewardEmbedding
public import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-! # P001, `thm:u-transfer`(ii): the regret of the discretization of a continuous policy

For a batched policy `π` with continuous rules, the regret of its discretization `π_T[m₀, σ]`
(`ScreenCore.coreArm`) on an instance `ν` is `σ √T (r(π, h; v) + o(1))`, where
`h_k = (μ_k - m₀) √T / σ` and `v_k = Var(ν_k) / σ²` are the local parameters of `ν`, uniformly over
the instances with `|h_k| ≤ M`, `v_k ∈ [v_min, v_max]`, `v_min > 0`, and
`E_{ν_k} (X - μ_k)⁴ ≤ C₄ σ⁴` (`transfer_discretization`).

The proof is by sequences, as in the paper; the coupling is another one.

* **Rewards read on Brownian paths** (`exists_reward_marks`): by Skorokhod's embedding, the rewards
  of the arm `k` are `μ_k + σ √v_k √T (y_k(ϱ_{i+1}) - y_k(ϱ_i))` for a Brownian path `y_k` that
  does not depend on `T`, with `E[max_{n ≤ T} (ϱ_n - n/T)²] = O(1/T)`. Along a sequence with
  `T_n ≥ 2^n` the errors are summable, so the marks converge almost surely
  (`ae_tendsto_zero_of_lintegral_le`). The paper uses the martingale functional central limit
  theorem and Skorokhod's representation theorem, with third moments; the embedding uses fourth
  moments and `v_min > 0`, which the application (`thm:u-upper`) provides.
* **Convergence on every path** (`tendsto_loss_marks`): the interpolated partial sums converge to
  `h_k s + √v_k y_k(s)`, so the pulls converge to the allocation of `π`
  (`tendsto_pullCount_coreArm`).
* **Dominated convergence**, on the paths and then in the randomization
  (`tendsto_randomizedRegret_coreArm`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Learning Finset Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

/-- Nonnegative variables `F_n` with `E F_n ≤ C / T_n`, `T_n ≥ 2^n`, tend to `0` almost surely: the
means are summable, so `TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top` applies. -/
lemma ae_tendsto_zero_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) {C : ℝ} (hC : 0 ≤ C) {T : ℕ → ℕ}
    (hT : ∀ n, 2 ^ n ≤ T n) (hle : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (C / T n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 0) := by
  have hs : Summable fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left C
  refine TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top (fun n ↦ (hF n).aemeasurable)
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n ↦
      (hle n).trans (ENNReal.ofReal_le_ofReal ?_)))
  have h1 : (2 : ℝ) ^ n ≤ T n := by exact_mod_cast hT n
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  gcongr

section Path

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

/-- **Convergence of the loss on every path.** Let the discretization `π_T[m₀, σ]` read the rewards
`m₀ + σ h_k / √T + σ √v_k √T (y_k(ϱ_{i+1}) - y_k(ϱ_i))` of continuous paths `y_k`, `y_k(0) = 0`, at
marks with `ϱ_0 = 0`. Along a filter with `T → ∞`, `h → h₀`, `v → v₀` and
`max_{n ≤ T} |ϱ_n - n/T| → 0`, the loss `∑_k (max h - h_k) N_k(T)/T` converges to the loss of `π` on
the paths `h₀_k s + √v₀_k y_k(s)`. -/
lemma tendsto_loss_marks {u : ℝ}
    (hu : ∀ i : Fin π.grid.m, Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩))
    {ι : Type*} {L : Filter ι} {T : ι → ℕ} (hT : Tendsto T L atTop) {m₀ sc : ι → ℝ}
    (hsc : ∀ l, 0 < sc l) {h v : ι → α → ℝ} {h₀ v₀ : α → ℝ} (hh : Tendsto h L (𝓝 h₀))
    (hv : Tendsto v L (𝓝 v₀)) {y : α → C(ℝ≥0, ℝ)} (hy : ∀ k, y k 0 = 0)
    {ϱ : ι → α → ℕ → ℝ≥0} (hϱ0 : ∀ l k, ϱ l k 0 = 0)
    (hϱ : ∀ k, ∀ δ > 0, ∀ᶠ l in L, ∀ n ≤ T l, |(ϱ l k n : ℝ) - n / T l| ≤ δ)
    {x : ι → α → ℕ → ℝ} (hx : ∀ l k i, x l k i = m₀ l + sc l * h l k / √(T l) +
      sc l * √(v l k) * (√(T l) * (y k (ϱ l k (i + 1)) - y k (ϱ l k i))))
    {V : ι → ℕ → α} (hV : ∀ l, V l = coreArm e π (T l) (m₀ l) (sc l) u
      fun s _ ↦ x l (V l s) (pullCount (fun j (_ : Unit) ↦ V l j) (V l s) s ())) :
    Tendsto (fun l ↦ ∑ k, ((⨆ i, h l i) - h l k) *
      ((pullCount (fun j (_ : Unit) ↦ V l j) k (T l) () : ℝ) / T l)) L
      (𝓝 (loss α h₀ (π.run u (varDrift α h₀ v₀ y)))) := by
  have hTpos : ∀ᶠ l in L, 0 < T l := hT.eventually_gt_atTop 0
  -- the error of the interpolated sums of the increments
  set R : ι → α → C(ℝ≥0, ℝ) := fun l k ↦ ⟨fun c ↦ ∑ i ∈ range (T l),
    (y k (ϱ l k (i + 1)) - y k (ϱ l k i)) *
      min (max (((min c 1 : ℝ≥0) : ℝ) * T l - i) 0) 1 - y k (min c 1), by fun_prop⟩ with hR
  have hR0 : ∀ k, Tendsto (fun l ↦ R l k) L (𝓝 0) := fun k ↦ by
    refine ContinuousMap.tendsto_of_tendstoLocallyUniformly
      (TendstoUniformly.tendstoLocallyUniformly (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_))
    obtain ⟨δ, hδ, hδy⟩ := exists_forall_abs_interp_sub_le (y k) (half_pos hε)
    have h2 : ∀ᶠ l in L, (2 : ℝ) / T l ≤ δ :=
      (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hT).eventually
        (gt_mem_nhds hδ)).mono fun l hl ↦ hl.le
    filter_upwards [hTpos, hϱ k δ hδ, h2] with l hl hl1 hl2 c
    have h3 := hδy (T l) (ϱ l k) hl hl1 hl2 (min c 1) (min_le_right _ _)
    rw [hϱ0, hy, sub_zero] at h3
    simp only [ContinuousMap.zero_apply, hR, ContinuousMap.coe_mk, dist_zero_left, Real.norm_eq_abs]
    linarith
  have hlim : Tendsto (fun l k ↦ varDrift α (h l) (v l) y k + √(v l k) • R l k) L
      (𝓝 (varDrift α h₀ v₀ y)) := by
    refine tendsto_pi_nhds.2 fun k ↦ ?_
    have h1 := (tendsto_pi_nhds.1 (((continuous_varDrift y).tendsto (h₀, v₀)).comp
      (hh.prodMk_nhds hv)) k).add
        (((Real.continuous_sqrt.tendsto _).comp (tendsto_pi_nhds.1 hv k)).smul (hR0 k))
    rw [smul_zero, add_zero] at h1
    exact h1
  -- the interpolated partial sums of the rewards
  have hz : ∀ᶠ l in L, ∀ k, ∀ c : ℝ≥0, c ≤ 1 →
      (varDrift α (h l) (v l) y k + √(v l k) • R l k) c =
        (sc l * √(T l))⁻¹ * ∑ i ∈ range (T l), (x l k i - m₀ l) *
          min (max ((c : ℝ) * T l - i) 0) 1 := by
    filter_upwards [hTpos] with l hl k c hc
    have hTr : (0 : ℝ) < T l := Nat.cast_pos.2 hl
    have hsq : 0 < √(T l : ℝ) := Real.sqrt_pos.2 hTr
    have hsc' := hsc l
    -- the weights add up to `c T`
    have hw : ∑ i ∈ range (T l), min (max ((c : ℝ) * T l - i) 0) 1 = c * T l := by
      obtain ⟨θ, -, a, b, -, -, -, -, hab, hw⟩ := exists_interp hl hc
      have h1 := hw fun t ↦ (t : ℝ)
      rw [NNReal.coe_zero, sub_zero, hab] at h1
      refine Eq.trans ?_ (congrArg (· * (T l : ℝ)) h1)
      simp only [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      field_simp
      ring
    have h1 : ∑ i ∈ range (T l), (x l k i - m₀ l) * min (max ((c : ℝ) * T l - i) 0) 1 =
        sc l * h l k / √(T l) * (c * T l) + sc l * √(v l k) * √(T l) *
          ∑ i ∈ range (T l), (y k (ϱ l k (i + 1)) - y k (ϱ l k i)) *
            min (max ((c : ℝ) * T l - i) 0) 1 := by
      refine Eq.trans ?_ (congrArg (fun a ↦ sc l * h l k / √(T l) * a + _) hw)
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [hx]; ring
    rw [h1]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hR, varDrift,
      ContinuousMap.coe_mk, min_eq_left hc]
    have h2 : √(T l : ℝ) ^ 2 = T l := Real.sq_sqrt hTr.le
    field_simp
    rw [h2]
    ring
  have hsup : Continuous fun h : α → ℝ ↦ ⨆ k, h k := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  refine tendsto_finsetSum _ fun k _ ↦ Tendsto.mul ?_ ?_
  · exact ((hsup.sub (continuous_apply k)).tendsto h₀).comp hh
  · exact tendsto_pullCount_coreArm e π hu hT hV (fun _ _ _ ↦ rfl) hz hlim k

end Path

section Regret

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α)) (π : DiscretePolicy α)

/-- The arm of the round `n` of the discretization `π_T[m₀, σ]`, read from the rewards of the
history, is jointly measurable in the randomization and the history. -/
lemma measurable_coreArm_histReward (T : ℕ) (m₀ sc : ℝ) (n : ℕ) :
    Measurable fun p : ℝ × (Hist Unit α ℝ n × Unit) ↦ coreArm e π T m₀ sc p.1
      (fun s _ ↦ LMLExplore.Bandits.histReward p.2.1 s) n :=
  (measurable_coreArmOf e π T n).comp (measurable_coreProps_comp e π T sc measurable_const
    measurable_fst (Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦
      (measurable_pi_apply s).comp ((LMLExplore.Bandits.measurable_histReward n).comp
        (measurable_fst.comp measurable_snd))) π.grid.m)

/-- The arm of the round `n` of the discretization `π_T[m₀, σ]` is measurable in the history, for
each value `u` of the randomization. -/
lemma measurable_coreArm_histReward_left (T : ℕ) (m₀ sc u : ℝ) (n : ℕ) :
    Measurable fun p : Hist Unit α ℝ n × Unit ↦ coreArm e π T m₀ sc u
      (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) n := by
  have h1 := (measurable_coreArm_histReward e π T m₀ sc n).comp (measurable_prodMk_left (x := u))
  exact h1

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- On a strong model, the risk with variances is an integral over the randomization `u ∈ [0, 1]`,
then over independent Brownian paths. -/
lemma riskVar_eq_lintegral_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (h v : α → ℝ) :
    π.riskVar P U Y h v = ∫⁻ u in Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (loss α h (π.run u (varDrift α h v y)))
        ∂(Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) := by
  have hP := hM.isProbabilityMeasure
  have hD : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ varDrift α h v y :=
    measurable_pi_continuousMap_of_eval fun k s ↦ measurable_const.add
      (((continuous_eval_const s).measurable.comp (measurable_pi_apply k)).const_mul _)
  have hF : Measurable fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal (loss α h (π.run p.1 (varDrift α h v p.2))) :=
    ENNReal.measurable_ofReal.comp ((measurable_loss h).comp
      (π.measurable_run.comp (measurable_fst.prodMk (hD.comp measurable_snd))))
  have hU : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [map_U_eq hM, unitInterval.measurePreserving_subtypeVal.map_eq]
  have h1 := lintegral_map (μ := P) hF (hM.measurable_U.prodMk hM.measurable_Y)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hM.measurable_U.aemeasurable
    hM.measurable_Y.aemeasurable).1 hM.indep, hU, map_Y_eq_pi_wienerMeasure hM,
    lintegral_prod _ hF.aemeasurable] at h1
  exact h1.symm

/-- **The regret of the discretization along a sequence** [INC-P001, proof of `thm:u-transfer`,
Steps 2 to 4]: for horizons `T_n ≥ 2^n` and instances `ν_n` whose local parameters `(h_n, v_n)`
(for the reference `m₀` and the scale `σ`, which may depend on `n`) converge to `(h₀, v₀)`, with
`v_n ≥ v_min > 0` and fourth moments at most `C₄ σ⁴`, the regret of `π_{T_n}[m₀, σ]` divided by
`σ √T_n` tends to `r(π, h₀; v₀)`. -/
lemma tendsto_randomizedRegret_coreArm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (hπ : π.IsPathContinuous)
    {T : ℕ → ℕ} (hT : ∀ n, 2 ^ n ≤ T n) {ν : ℕ → Kernel α ℝ} [∀ n, IsMarkovKernel (ν n)]
    {m₀ sc : ℕ → ℝ} (hsc : ∀ n, 0 < sc n) {h v : ℕ → α → ℝ} {h₀ v₀ : α → ℝ} {vmin C₄ : ℝ}
    (hνL : ∀ n k, MemLp id 4 (ν n k))
    (hmean : ∀ n k, ∫ x, x ∂(ν n k) = m₀ n + sc n * h n k / √(T n))
    (hvar : ∀ n k, Var[id; ν n k] = sc n ^ 2 * v n k) (hvmin : 0 < vmin)
    (hvn : ∀ n k, vmin ≤ v n k)
    (h4 : ∀ n k, ∫ x, (x - ∫ y, y ∂(ν n k)) ^ 4 ∂(ν n k) ≤ C₄ * sc n ^ 4)
    (hh : Tendsto h atTop (𝓝 h₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ (ENNReal.ofReal (sc n * √(T n)))⁻¹ *
      randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
        (fun r p ↦ coreArm e π (T n) (m₀ n) (sc n) u
          (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
        (measurable_coreArm_histReward_left e π (T n) (m₀ n) (sc n) u)) (ν n) (T n)) atTop
      (𝓝 (π.riskVar P U Y h₀ v₀)) := by
  have hI := isProbabilityMeasure_volume_Icc
  have hUq : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hT0 : ∀ n, 0 < T n := fun n ↦ (Nat.two_pow_pos n).trans_le (hT n)
  have hTr : ∀ n, (0 : ℝ) < T n := fun n ↦ Nat.cast_pos.2 (hT0 n)
  have hsT : ∀ n, 0 < sc n * √(T n : ℝ) := fun n ↦ mul_pos (hsc n) (Real.sqrt_pos.2 (hTr n))
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.lt_two_pow_self).le.trans (hT n)) tendsto_id
  set μ := TauCeti.wienerMeasure.prod
    (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1]) with hμ
  set Q : Measure (α → C(ℝ≥0, ℝ) × (ℕ → ℝ)) := Measure.pi fun _ ↦ μ with hQ
  -- the marks of every arm
  have hsd : ∀ n k, 0 < sc n * √(v n k) := fun n k ↦
    mul_pos (hsc n) (Real.sqrt_pos.2 (hvmin.trans_le (hvn n k)))
  choose ϱ hϱm hϱ0 hlaw hbd using fun n k ↦ exists_reward_marks (hνL n k) (hmean n k) (hsd n k)
    (by rw [hvar, mul_pow, Real.sq_sqrt (hvmin.trans_le (hvn n k)).le]) (hT0 n)
  -- the stacks of rewards
  set X : ℕ → (α → C(ℝ≥0, ℝ) × (ℕ → ℝ)) → α → ℕ → ℝ := fun n ω k i ↦
    m₀ n + sc n * h n k / √(T n) + sc n * √(v n k) *
      (√(T n) * ((ω k).1 (ϱ n k (i + 1) (ω k)) - (ω k).1 (ϱ n k i (ω k)))) with hX
  have hXk : ∀ n k, Measurable fun (z : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (i : ℕ) ↦
      m₀ n + sc n * h n k / √(T n) + sc n * √(v n k) *
        (√(T n) * (z.1 (ϱ n k (i + 1) z) - z.1 (ϱ n k i z))) := fun n k ↦
    measurable_pi_iff.2 fun i ↦ measurable_const.add
      ((((continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm n k (i + 1)))).sub
        (continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm n k i)))).const_mul
          _).const_mul _)
  have hXm : ∀ n, Measurable (X n) := fun n ↦
    measurable_pi_iff.2 fun k ↦ (hXk n k).comp (measurable_pi_apply k)
  have hXlaw : ∀ n, Q.map (X n) =
      Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν n k := fun n ↦ by
    have h1 := Measure.infinitePi_map_pi (μ := fun _ : α ↦ μ) (hXk n)
    rw [Measure.infinitePi_eq_pi] at h1
    refine h1.trans (congrArg _ (funext fun k ↦ hlaw n k))
  -- the choices of the learner, and the arms pulled on the stacks
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → (r : ℕ) → (Fin r → α × ℝ) → α, ∀ n u r x, f n u r x =
      coreArm e π (T n) (m₀ n) (sc n) u (fun s _ ↦ if hs : s < r then (x ⟨s, hs⟩).2 else 0) r :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hfm : ∀ n u r, Measurable (f n u r) := fun n u r ↦ by
    simp only [funext (hf n u r)]
    exact (measurable_coreArmOf e π (T n) r).comp (measurable_coreProps_comp e π (T n) (sc n)
      measurable_const measurable_const (Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦ by
        split_ifs <;> fun_prop) π.grid.m)
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ → (α → C(ℝ≥0, ℝ) × (ℕ → ℝ)) → ℕ → α, ∀ n u ω s,
      V n u ω s = f n u s (stackHist (f n u) (X n ω) s) := ⟨_, fun _ _ _ _ ↦ rfl⟩
  set F : ℕ → ℝ → (α → C(ℝ≥0, ℝ) × (ℕ → ℝ)) → ℝ≥0∞ := fun n u ω ↦ ENNReal.ofReal
    (∑ k, ((⨆ i, h n i) - h n k) *
      ((pullCount (fun j (_ : Unit) ↦ V n u ω j) k (T n) () : ℝ) / T n)) with hF
  -- the regret for a value of the randomization
  set alg : ℕ → ℝ → Algorithm Unit α ℝ := fun n u ↦ Algorithm.deterministic
    (fun r p ↦ coreArm e π (T n) (m₀ n) (sc n) u
      (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
    (measurable_coreArm_histReward_left e π (T n) (m₀ n) (sc n) u) with halg
  have hgap : ∀ n k, Bandits.gap (ν n) k = sc n / √(T n) * ((⨆ i, h n i) - h n k) := fun n k ↦ by
    have h1 : ∀ k, ∫ x, id x ∂(ν n k) = sc n / √(T n) * h n k + m₀ n := fun k ↦ by
      simp only [id, hmean]
      ring
    have h2 : 0 ≤ sc n / √(T n : ℝ) := div_nonneg (hsc n).le (Real.sqrt_nonneg _)
    have h3 : (⨆ i, sc n / √(T n) * h n i + m₀ n) = sc n / √(T n) * (⨆ i, h n i) + m₀ n :=
      (Monotone.map_ciSup_of_continuousAt (f := fun y ↦ sc n / √(T n : ℝ) * y + m₀ n)
        (by fun_prop) (fun _ _ hxy ↦ by dsimp only; gcongr) (Set.finite_range _).bddAbove).symm
    simp only [Bandits.gap, h1, h3]
    ring
  have hreg : ∀ n u, Measurable (F n u) ∧
      ENNReal.ofReal (∫ ω, Bandits.regret (ν n) IT.action (T n) ω
        ∂(trajMeasure (alg n u) (Environment.bandit (ν n)))) =
        ENNReal.ofReal (sc n * √(T n)) * ∫⁻ ω, F n u ω ∂Q := fun n u ↦ by
    obtain ⟨h1, h2⟩ := regret_eq_lintegral_stack (hXm n) (hXlaw n) (T n) (hfm n u) (hV n u)
    have hS : ∀ ω, ∑ k, Bandits.gap (ν n) k *
        pullCount (fun j (_ : Unit) ↦ V n u ω j) k (T n) () = sc n * √(T n) *
          ∑ k, ((⨆ i, h n i) - h n k) *
            ((pullCount (fun j (_ : Unit) ↦ V n u ω j) k (T n) () : ℝ) / T n) := fun ω ↦ by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hgap, div_eq_mul_inv, show (√(T n : ℝ))⁻¹ = √(T n) / T n by
        rw [Real.sqrt_div_self', one_div]]
      ring
    simp_rw [hS] at h1 h2
    refine ⟨ENNReal.measurable_ofReal.comp ?_, ?_⟩
    · simpa only [inv_mul_cancel_left₀ (hsT n).ne'] using h1.const_mul (sc n * √(T n))⁻¹
    · have h3 : alg n u = Algorithm.deterministic (fun r p ↦ f n u r (histPairs p.1))
          fun r ↦ (hfm n u r).comp ((measurable_histPairs r).comp measurable_fst) := by
        simp only [halg, hf, LMLExplore.Bandits.histReward_def]
        rfl
      rw [h3, h2]
      simp_rw [ENNReal.ofReal_mul (hsT n).le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hregJ : ∀ n, (ENNReal.ofReal (sc n * √(T n)))⁻¹ *
      randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (alg n) (ν n) (T n) =
        ∫⁻ u in Set.Icc (0 : ℝ) 1, ∫⁻ ω, F n u ω ∂Q := fun n ↦ by
    rw [randomizedRegret, lintegral_congr fun u ↦ (hreg n u).2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hsT n)).ne' ENNReal.ofReal_ne_top, one_mul]
  -- the marks converge almost surely
  have hmarks : ∀ᵐ ω ∂Q, ∀ k, (ω k).1 0 = 0 ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∀ j ≤ T n,
      |(ϱ n k j (ω k) : ℝ) - j / T n| ≤ δ := by
    refine ae_all_iff.2 fun k ↦ (measurePreserving_eval (fun _ : α ↦ μ) k).quasiMeasurePreserving.ae
      (p := fun z ↦ z.1 0 = 0 ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∀ j ≤ T n,
        |(ϱ n k j z : ℝ) - j / T n| ≤ δ) ?_
    have h1 : ∀ᵐ z ∂μ, z.1 0 = 0 := measurePreserving_fst.quasiMeasurePreserving.ae
      TauCeti.ae_eval_zero_wienerMeasure
    have hC₄ : 0 ≤ C₄ := nonneg_of_mul_nonneg_left
      ((integral_nonneg fun x ↦ by positivity).trans (h4 0 k)) (pow_pos (hsc 0) 4)
    have h2 := ae_tendsto_zero_of_lintegral_le (P := μ)
      (F := fun n z ↦ ⨆ j ≤ T n, ENNReal.ofReal (((ϱ n k j z : ℝ) - j / T n) ^ 2))
      (fun n ↦ Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp
        (((hϱm n k j).coe_nnreal_real.sub_const _).pow_const 2))
      (C := 4 * ((5 / 3 + 2 * √(2 / 3)) * (C₄ / vmin ^ 2))) (by positivity) hT fun n ↦ by
        refine (hbd n k).trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : (∫ x, (x - (m₀ n + sc n * h n k / √(T n))) ^ 4 ∂(ν n k)) /
            (sc n * √(v n k)) ^ 4 ≤ C₄ / vmin ^ 2 := by
          have h5 := h4 n k
          rw [hmean] at h5
          have h6 : (sc n * √(v n k)) ^ 4 = sc n ^ 4 * v n k ^ 2 := by
            rw [mul_pow, show √(v n k) ^ 4 = (√(v n k) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (hvmin.trans_le (hvn n k)).le]
          rw [h6, div_le_div_iff₀ (mul_pos (pow_pos (hsc n) 4)
            (pow_pos (hvmin.trans_le (hvn n k)) 2)) (by positivity)]
          have h7 : vmin ^ 2 ≤ v n k ^ 2 := pow_le_pow_left₀ hvmin.le (hvn n k) 2
          calc _ ≤ C₄ * sc n ^ 4 * vmin ^ 2 := by gcongr
            _ ≤ C₄ * sc n ^ 4 * v n k ^ 2 :=
              mul_le_mul_of_nonneg_left h7 (mul_nonneg hC₄ (pow_pos (hsc n) 4).le)
            _ = _ := by ring
        gcongr
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, fun δ hδ ↦ ?_⟩
    filter_upwards [hz2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (pow_pos hδ 2)))]
      with n hn j hj
    have h3 := (le_iSup₂ (f := fun j (_ : j ≤ T n) ↦
      ENNReal.ofReal (((ϱ n k j z : ℝ) - j / T n) ^ 2)) j hj).trans hn.le
    exact abs_le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3) hδ.le
  -- dominated convergence, on the paths and then in the randomization
  set c : ℝ := (⨆ k, h₀ k) - (⨅ k, h₀ k) + 1 with hc
  have hbound : ∀ᶠ n in atTop, ∀ u ω, F n u ω ≤ ENNReal.ofReal c := by
    filter_upwards [hh.eventually ((continuous_spread.tendsto h₀).eventually
      (eventually_lt_nhds (lt_add_one _)))] with n hn u ω
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hn.le)
    calc ∑ k, ((⨆ i, h n i) - h n k) *
          ((pullCount (fun j (_ : Unit) ↦ V n u ω j) k (T n) () : ℝ) / T n)
        ≤ ∑ k, ((⨆ i, h n i) - ⨅ i, h n i) *
          ((pullCount (fun j (_ : Unit) ↦ V n u ω j) k (T n) () : ℝ) / T n) :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (sub_le_sub_left (ciInf_le (Finite.bddBelow_range (h n)) k) _) (by positivity)
      _ = (⨆ i, h n i) - ⨅ i, h n i := by
          rw [← mul_sum, ← sum_div, ← Nat.cast_sum, sum_pullCount, div_self (hTr n).ne', mul_one]
  have hfst : MeasurePreserving (fun (ω : α → C(ℝ≥0, ℝ) × (ℕ → ℝ)) k ↦ (ω k).1) Q
      (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_fst
  have hlossm : ∀ u, Measurable fun y : α → C(ℝ≥0, ℝ) ↦
      ENNReal.ofReal (loss α h₀ (π.run u (varDrift α h₀ v₀ y))) := fun u ↦
    ENNReal.measurable_ofReal.comp ((measurable_loss h₀).comp (π.measurable_run.comp
      (measurable_const.prodMk (measurable_pi_continuousMap_of_eval fun k s ↦ measurable_const.add
        (((continuous_eval_const s).measurable.comp (measurable_pi_apply k)).const_mul _)))))
  refine Tendsto.congr (fun n ↦ (hregJ n).symm) ?_
  rw [riskVar_eq_lintegral_lintegral π hM]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal c)
    (Eventually.of_forall fun n ↦ ?_) ?_ (by simp) ?_
  · obtain ⟨_, h2⟩ := exists_algorithm_regret_eq_randomizedRegret
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (alg n) fun r a ↦ by
        have h1 : ∀ x : ℝ × (Hist Unit α ℝ r × Unit), (alg n x.1).policy r x.2 {a} =
            ({a} : Set α).indicator 1 (coreArm e π (T n) (m₀ n) (sc n) x.1
              (fun s _ ↦ LMLExplore.Bandits.histReward x.2.1 s) r) := fun x ↦ by
          simp [halg, Kernel.deterministic_apply,
            Measure.dirac_apply' _ (measurableSet_singleton a)]
        simp_rw [h1]
        exact (measurable_one.indicator (measurableSet_singleton a)).comp
          (measurable_coreArm_histReward e π (T n) (m₀ n) (sc n) r)
    convert (h2 (ν n) (T n)).1.const_mul (ENNReal.ofReal (sc n * √(T n)))⁻¹ using 2 with u
    rw [(hreg n u).2, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hsT n)).ne' ENNReal.ofReal_ne_top, one_mul]
  · filter_upwards [hbound] with n hn
    exact ae_of_all _ fun u ↦ (lintegral_mono (hn u)).trans (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [← hfst.lintegral_comp (hlossm u)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal c)
      (Eventually.of_forall fun n ↦ (hreg n u).1) (hbound.mono fun n hn ↦ ae_of_all _ (hn u))
      (by simp) ?_
    filter_upwards [hmarks] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_loss_marks e π (fun i ↦ hπ i u hu)
      hTtop hsc hh hv (fun k ↦ (hω k).1) (ϱ := fun n k j ↦ ϱ n k j (ω k)) (fun n k ↦ hϱ0 n k _)
      (fun k ↦ (hω k).2) (x := fun n ↦ X n ω) (fun _ _ _ ↦ rfl) (V := fun n ↦ V n u ω)
      fun n ↦ coreArm_stackHist e π (T n) (m₀ n) (sc n) u (X n ω) (hf n u) (hV n u ω))

/-- **The transfer theorem for continuous batched policies** [INC-P001, Theorem
`thm:u-transfer`(ii)]. Let `π` be a batched policy with continuous rules, `0 < v_min`, `v_max`, `M`
and `C₄` reals, and `ε > 0`. For `T` large, for every instance `ν`, every reference `m₀` and every
scale `σ > 0` such that the local parameters `h_k = (μ_k - m₀) √T / σ`, `v_k = Var(ν_k) / σ²`
satisfy `|h_k| ≤ M` and `v_k ∈ [v_min, v_max]`, and `E_{ν_k} (X - μ_k)⁴ ≤ C₄ σ⁴`, the regret of the
discretization `π_T[m₀, σ]` on `ν` is `σ √T r(π, h; v)` up to `ε σ √T`.

The paper takes `(h, v)` in a compact set of `ℝ^K × [0, ∞)^K` and third moments; the proof here
(Skorokhod's embedding) needs `v ≥ v_min > 0` and fourth moments, as in the application to
`thm:u-upper` (`v_k ∈ [1 - η, 1 + η]`, sub-Gaussian rewards). -/
lemma transfer_discretization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (hπ : π.IsPathContinuous)
    (M vmax C₄ : ℝ) {vmin ε : ℝ} (hvmin : 0 < vmin) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (m₀ sc : ℝ) (h v : α → ℝ), 0 < sc →
      (∀ k, MemLp id 4 (ν k)) → (∀ k, h k = ((∫ x, x ∂(ν k)) - m₀) * √T / sc) →
      (∀ k, v k = Var[id; ν k] / sc ^ 2) → (∀ k, |h k| ≤ M) → (∀ k, v k ∈ Set.Icc vmin vmax) →
      (∀ k, ∫ x, (x - ∫ y, y ∂(ν k)) ^ 4 ∂(ν k) ≤ C₄ * sc ^ 4) →
      randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π T m₀ sc u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π T m₀ sc u)) ν T ≤
        ENNReal.ofReal (sc * √T) * (π.riskVar P U Y h v + ENNReal.ofReal ε) ∧
      ENNReal.ofReal (sc * √T) * π.riskVar P U Y h v ≤
        randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π T m₀ sc u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π T m₀ sc u)) ν T +
          ENNReal.ofReal (sc * √T) * ENNReal.ofReal ε := by
  by_contra! hcon
  -- instances that violate the bound at horizons `T_n ≥ 2^n`
  choose T hT ν hν m₀ sc h v hsc hL hh hv hhM hvI h4 hbad using fun n : ℕ ↦ hcon (2 ^ n)
  -- a subsequence along which the local parameters converge
  obtain ⟨p, -, φ, hφ, hlim⟩ :=
    ((isCompact_univ_pi fun _ : α ↦ isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_univ_pi fun _ : α ↦ isCompact_Icc (a := vmin) (b := vmax))).tendsto_subseq
      (x := fun n ↦ (h n, v n)) fun n ↦ ⟨fun k _ ↦ abs_le.1 (hhM n k), fun k _ ↦ hvI n k⟩
  have hT0 : ∀ n, (0 : ℝ) < √(T n) := fun n ↦
    Real.sqrt_pos.2 (Nat.cast_pos.2 ((Nat.two_pow_pos n).trans_le (hT n)))
  have hνφ : ∀ n, IsMarkovKernel ((ν ∘ φ) n) := fun n ↦ hν (φ n)
  have hreg := tendsto_randomizedRegret_coreArm e π hM hπ (T := T ∘ φ) (ν := ν ∘ φ)
    (m₀ := m₀ ∘ φ) (sc := sc ∘ φ) (h := h ∘ φ) (v := v ∘ φ) (vmin := vmin) (C₄ := C₄)
    (fun n ↦ (Nat.pow_le_pow_right two_pos hφ.le_apply).trans (hT (φ n))) (fun n ↦ hsc _)
    (fun n k ↦ hL _ k) (fun n k ↦ by
      have h1 := (hT0 (φ n)).ne'
      have h2 := (hsc (φ n)).ne'
      simp only [Function.comp_apply, hh]
      field_simp
      ring) (fun n k ↦ by
      have h2 := (hsc (φ n)).ne'
      simp only [Function.comp_apply, hv]
      field_simp) hvmin (fun n k ↦ (hvI _ k).1) (fun n k ↦ h4 _ k)
    ((continuous_fst.tendsto p).comp hlim) ((continuous_snd.tendsto p).comp hlim)
  have hrisk := ((continuous_riskVar hM π hπ).tendsto p).comp hlim
  have hfin : π.riskVar P U Y p.1 p.2 ≠ ⊤ := by
    have hP := hM.isProbabilityMeasure
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((⨆ k, p.1 k) - ⨅ k, p.1 k))
      ENNReal.ofReal_ne_top ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (loss_le (alloc_mem_allocations π _ _) p.1)).trans_eq (by simp))
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have hlt := ENNReal.lt_add_right hfin hε2
  have hεε : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  -- near the limit, both quantities are within `ε / 2` of it
  have hlow : ∀ {a : ℕ → ℝ≥0∞}, Tendsto a atTop (𝓝 (π.riskVar P U Y p.1 p.2)) →
      ∀ᶠ n in atTop, π.riskVar P U Y p.1 p.2 ≤ a n + ENNReal.ofReal (ε / 2) := fun ha ↦
    ((ha.add_const (ENNReal.ofReal (ε / 2))).eventually (lt_mem_nhds hlt)).mono fun n hn ↦ hn.le
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((hreg.eventually (gt_mem_nhds hlt)).and
    ((hlow hreg).and ((hrisk.eventually (gt_mem_nhds hlt)).and (hlow hrisk)))).exists
  have hs := ENNReal.ofReal_pos.2 (mul_pos (hsc (φ n)) (hT0 (φ n)))
  have hcancel : ∀ x : ℝ≥0∞, ENNReal.ofReal (sc (φ n) * √(T (φ n))) *
      ((ENNReal.ofReal (sc (φ n) * √(T (φ n))))⁻¹ * x) = x := fun x ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hs.ne' ENNReal.ofReal_ne_top, one_mul]
  refine absurd (hbad (φ n) ?_) (not_lt.2 ?_)
  · rw [← hcancel (randomizedRegret _ _ (ν (φ n)) (T (φ n)))]
    refine mul_le_mul_right (hn1.le.trans ?_) _
    rw [hεε, ← add_assoc]
    exact add_le_add_left hn4 _
  · rw [← hcancel (randomizedRegret _ _ (ν (φ n)) (T (φ n))), ← mul_add]
    refine mul_le_mul_right (hn3.le.trans ?_) _
    rw [hεε, ← add_assoc]
    exact add_le_add_left hn2 _

end Regret

end Incognita.P001
