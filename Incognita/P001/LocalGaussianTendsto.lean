/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.CoreRun
public import Incognita.P001.EmbedGaussian
public import Incognita.P001.FourBatched
public import Incognita.P010.StackModel
public import Incognita.StochasticBandits.RandomizedMinimax

/-! # P001, `prop:u-local`(ii) and `cor:four-c`: the local Gaussian minimax regret

For `H ⊆ ℝ^K` compact, the minimax regret over the instances `(𝒩(h_k/√T, 1))_k`, `h ∈ H`, is
`√T V_K(H)` to the first order (`local_gaussian_tendsto`; `local_gaussian` for a box). The lower
bound is `prop:u-local`(i) (`local_gaussian_lower`). For the upper bound, take a batched policy `π`
with continuous rules and `sup_H r(π, ·) < c` (`iInf_iSup_risk_le_valueOn`), and play its
discretization `π_T[0, 1]` (`ScreenCore.coreArm`).

* **Rewards read on Brownian paths** (`regret_gaussian_stack`, from `regret_eq_lintegral_stack`,
  the regret of any instance read on its stacks): by the stack model
  (`Incognita.P010.onlineKernel_apply_eq_map_stackHist`), the rewards of the arm `k` are the
  increments `√T (Y^h_k((i + 1)/T) - Y^h_k(i/T))` of the paths `Y^h_k(s) = h_k s + Y_k(s)` of a
  strong model. No invariance principle is needed.
* **Convergence on every path** (`tendsto_loss_coreArm`): the interpolated partial sums converge
  to `Y^h_k` (`tendsto_interp`), so the pulls converge to the allocation of `π`
  (`tendsto_pullCount_coreArm`), jointly in `T → ∞` and `h → h₀`.
* **Dominated convergence** gives `R_T / √T → r(π, h₀)` (`exists_randomized_tendsto`), uniformly on
  the compact `H`; Kuhn's theorem removes the randomization of `π`
  (`minimaxRegret_le_iSup_randomizedRegret`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Learning Finset Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

section Interpolation

/-- The partial sums of the increments of `w` on the grid `i/T`, interpolated at `c ∈ [0, 1]`, are a
convex combination of two values of `w - w(0)` at points within `1/T` of `c`; the points and the
weight do not depend on `w`, and `c` is the same combination of the points. -/
lemma exists_interp {T : ℕ} (hT : 0 < T) {c : ℝ≥0} (hc : c ≤ 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ a b : ℝ≥0, a ≤ 2 ∧ b ≤ 2 ∧ dist a c ≤ 1 / T ∧ dist b c ≤ 1 / T ∧
      (1 - θ) * a + θ * b = c ∧ ∀ w : ℝ≥0 → ℝ,
        ∑ i ∈ range T, (w (Real.toNNReal ((i + 1) / T)) - w (Real.toNNReal (i / T))) *
          min (max ((c : ℝ) * T - i) 0) 1 = (1 - θ) * w a + θ * w b - w 0 := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have hcT : (c : ℝ) * T ≤ T := mul_le_of_le_one_left hTr.le (by exact_mod_cast hc)
  set t : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (i / T) with ht
  have htr : ∀ i, (t i : ℝ) = i / T := fun i ↦ Real.coe_toNNReal _ (by positivity)
  have hsucc : ∀ i : ℕ, Real.toNNReal (((i : ℝ) + 1) / T) = t (i + 1) := fun i ↦ by
    simp only [ht, Nat.cast_add, Nat.cast_one]
  set j := ⌊(c : ℝ) * T⌋₊
  have hj1 : (j : ℝ) ≤ c * T := Nat.floor_le (by positivity)
  have hj2 : (c : ℝ) * T < j + 1 := Nat.lt_floor_add_one _
  have h2 : ∀ i : ℕ, (i : ℝ) ≤ T + 1 → t i ≤ 2 := fun i hi ↦ by
    rw [← NNReal.coe_le_coe, htr, div_le_iff₀ hTr, NNReal.coe_ofNat]
    linarith
  have hdist : ∀ i : ℕ, |(i : ℝ) - c * T| ≤ 1 → dist (t i) c ≤ 1 / T := fun i hi ↦ by
    rw [NNReal.dist_eq, htr, show (i : ℝ) / T - c = (i - c * T) / T by field_simp, abs_div,
      abs_of_pos hTr]
    gcongr
  refine ⟨c * T - j, ⟨by linarith, by linarith⟩, t j, t (j + 1), h2 _ (by linarith),
    h2 _ (by push_cast; linarith), hdist j (abs_le.2 ⟨by linarith, by linarith⟩),
    hdist (j + 1) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩), ?_, fun w ↦ ?_⟩
  · rw [htr, htr]
    push_cast
    field_simp
    ring
  -- the cells before `j` are complete, those after `j` have not started
  set g : ℕ → ℝ := fun i ↦ (w (Real.toNNReal ((i + 1) / T)) - w (t i)) *
    min (max ((c : ℝ) * T - i) 0) 1 with hg
  have hzero : ∀ i : ℕ, (c : ℝ) * T ≤ i → g i = 0 := fun i hi ↦ by
    simp [hg, max_eq_right (sub_nonpos.2 hi)]
  have hjT : j ≤ T := by exact_mod_cast hj1.trans hcT
  have h3 : ∑ i ∈ range (j + 1), g i = ∑ i ∈ range T, g i := by
    rw [← add_zero (∑ i ∈ range T, g i), ← hzero T hcT, ← sum_range_succ]
    refine sum_subset (range_mono (Nat.succ_le_succ hjT)) fun i _ hi ↦ hzero i (hj2.le.trans ?_)
    exact_mod_cast not_lt.1 fun h ↦ hi (mem_range.2 h)
  have h4 : ∑ i ∈ range j, g i = w (t j) - w (t 0) := by
    rw [← sum_range_sub (fun i ↦ w (t i))]
    refine sum_congr rfl fun i hi ↦ ?_
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast mem_range.1 hi
    simp only [hg, hsucc]
    rw [min_eq_right (le_max_of_le_left (by linarith)), mul_one]
  rw [← h3, sum_range_succ, h4, show t 0 = 0 by simp [ht]]
  simp only [hg, hsucc]
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  ring

/-- The interpolated partial sums of the increments of a path `y` with `y(0) = 0` on the grid `i/T`
converge to `y`, uniformly on `[0, 1]`: the difference (continued by a constant after `1`) tends to
`0`. -/
lemma tendsto_interp (y : C(ℝ≥0, ℝ)) (hy : y 0 = 0) :
    Tendsto (fun T : ℕ ↦ (⟨fun c ↦ ∑ i ∈ range T, (y (Real.toNNReal ((i + 1) / T)) -
      y (Real.toNNReal (i / T))) * min (max (((min c 1 : ℝ≥0) : ℝ) * T - i) 0) 1 - y (min c 1),
        by fun_prop⟩ : C(ℝ≥0, ℝ))) atTop (𝓝 0) := by
  refine ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (TendstoUniformly.tendstoLocallyUniformly (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_))
  obtain ⟨δ, hδ, hyδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).uniformContinuousOn_of_continuous
      y.continuous.continuousOn) (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ T : ℕ in atTop, (1 : ℝ) / T < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [h1, eventually_gt_atTop 0] with T hTδ hT c
  obtain ⟨θ, ⟨hθ0, hθ1⟩, a, b, ha, hb, hac, hbc, -, hw⟩ := exists_interp hT (min_le_right c 1)
  have hc : min c 1 ≤ 2 := (min_le_right c 1).trans one_le_two
  have ha' := hyδ a ⟨zero_le, ha⟩ (min c 1) ⟨zero_le, hc⟩ (hac.trans_lt hTδ)
  have hb' := hyδ b ⟨zero_le, hb⟩ (min c 1) ⟨zero_le, hc⟩ (hbc.trans_lt hTδ)
  rw [Real.dist_eq, abs_lt] at ha' hb'
  simp only [ContinuousMap.zero_apply, ContinuousMap.coe_mk, hw, hy, dist_zero_left,
    Real.norm_eq_abs, abs_lt]
  have hθ1' := sub_nonneg.2 hθ1
  constructor
  · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hb'.1.le), mul_nonneg hθ1' (sub_nonneg.2 ha'.1.le)]
  · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hb'.2.le), mul_nonneg hθ1' (sub_nonneg.2 ha'.2.le)]

end Interpolation

section Stack

variable {α : Type*} [DecidableEq α]

/-- The stack model, round by round: at the round `i` the arm `v_i` is pulled and returns the value
of its stack at the number of its earlier pulls. -/
lemma stackHist_apply (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) {n : ℕ} (i : Fin n) :
    stackHist f X n i = (f i (stackHist f X i), X (f i (stackHist f X i))
      (pullCount (fun j (_ : Unit) ↦ f j (stackHist f X j)) (f i (stackHist f X i)) i ())) := by
  have h1 : ∀ (n : ℕ) (i : Fin n), stackHist f X n i = (f i (stackHist f X i),
      X (f i (stackHist f X i)) (onlineCount (f i (stackHist f X i)) (stackHist f X i))) := by
    intro n
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih =>
      intro i
      rw [stackHist_succ]
      refine Fin.lastCases (by rw [Fin.snoc_last]; rfl) (fun j ↦ ?_) i
      rw [Fin.snoc_castSucc]
      exact ih j
  have h2 : ∀ a n, onlineCount a (stackHist f X n) =
      pullCount (fun j (_ : Unit) ↦ f j (stackHist f X j)) a n () := fun a n ↦ by
    rw [pullCount_eq_sum, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ if f j (stackHist f X j) = a then 1 else 0), ← card_filter]
    unfold onlineCount
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, h1 n j]
  rw [h1, h2]

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **The regret read on stacks.** Let `f` be the choices of a deterministic learner, and let the
rewards be read on random stacks `X`, where `X k i` are independent of law `ν k`. The regret of the
learner on `ν` at horizon `T` is the mean of `∑_k Δ_k N_k(T)`, where the pulls `N(T)` are those of
the stack model on `X`. -/
lemma regret_eq_lintegral_stack {ν : Kernel α ℝ} [IsMarkovKernel ν] {X : Ω → α → ℕ → ℝ}
    (hXm : Measurable X)
    (hXlaw : P.map X = Measure.infinitePi fun k : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) (T : ℕ)
    {f : (n : ℕ) → (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) {v : Ω → ℕ → α}
    (hv : ∀ ω s, v ω s = f s (stackHist f (X ω) s)) :
    (Measurable fun ω ↦ ∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ v ω j) k T ()) ∧
    ENNReal.ofReal (∫ ω, Bandits.regret ν IT.action T ω
        ∂(trajMeasure (Algorithm.deterministic (fun n p ↦ f n (histPairs p.1))
          fun n ↦ (hf n).comp ((measurable_histPairs n).comp measurable_fst))
          (Environment.bandit ν))) =
      ∫⁻ ω, ENNReal.ofReal
        (∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ v ω j) k T ()) ∂P := by
  set alg : Algorithm Unit α ℝ := Algorithm.deterministic (fun n p ↦ f n (histPairs p.1))
    fun n ↦ (hf n).comp ((measurable_histPairs n).comp measurable_fst) with halg
  set G : (Fin T → α × ℝ) → ℝ := fun x ↦ ∑ i, Bandits.gap ν (x i).1 with hG
  have hGmeas : Measurable G := Finset.measurable_sum _ fun i _ ↦
    (measurable_of_finite (Bandits.gap ν)).comp (measurable_fst.comp (measurable_pi_apply i))
  have hSm : Measurable fun ω ↦ stackHist f (X ω) T := (P010.measurable_stackHist hf T).comp hXm
  -- in terms of the pulls
  have hGv : ∀ ω, G (stackHist f (X ω) T) =
      ∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ v ω j) k T () := fun ω ↦ by
    have h1 : G (stackHist f (X ω) T) = ∑ s ∈ range T, Bandits.gap ν (v ω s) := by
      rw [← Fin.sum_univ_eq_sum_range (fun s ↦ Bandits.gap ν (v ω s))]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [stackHist_apply, hv]
    rw [h1, ← sum_pullCount_mul (A := fun j (_ : Unit) ↦ v ω j) () (Bandits.gap ν) T]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [← hGv]
  refine ⟨hGmeas.comp hSm, ?_⟩
  have h1 := onlineKernel_ofAlgorithm_apply (IT.isAlgEnvSeq_trajMeasure alg
    (Environment.bandit ν)) T ((fun _ ↦ 0, fun _ _ ↦ 0) : Source α)
  rw [P010.onlineKernel_apply_eq_map_stackHist (f := f) hf (fun n x ↦ by
    simp [TransferAlgorithm.ofAlgorithm, alg, Kernel.deterministic_apply]) ν T, ← hXlaw,
    Measure.map_map (P010.measurable_stackHist hf T) hXm] at h1
  have hhm : Measurable fun ω : ℕ → Round Unit α ℝ ↦ histPairs (history IT.obs IT.action
      IT.feedback T ω) := (measurable_histPairs T).comp (IT.measurable_hist T)
  rw [ofReal_integral_regret_eq_lintegral]
  have hGo : Measurable fun x ↦ ENNReal.ofReal (G x) := ENNReal.measurable_ofReal.comp hGmeas
  have h2 := lintegral_map (μ := P) (g := fun ω ↦ stackHist f (X ω) T) hGo hSm
  rw [show (fun ω ↦ stackHist f (X ω) T) = (fun x ↦ stackHist f x T) ∘ X from rfl, h1,
    lintegral_map hGo hhm] at h2
  exact h2

/-- **The regret read on Brownian paths.** Let `f` be the choices of a deterministic learner. On
the instance `(𝒩(h_k/√T, 1))_k`, its regret at horizon `T ≥ 1` is `√T` times the mean of
`∑_k (max h - h_k) N_k(T)/T`, where the pulls `N(T)` are those of the stack model on the increments
`√T (Y^h_k((i + 1)/T) - Y^h_k(i/T))` of the paths of a strong model. -/
lemma regret_gaussian_stack (hM : IsStrongModel α P U Y) {T : ℕ} (hT : 0 < T)
    (h : α → ℝ) {f : (n : ℕ) → (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) {v : Ω → ℕ → α}
    (hv : ∀ ω s, v ω s = f s (stackHist f (fun k i ↦ √T *
      (drift α h (Y ω) k (Real.toNNReal ((i + 1) / T)) -
        drift α h (Y ω) k (Real.toNNReal (i / T)))) s)) :
    (Measurable fun ω ↦ ENNReal.ofReal (∑ k, ((⨆ i, h i) - h k) *
      ((pullCount (fun j (_ : Unit) ↦ v ω j) k T () : ℝ) / T))) ∧
    ENNReal.ofReal (∫ ω, Bandits.regret
        (LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / √T) 1) IT.action T ω
        ∂(trajMeasure (Algorithm.deterministic (fun n p ↦ f n (histPairs p.1))
          fun n ↦ (hf n).comp ((measurable_histPairs n).comp measurable_fst))
          (Environment.bandit (LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / √T) 1)))) =
      ENNReal.ofReal √T * ∫⁻ ω, ENNReal.ofReal (∑ k, ((⨆ i, h i) - h k) *
        ((pullCount (fun j (_ : Unit) ↦ v ω j) k T () : ℝ) / T)) ∂P := by
  have hP := hM.isProbabilityMeasure
  have hsq : 0 < √(T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hT)
  set ν := LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / √T) 1 with hν
  set X : Ω → α → ℕ → ℝ := fun ω k i ↦ √T * (drift α h (Y ω) k (Real.toNNReal ((i + 1) / T)) -
    drift α h (Y ω) k (Real.toNNReal (i / T))) with hX
  -- the law of the stacks
  have hYk : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hM.measurable_Y
  have hGm : ∀ k, Measurable fun (y : C(ℝ≥0, ℝ)) (i : ℕ) ↦ √T *
      ((h k * (Real.toNNReal ((i + 1) / T) : ℝ) + y (Real.toNNReal ((i + 1) / T))) -
        (h k * (Real.toNNReal (i / T) : ℝ) + y (Real.toNNReal (i / T)))) := fun k ↦
    measurable_pi_iff.2 fun i ↦ measurable_const.mul
      ((measurable_const.add (ContinuousMap.measurable_eval _)).sub
        (measurable_const.add (ContinuousMap.measurable_eval _)))
  have hXm : Measurable X := measurable_pi_iff.2 fun k ↦ (hGm k).comp (hYk k)
  have hXlaw : P.map X = Measure.infinitePi fun k : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν k := by
    refine ((hM.iIndep.comp _ hGm).map_fun_eq_infinitePi_map fun k ↦
      (hGm k).comp (hYk k)).trans ?_
    congr 1
    funext k
    have h1 := map_rewards_arm (hYk k) (hM.brownian k) hT 0 1 (h k)
    simp only [zero_add, one_mul, one_pow, Real.toNNReal_one] at h1
    rw [hν, LMLExplore.Bandits.gaussianBandit_apply, ← h1]
    rfl
  obtain ⟨hm, hreg⟩ := regret_eq_lintegral_stack hXm hXlaw T hf hv
  -- in terms of the local parameters
  have hgap : ∀ k, Bandits.gap ν k = (√T)⁻¹ * ((⨆ i, h i) - h k) := fun k ↦ by
    simp only [Bandits.gap, hν, LMLExplore.Bandits.integral_id_gaussianBandit, div_eq_mul_inv]
    rw [← Real.iSup_mul_of_nonneg (inv_nonneg.2 hsq.le)]
    ring
  have hS : ∀ ω, ∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ v ω j) k T () =
      √T * ∑ k, ((⨆ i, h i) - h k) *
        ((pullCount (fun j (_ : Unit) ↦ v ω j) k T () : ℝ) / T) := fun ω ↦ by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hgap, show (√(T : ℝ))⁻¹ = √T / T by rw [Real.sqrt_div_self', one_div]]
    ring
  simp_rw [hS] at hm hreg
  refine ⟨ENNReal.measurable_ofReal.comp ?_, ?_⟩
  · simpa only [inv_mul_cancel_left₀ hsq.ne'] using hm.const_mul (√T)⁻¹
  · rw [hreg]
    simp_rw [ENNReal.ofReal_mul hsq.le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Stack

section Core

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

/-- The learner that plays the discretization on the rewards of its history is, on the stacks `X`,
the discretization run on the rewards read on `X` (causality, `coreArm_congr`). -/
lemma coreArm_stackHist (T : ℕ) (m₀ sc u : ℝ) (X : α → ℕ → ℝ)
    {f : (n : ℕ) → (Fin n → α × ℝ) → α} (hf : ∀ n x, f n x =
      coreArm e π T m₀ sc u (fun s _ ↦ if hs : s < n then (x ⟨s, hs⟩).2 else 0) n)
    {v : ℕ → α} (hv : ∀ s, v s = f s (stackHist f X s)) :
    v = coreArm e π T m₀ sc u
      fun s _ ↦ X (v s) (pullCount (fun j (_ : Unit) ↦ v j) (v s) s ()) := by
  obtain rfl : v = fun s ↦ f s (stackHist f X s) := funext hv
  refine funext fun s ↦ (hf s _).trans (coreArm_congr e π T m₀ sc u fun s' hs' ↦ funext fun k ↦ ?_)
  simp only [hs', dite_true]
  rw [stackHist_apply]

/-- **Convergence of the loss on every path.** Let the discretization `π_T[0, 1]` read the
increments of the paths `y_k(s) + h_k s` on the grid `i/T`, `y(0) = 0`. As `T → ∞` and `h → h₀`, the
loss `∑_k (max h - h_k) N_k(T)/T` converges to the loss of `π` on the paths `y_k(s) + h₀_k s`. -/
lemma tendsto_loss_coreArm {u : ℝ}
    (hu : ∀ i : Fin π.grid.m, Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩))
    (h₀ : α → ℝ) {y : α → C(ℝ≥0, ℝ)} (hy : ∀ k, y k 0 = 0) {v : ℕ × (α → ℝ) → ℕ → α}
    (hv : ∀ l, v l = coreArm e π l.1 0 1 u fun s _ ↦ √l.1 *
      (drift α l.2 y (v l s) (Real.toNNReal
        (((pullCount (fun j (_ : Unit) ↦ v l j) (v l s) s () : ℕ) + 1) / l.1)) -
          drift α l.2 y (v l s) (Real.toNNReal
            ((pullCount (fun j (_ : Unit) ↦ v l j) (v l s) s () : ℕ) / l.1)))) :
    Tendsto (fun l ↦ ∑ k, ((⨆ i, l.2 i) - l.2 k) *
      ((pullCount (fun j (_ : Unit) ↦ v l j) k l.1 () : ℝ) / l.1)) (atTop ×ˢ 𝓝 h₀)
      (𝓝 (loss α h₀ (π.run u (drift α h₀ y)))) := by
  set S : ℕ → α → C(ℝ≥0, ℝ) := fun T k ↦ ⟨fun c ↦ ∑ i ∈ range T,
    (y k (Real.toNNReal ((i + 1) / T)) - y k (Real.toNNReal (i / T))) *
      min (max (((min c 1 : ℝ≥0) : ℝ) * T - i) 0) 1 - y k (min c 1), by fun_prop⟩ with hS
  have hdrift : Continuous fun h : α → ℝ ↦ drift α h y :=
    continuous_pi fun k ↦ ContinuousMap.continuous_of_continuous_uncurry _
      (by simp only [Function.uncurry_def, drift, ContinuousMap.coe_mk]; fun_prop)
  have hlim : Tendsto (fun (l : ℕ × (α → ℝ)) k ↦ drift α l.2 y k + S l.1 k) (atTop ×ˢ 𝓝 h₀)
      (𝓝 (drift α h₀ y)) := by
    refine tendsto_pi_nhds.2 fun k ↦ ?_
    have h1 := ((tendsto_pi_nhds.1 (hdrift.tendsto h₀) k).comp tendsto_snd).add
      ((tendsto_interp (y k) (hy k)).comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 h₀)))
    rw [add_zero] at h1
    exact h1
  have hz : ∀ᶠ l : ℕ × (α → ℝ) in atTop ×ˢ 𝓝 h₀, ∀ k, ∀ c : ℝ≥0, c ≤ 1 →
      (drift α l.2 y k + S l.1 k) c = (1 * √l.1)⁻¹ * ∑ i ∈ range l.1,
        (√l.1 * (drift α l.2 y k (Real.toNNReal ((i + 1) / l.1)) -
          drift α l.2 y k (Real.toNNReal (i / l.1))) - 0) *
            min (max ((c : ℝ) * l.1 - i) 0) 1 := by
    filter_upwards [tendsto_fst.eventually_gt_atTop 0] with l hl k c hc
    have hsq : √(l.1 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hl)).ne'
    obtain ⟨θ, -, a, b, -, -, -, -, hab, hw⟩ := exists_interp hl hc
    simp only [sub_zero, one_mul, mul_assoc, ← mul_sum, inv_mul_cancel_left₀ hsq,
      hw (drift α l.2 y k)]
    simp only [ContinuousMap.add_apply, hS, ContinuousMap.coe_mk, min_eq_left hc, hw (y k), drift,
      hy, NNReal.coe_zero]
    linear_combination -(l.2 k) * hab
  have hsup : Continuous fun h : α → ℝ ↦ ⨆ k, h k := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  refine tendsto_finsetSum _ fun k _ ↦ Tendsto.mul ?_ ?_
  · exact ((hsup.sub (continuous_apply k)).tendsto h₀).comp tendsto_snd
  · exact tendsto_pullCount_coreArm e π hu (L := atTop ×ˢ 𝓝 h₀) (T := fun l ↦ l.1) tendsto_fst
      (m₀ := fun _ ↦ 0) (sc := fun _ ↦ 1) (x := fun l k i ↦ √l.1 *
        (drift α l.2 y k (Real.toNNReal ((i + 1) / l.1)) -
          drift α l.2 y k (Real.toNNReal (i / l.1)))) hv (fun _ _ _ ↦ rfl) hz hlim k

end Core

section Main

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- On a strong model, the risk is an integral over the randomization `u ∈ [0, 1]`, then over the
paths. -/
lemma risk_eq_lintegral_lintegral (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (h : α → ℝ) :
    π.risk P U Y h = ∫⁻ u in Set.Icc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal (loss α h (π.run u (drift α h (Y ω)))) ∂P := by
  have hP := hM.isProbabilityMeasure
  have hD : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ drift α h y :=
    measurable_pi_continuousMap_of_eval fun k s ↦
      measurable_const.add ((continuous_eval_const s).measurable.comp (measurable_pi_apply k))
  have hF : Measurable fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal (loss α h (π.run p.1 (drift α h p.2))) :=
    ENNReal.measurable_ofReal.comp ((measurable_loss h).comp
      (π.measurable_run.comp (measurable_fst.prodMk (hD.comp measurable_snd))))
  have hU : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [map_U_eq hM, unitInterval.measurePreserving_subtypeVal.map_eq]
  have h1 := lintegral_map (μ := P) hF (hM.measurable_U.prodMk hM.measurable_Y)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hM.measurable_U.aemeasurable
    hM.measurable_Y.aemeasurable).1 hM.indep, hU, lintegral_prod _ hF.aemeasurable] at h1
  exact h1.symm.trans (lintegral_congr fun u ↦
    lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hM.measurable_Y)

omit [DecidableEq α] in
/-- **The discretization has the risk of the policy in the limit** [INC-P001, Theorem
`thm:u-transfer`(ii), for the Gaussian rewards of variance `1`]. For a continuous policy `π`, there
are learners with an external randomization `u ∈ [0, 1]` whose regret at horizon `T` on
`(𝒩(h_k/√T, 1))_k` is `√T J(T, h)`, where `J(T, h) → r(π, h₀)` as `T → ∞` and `h → h₀`. -/
lemma exists_randomized_tendsto (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (hπ : π.IsPathContinuous) :
    ∃ alg : ℕ → ℝ → Algorithm Unit α ℝ,
      (∀ T n a, Measurable fun x : ℝ × (Hist Unit α ℝ n × Unit) ↦
        (alg T x.1).policy n x.2 {a}) ∧
      ∃ J : ℕ → (α → ℝ) → ℝ≥0∞,
        (∀ T, 0 < T → ∀ h : α → ℝ, randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (alg T)
          (LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / √T) 1) T =
            ENNReal.ofReal √T * J T h) ∧
        ∀ h₀, Tendsto (fun l : ℕ × (α → ℝ) ↦ J l.1 l.2) (atTop ×ˢ 𝓝 h₀)
          (𝓝 (π.risk P U Y h₀)) := by
  classical
  have hP := hM.isProbabilityMeasure
  have hI := isProbabilityMeasure_volume_Icc
  let e := Fintype.equivFin α
  -- the choices of the learner, from the rewards of its history
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → (n : ℕ) → (Fin n → α × ℝ) → α, ∀ T u n x, f T u n x =
      coreArm e π T 0 1 u (fun s _ ↦ if hs : s < n then (x ⟨s, hs⟩).2 else 0) n :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hfm : ∀ T n, Measurable fun p : ℝ × (Fin n → α × ℝ) ↦ f T p.1 n p.2 := fun T n ↦ by
    simp only [hf]
    exact (measurable_coreArmOf e π T n).comp (measurable_coreProps_comp e π T 1 measurable_const
      measurable_fst (Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦ by
        split_ifs <;> fun_prop) π.grid.m)
  have hfu : ∀ T u n, Measurable (f T u n) := fun T u n ↦
    (hfm T n).comp (measurable_const.prodMk measurable_id)
  set alg : ℕ → ℝ → Algorithm Unit α ℝ := fun T u ↦
    Algorithm.deterministic (fun n p ↦ f T u n (histPairs p.1))
      fun n ↦ (hfu T u n).comp ((measurable_histPairs n).comp measurable_fst) with halg
  have hjoint : ∀ T n a, Measurable fun x : ℝ × (Hist Unit α ℝ n × Unit) ↦
      (alg T x.1).policy n x.2 {a} := fun T n a ↦ by
    have h1 : ∀ x : ℝ × (Hist Unit α ℝ n × Unit), (alg T x.1).policy n x.2 {a} =
        ({a} : Set α).indicator 1 (f T x.1 n (histPairs x.2.1)) := fun x ↦ by
      simp [halg, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton a)]
    simp_rw [h1]
    exact (measurable_one.indicator (measurableSet_singleton a)).comp ((hfm T n).comp
      (measurable_fst.prodMk ((measurable_histPairs n).comp (measurable_fst.comp measurable_snd))))
  -- the arms pulled on the stacks read on the Brownian paths
  obtain ⟨v, hv⟩ : ∃ v : ℕ × (α → ℝ) → ℝ → Ω → ℕ → α, ∀ l u ω s, v l u ω s =
      f l.1 u s (stackHist (f l.1 u) (fun k i ↦ √l.1 *
        (drift α l.2 (Y ω) k (Real.toNNReal ((i + 1) / l.1)) -
          drift α l.2 (Y ω) k (Real.toNNReal (i / l.1)))) s) := ⟨_, fun _ _ _ _ ↦ rfl⟩
  set F : ℕ × (α → ℝ) → ℝ → Ω → ℝ≥0∞ := fun l u ω ↦ ENNReal.ofReal
    (∑ k, ((⨆ i, l.2 i) - l.2 k) *
      ((pullCount (fun j (_ : Unit) ↦ v l u ω j) k l.1 () : ℝ) / l.1)) with hF
  have hreg := fun (l : ℕ × (α → ℝ)) (hl : 0 < l.1) u ↦
    regret_gaussian_stack hM hl l.2 (hfu l.1 u) (hv l u)
  refine ⟨alg, hjoint, fun T h ↦ ∫⁻ u in Set.Icc (0 : ℝ) 1, ∫⁻ ω, F (T, h) u ω ∂P,
    fun T hT h ↦ ?_, fun h₀ ↦ ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun u ↦ (hreg (T, h) hT u).2
  -- dominated convergence, in `ω` and then in `u`
  set c : ℝ := (⨆ k, h₀ k) - (⨅ k, h₀ k) + 1 with hc
  have hT : ∀ᶠ l : ℕ × (α → ℝ) in atTop ×ˢ 𝓝 h₀, 0 < l.1 := tendsto_fst.eventually_gt_atTop 0
  have hbound : ∀ᶠ l : ℕ × (α → ℝ) in atTop ×ˢ 𝓝 h₀, ∀ u ω, F l u ω ≤ ENNReal.ofReal c := by
    have hnear : ∀ᶠ l : ℕ × (α → ℝ) in atTop ×ˢ 𝓝 h₀, (⨆ k, l.2 k) - (⨅ k, l.2 k) < c :=
      tendsto_snd.eventually ((continuous_spread.tendsto h₀).eventually
        (eventually_lt_nhds (lt_add_one _)))
    filter_upwards [hT, hnear] with l hl hlc u ω
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlc.le)
    calc ∑ k, ((⨆ i, l.2 i) - l.2 k) *
          ((pullCount (fun j (_ : Unit) ↦ v l u ω j) k l.1 () : ℝ) / l.1)
        ≤ ∑ k, ((⨆ i, l.2 i) - ⨅ i, l.2 i) *
          ((pullCount (fun j (_ : Unit) ↦ v l u ω j) k l.1 () : ℝ) / l.1) :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (sub_le_sub_left (ciInf_le (Finite.bddBelow_range l.2) k) _) (by positivity)
      _ = (⨆ i, l.2 i) - ⨅ i, l.2 i := by
          rw [← mul_sum, ← sum_div, ← Nat.cast_sum, sum_pullCount,
            div_self (Nat.cast_ne_zero.2 hl.ne'), mul_one]
  rw [risk_eq_lintegral_lintegral hM]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal c) ?_ ?_
    (by simp) ?_
  · filter_upwards [hT] with l hl
    obtain ⟨_, h2⟩ := exists_algorithm_regret_eq_randomizedRegret
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (alg l.1) (hjoint l.1)
    have hs0 : ENNReal.ofReal √(l.1 : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hl))).ne'
    convert (h2 (LMLExplore.Bandits.gaussianBandit (fun k ↦ l.2 k / √l.1) 1) l.1).1.const_mul
      (ENNReal.ofReal √(l.1 : ℝ))⁻¹ using 2 with u
    rw [(hreg l hl u).2, ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
  · filter_upwards [hbound] with l hl
    exact ae_of_all _ fun u ↦ (lintegral_mono (hl u)).trans (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal c)
      (hT.mono fun l hl ↦ (hreg l hl u).1) (hbound.mono fun l hl ↦ ae_of_all _ (hl u)) (by simp) ?_
    filter_upwards [ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero] with ω hω
    have hrun := fun l : ℕ × (α → ℝ) ↦ coreArm_stackHist e π l.1 0 1 u (fun k i ↦ √l.1 *
      (drift α l.2 (Y ω) k (Real.toNNReal ((i + 1) / l.1)) -
        drift α l.2 (Y ω) k (Real.toNNReal (i / l.1)))) (hf l.1 u) (hv l u ω)
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_loss_coreArm e π (fun i ↦ hπ i u hu) h₀ hω (v := fun l ↦ v l u ω) hrun)

end Main

/-- [INC-P001, Proposition `prop:u-local`(ii)] Let `K ≥ 2` and `H ⊆ ℝ^K` compact, and let
`R_H^G(T)` be the minimax regret over the instances `(𝒩(h_k/√T, 1))_k`, `h ∈ H`. Then
`T^{-1/2} R_H^G(T) → V_K(H)`: `c √T ≤ R_H^G(T)` eventually for every `c < V_K(H)`, and
`R_H^G(T) ≤ c √T` eventually for every `c > V_K(H)`.

The proof is `local_gaussian_lower` for the lower bound, `exists_randomized_tendsto` for the upper
bound. -/
theorem local_gaussian_tendsto
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Set (α → ℝ)} (hH : IsCompact H) :
    (∀ c < Incognita.StochasticBandits.LimitGame.valueOn α H,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
          T) ∧
    (∀ c > Incognita.StochasticBandits.LimitGame.valueOn α H,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
          T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with T hT
    rw [mul_comm]
    exact (mul_le_mul_right hc.le _).trans (local_gaussian_lower hH T hT)
  · obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
    have hI := isProbabilityMeasure_volume_Icc
    obtain ⟨π, hπc⟩ := iInf_lt_iff.1 ((iInf_iSup_risk_le_valueOn hM hH).trans_lt hc)
    obtain ⟨hπ, hπc⟩ := iInf_lt_iff.1 hπc
    obtain ⟨alg, hjoint, J, hJ, hlim⟩ := exists_randomized_tendsto hM π hπ.isPathContinuous
    have hunif : ∀ᶠ l : ℕ × (α → ℝ) in atTop ×ˢ 𝓝ˢ H, J l.1 l.2 < c :=
      hH.mem_prod_nhdsSet_of_forall fun h₀ hh₀ ↦ (hlim h₀).eventually
        (eventually_lt_nhds ((le_iSup₂ (f := fun h _ ↦ π.risk P U Y h) h₀ hh₀).trans_lt hπc))
    filter_upwards [hunif.curry, eventually_gt_atTop 0] with T hT hT0
    refine (minimaxRegret_le_iSup_randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (alg T)
      (hjoint T) _ T).trans (iSup₂_le fun ν hν ↦ iSup_le fun _ ↦ ?_)
    obtain ⟨h, hh, rfl⟩ := hν
    rw [hJ T hT0 h, mul_comm]
    exact mul_le_mul_left (hT.self_of_nhdsSet h hh).le _

/-- [INC-P001, Corollary `cor:four-c`] For `K ≥ 2` and `M > 0`,
`V_K([-M, M]^K) = lim_{T → ∞} T^{-1/2} inf_π sup_{h ∈ [-M, M]^K} R_T(π, (𝒩(h_k/√T, 1))_k)`:
`local_gaussian_tendsto` on the compact box. The hypothesis `M > 0` is not used. -/
@[nolint unusedArguments]
theorem local_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {M : ℝ} (_hM : 0 < M) :
    (∀ c < Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M),
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) ''
            Set.univ.pi fun _ ↦ Set.Icc (-M) M) T) ∧
    (∀ c > Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M),
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) ''
            Set.univ.pi fun _ ↦ Set.Icc (-M) M) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) :=
  local_gaussian_tendsto (isCompact_univ_pi fun _ ↦ isCompact_Icc)

end Incognita.P001
