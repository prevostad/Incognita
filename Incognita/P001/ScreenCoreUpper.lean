/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.CoreBound
public import Incognita.P001.ScreenDeviation
public import Incognita.P001.ScreenLaw

/-! # P001, `thm:u-upper`: the quantitative upper bound for Screen-Core

The end of the proof of `Incognita.Statements.P001.screenCore_upper`: Steps 2 to 6, from the
decomposition of Step 1 (`expectedRegret_eq_lintegral`) and the core of Step 4
(`exists_core_policy`).

* `lintegral_sum_excess_le`, `measure_exists_varHat_le`: the mean of the total excess `D` and the
  probability that a variance estimate is off by more than `η σ̄²`, under the law of the table.
* `randomizedRegret_le_of_gap_le`: a regret is at most `T` times a bound on the gaps (Step 5).
* `core_le_of_good`, `gap_virtual_le`: for each table, the regret of the core on the good event
  (Step 4), and the gaps of the virtual instance, used off it (Step 5).
* `expectedRegret_screenCore_le`: the regret of Screen-Core for given parameters (Step 6).
* `screenCore_upper` [INC-P001, Theorem `thm:u-upper`].

Two departures from the paper, for convenience. The parameters are `A = t`, `δ = 1/t²` with `t`
large, instead of `A = 6 log(1/δ)`. Off the event `D ≤ σ̄/√T` the indicator is bounded by
`D √T/σ̄` for each table, so that Markov's inequality is not used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Filter

open scoped ENNReal NNReal Topology

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

section Expectations

/-- The excess `D'` is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_excess (σp A : ℝ) (N : ℕ) (μ : ℝ) : Measurable (excess σp A N μ) := by
  unfold excess
  exact Measurable.iSup fun n ↦ by fun_prop

variable {α : Type*} [Fintype α] [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν]
  {a b σbar σp : ℝ}

/-- **The mean of the total excess** [INC-P001, proof of `thm:u-upper`, `(eq:u-ED)`]:
`E[D] ≤ K C_D σ_p e^{-A/2} / √N`, with `C_D < 17.2` (Lemma `lem:u-dev` for each row). -/
lemma lintegral_sum_excess_le (hν : ∀ k, ν k ∈ subGaussClass a b σbar σp) (hσp : 0 < σp)
    {A : ℝ} (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ x : α → ℕ → ℝ, ENNReal.ofReal (∑ k, excess σp A N (ν k)[id] (x k))
        ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) ≤
      ENNReal.ofReal (Fintype.card α * (17.2 * σp * Real.exp (-A / 2) / √N)) := by
  have hrow : ∀ k, ∫⁻ x : α → ℕ → ℝ, ENNReal.ofReal (excess σp A N (ν k)[id] (x k))
      ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) ≤
        ENNReal.ofReal (17.2 * σp * Real.exp (-A / 2) / √N) := fun k ↦ by
    have hlaw : ∀ i, HasLaw (fun y : ℕ → ℝ ↦ y i) (ν k) (Measure.infinitePi fun _ : ℕ ↦ ν k) :=
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have hsub : HasSubgaussianMGF (fun y : ℕ → ℝ ↦ y 0 - (ν k)[id]) (σp ^ 2).toNNReal
        (Measure.infinitePi fun _ : ℕ ↦ ν k) := by
      have h0 := (hν k).2.2.2
      nth_rw 2 [← (hlaw 0).map_eq] at h0
      exact HasSubgaussianMGF.of_map (Y := fun y : ℕ → ℝ ↦ y 0)
        (measurable_pi_apply 0).aemeasurable h0
    have h := lintegral_excess_le (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν k)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id) (fun i ↦ (hlaw i).identDistrib (hlaw 0))
      hsub hσp hA hN
    have hmp : MeasurePreserving (fun x : α → ℕ → ℝ ↦ x k)
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        (Measure.infinitePi fun _ : ℕ ↦ ν k) :=
      ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩
    rw [hmp.lintegral_comp (f := fun y ↦ ENNReal.ofReal (excess σp A N (ν k)[id] y))
      (by fun_prop)]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact constD_lt.le
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ excess_nonneg _ _ _ _ _]
  rw [lintegral_finsetSum _ fun k _ ↦ by fun_prop, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact (sum_le_sum fun k _ ↦ hrow k).trans (by simp)

/-- **The variance estimates** [INC-P001, proof of `thm:u-upper`, Step 5]: one of the `K`
estimates is off by more than `η σ̄²` with probability at most `K p_var(N, η)` (Lemma `lem:u-var`
for each row). -/
lemma measure_exists_varHat_le (hν : ∀ k, ν k ∈ subGaussClass a b σbar σp) (hab : a < b)
    (hσbar : 0 < σbar) (hσp : σbar ≤ σp) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) :
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        {x : α → ℕ → ℝ | ∃ k, η * σbar ^ 2 < |varHat N x k - Var[id; ν k]|} ≤
      ENNReal.ofReal (Fintype.card α *
        (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η))) := by
  rw [Set.ofPred_exists, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_card_nsmul _ _ (ENNReal.ofReal
    (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η))) fun k _ ↦ ?_).trans_eq
      (by rw [card_univ, nsmul_eq_mul]))
  have hmp : MeasurePreserving (fun x : α → ℕ → ℝ ↦ x k)
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
      (Measure.infinitePi fun _ : ℕ ↦ ν k) :=
    ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩
  have h := variance_estimate (Measure.infinitePi fun _ : ℕ ↦ ν k) a b σbar σp hab hσbar hσp
    (ν k) (hν k) N hN (fun i y ↦ y i)
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν k) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp Fin.val_injective)
    (fun i ↦ ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩) η hη
  rw [← hmp.measure_preimage (MeasurableSet.nullMeasurableSet
    (measurableSet_lt measurable_const (by fun_prop)))] at h
  refine (measure_mono fun x hx ↦ ?_).trans h
  have e1 : meanHat N x k = (1 / N : ℝ) * ∑ j : Fin N, x k j := by
    rw [meanHat, Fin.sum_univ_eq_sum_range (fun j ↦ x k j) N]; ring
  have e2 : varHat N x k =
      (1 / N : ℝ) * ∑ i : Fin N, (x k i - (1 / N : ℝ) * ∑ j : Fin N, x k j) ^ 2 := by
    rw [varHat, ← e1, Fin.sum_univ_eq_sum_range (fun i ↦ (x k i - meanHat N x k) ^ 2) N]; ring
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ← e2] using hx

end Expectations

/-- A regret is at most `T` times a bound on the gaps [INC-P001, proof of `thm:u-upper`, Step 5]. -/
lemma randomizedRegret_le_of_gap_le {α R : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P]
    (alg : R → Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) {c : ℝ}
    (hc : ∀ k, Bandits.gap ν k ≤ c) :
    randomizedRegret P alg ν T ≤ ENNReal.ofReal (T * c) := by
  have h1 : ∀ (L : Algorithm Unit α ℝ), ENNReal.ofReal (∫ ω, Bandits.regret ν IT.action T ω
      ∂(trajMeasure L (Environment.bandit ν))) ≤ ENNReal.ofReal (T * c) := fun L ↦ by
    rw [ofReal_integral_regret_eq_lintegral]
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      ((sum_le_sum fun i _ ↦ hc _).trans_eq (by simp))).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one] : ∫⁻ _, ENNReal.ofReal (T * c)
          ∂(trajMeasure L (Environment.bandit ν)) = _)
  exact (lintegral_mono fun r ↦ h1 (alg r)).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])

section Table

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α)) (π : DiscretePolicy α)
  {ν : Kernel α ℝ} {a b σbar σp : ℝ}

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Stage 1 lasts at most `K N` rounds. -/
lemma cycleStart_le_card_mul (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) :
    cycleStart σp A N x N ≤ Fintype.card α * N := by
  refine (sum_le_card_nsmul _ _ _ fun j _ ↦ card_le_univ _).trans_eq ?_
  rw [card_range, smul_eq_mul, mul_comm]

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The garbling variances are at most `σ̄²`. -/
lemma garble_le (σbar : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (k : α) : garble σbar N x k ≤ σbar ^ 2 :=
  max_le (sub_le_self _ (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)))
    (sq_nonneg _)

/-- **The core on the good event** [INC-P001, proof of `thm:u-upper`, Step 4]: for a table with
`D ≤ σ̄/√T` and variance estimates within `η σ̄²`, the virtual instance satisfies the hypotheses of
`exists_core_policy` (here `hcore`) at the horizon `T' ≤ T`. -/
lemma core_le_of_good {M η ε A : ℝ} {T₀ T T' N : ℕ} (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    (hcore : ∀ T ≥ T₀, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (m₀ : ℝ), (∀ k, MemLp id 4 (ν k)) →
        (∀ k, |((∫ x, x ∂(ν k)) - m₀) * √T / σbar| ≤ M) →
        (∀ k, |Var[id; ν k] / σbar ^ 2 - 1| ≤ η) →
        (∀ k, ∫ x, (x - ∫ y, y ∂(ν k)) ^ 4 ∂(ν k) ≤
          16 * (σp ^ 2 + σbar ^ 2) ^ 2 / σbar ^ 4 * σbar ^ 4) →
        randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π T m₀ σbar u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π T m₀ σbar u)) ν T ≤
        ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε)))
    (hν : ∀ k, ν k ∈ subGaussClass a b σbar σp) (hN : 1 ≤ N) (hT : 0 < T) (hT' : T₀ ≤ T')
    (hTT : T' ≤ T) (hM : 5 * (radius σp A N N * √T) / σbar + 3 ≤ M) (x : α → ℕ → ℝ)
    (hD : ∑ j, excess σp A N (ν j)[id] (x j) ≤ σbar / √T)
    (hV : ∀ k, |varHat N x k - Var[id; ν k]| ≤ η * σbar ^ 2)
    (ν' : Kernel α ℝ) [IsMarkovKernel ν']
    (hν' : ∀ k, ν' k = ((ν (virtualArm e σp A N x k)).prod (gaussianReal 0 1)).map
      fun y ↦ y.1 + √(garble σbar N x (virtualArm e σp A N x k)) * y.2) :
    randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
        (fun r p ↦ coreArm e π T' (meanHat N x (refArm e σp A N x)) σbar u
          (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
        (measurable_coreArm_histReward_left e π T' (meanHat N x (refArm e σp A N x)) σbar u))
        ν' T' ≤
      ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε)) := by
  have hσp0 : 0 ≤ σp := hσbar.le.trans hσp
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hsT : √(T' : ℝ) ≤ √T := Real.sqrt_le_sqrt (by exact_mod_cast hTT)
  have hlaw := fun k ↦ virtual_law (hν (virtualArm e σp A N x k)) (le_max_right _ _)
    (garble_le σbar N x (virtualArm e σp A N x k)) (hν' k)
  refine (hcore T' hT' ν' _ (fun k ↦ (hlaw k).2.2.2.1) (fun k ↦ ?_) (fun k ↦ ?_)
    fun k ↦ ?_).trans (by gcongr)
  · have h := abs_mean_virtualArm_sub_le e hσp0 A hN x (fun j ↦ (ν j)[id]) k
    have hr := radius_nonneg hσp0 A N N
    rw [(hlaw k).2.1, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hσbar]
    refine le_trans ?_ hM
    rw [div_le_iff₀ hσbar, add_mul, div_mul_cancel₀ _ hσbar.ne']
    rw [le_div_iff₀ hs] at hD
    calc _ ≤ (5 * radius σp A N N + 3 * ∑ j, excess σp A N (ν j)[id] (x j)) * √T :=
          mul_le_mul h hsT (Real.sqrt_nonneg _) (by
            have := sum_nonneg fun j (_ : j ∈ univ) ↦ excess_nonneg σp A N (ν j)[id] (x j)
            positivity)
      _ ≤ _ := by linarith
  · rw [(hlaw k).2.2.1]
    exact abs_variance_add_garble_sub_one_le hσbar
      (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hν _).2.2.1) (hV _)
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact (hlaw k).2.2.2.2

omit [MeasurableSingletonClass α] in
/-- **The gaps of the virtual instance** [INC-P001, proof of `thm:u-upper`, Step 5]: they are at
most `10 ρ_N + 6 D` (the paper: `4 ρ_N + 2 D`). -/
lemma gap_virtual_le {A : ℝ} {N : ℕ} (hσp : 0 ≤ σp) (hN : 1 ≤ N) (x : α → ℕ → ℝ)
    {ν' : Kernel α ℝ} (hmean : ∀ k, (ν' k)[id] = (ν (virtualArm e σp A N x k))[id]) (k : α) :
    Bandits.gap ν' k ≤ 10 * radius σp A N N + 6 * ∑ j, excess σp A N (ν j)[id] (x j) := by
  have h := fun i ↦ abs_le.1 (abs_mean_virtualArm_sub_le e hσp A hN x (fun j ↦ (ν j)[id]) i)
  simp only [Bandits.gap, hmean]
  have : (⨆ i, (ν (virtualArm e σp A N x i))[id]) ≤ meanHat N x (refArm e σp A N x) +
      (5 * radius σp A N N + 3 * ∑ j, excess σp A N (ν j)[id] (x j)) :=
    ciSup_le fun i ↦ by linarith [(h i).2]
  linarith [(h k).1]

/-- **The regret of Screen-Core for given parameters** [INC-P001, proof of `thm:u-upper`, Steps 2
to 6]. The terms are the cost of Stage 1 and the terms in `E[D]` (Steps 2, 3 and 5), the failure of
a variance estimate (Step 5) and the core on the good event (Step 4). -/
lemma expectedRegret_screenCore_le [Nontrivial α] [IsMarkovKernel ν] {δ M η ε A : ℝ}
    {T₀ T N : ℕ} (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp) (hA : 8 ≤ A)
    (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (hcore : ∀ T ≥ T₀, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (m₀ : ℝ), (∀ k, MemLp id 4 (ν k)) →
        (∀ k, |((∫ x, x ∂(ν k)) - m₀) * √T / σbar| ≤ M) →
        (∀ k, |Var[id; ν k] / σbar ^ 2 - 1| ≤ η) →
        (∀ k, ∫ x, (x - ∫ y, y ∂(ν k)) ^ 4 ∂(ν k) ≤
          16 * (σp ^ 2 + σbar ^ 2) ^ 2 / σbar ^ 4 * σbar ^ 4) →
        randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π T m₀ σbar u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π T m₀ σbar u)) ν T ≤
        ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε)))
    (hν : ∀ k, ν k ∈ subGaussClass a b σbar σp) (hN : N = ⌊δ * T / Fintype.card α⌋₊) (hN1 : 1 ≤ N)
    (hT : 0 < T) (hKN : T₀ + Fintype.card α * N ≤ T)
    (hM : 5 * (radius σp A N N * √T) / σbar + 3 ≤ M) :
    expectedRegret e σbar σp δ A π ν T ≤
      ENNReal.ofReal (Fintype.card α * (b - a + 16 * σp * √(A * N)) +
        (8 * (Fintype.card α * N) + 8 * T + 10 * T * (radius σp A N N * √T) / σbar) *
          (Fintype.card α * (17.2 * σp * Real.exp (-A / 2) / √N)) +
        10 * T * radius σp A N N * (Fintype.card α *
          (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η)))) +
      ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε)) := by
  have hσp0 : 0 < σp := hσbar.trans_le hσp
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hr := radius_nonneg hσp0.le A N N
  set ρ := radius σp A N N
  set K : ℝ := (Fintype.card α : ℝ)
  -- the virtual instances
  let ν' : (α → ℕ → ℝ) → Kernel α ℝ := fun x ↦ Kernel.ofFunOfCountable fun k ↦
    ((ν (virtualArm e σp A N x k)).prod (gaussianReal 0 1)).map
      fun y ↦ y.1 + √(garble σbar N x (virtualArm e σp A N x k)) * y.2
  have hν' : ∀ x k, ν' x k = ((ν (virtualArm e σp A N x k)).prod (gaussianReal 0 1)).map
      fun y ↦ y.1 + √(garble σbar N x (virtualArm e σp A N x k)) * y.2 := fun _ _ ↦ rfl
  have hlaw := fun x k ↦ virtual_law (hν (virtualArm e σp A N x k)) (le_max_right _ _)
    (garble_le σbar N x (virtualArm e σp A N x k)) (hν' x k)
  have hνM : ∀ x, IsMarkovKernel (ν' x) := fun x ↦ ⟨fun k ↦ (hlaw x k).1⟩
  have hmean : ∀ x k, (ν' x k)[id] = (ν (virtualArm e σp A N x k))[id] := fun x k ↦ (hlaw x k).2.1
  have hI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hL : ∀ x : α → ℕ → ℝ, cycleStart σp A N x N ≤ Fintype.card α * N :=
    cycleStart_le_card_mul σp A N
  rw [expectedRegret_eq_lintegral e π hσp0.le hN (by omega) (fun x ↦ (hL x).trans (by omega)) ν
    hν' hmean]
  set D : (α → ℕ → ℝ) → ℝ := fun x ↦ ∑ j, excess σp A N (ν j)[id] (x j) with hDdef
  have hD0 : ∀ x, 0 ≤ D x := fun x ↦ sum_nonneg fun j _ ↦ excess_nonneg _ _ _ _ _
  have hDm : Measurable fun x ↦ ENNReal.ofReal (D x) := by
    have : Measurable D := Finset.measurable_sum _ fun j _ ↦ by fun_prop
    fun_prop
  set B : Set (α → ℕ → ℝ) := {x | ∃ k, η * σbar ^ 2 < |varHat N x k - Var[id; ν k]|}
  set V := ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε))
  set c₀ := K * (b - a + 16 * σp * √(A * N))
  set c := 8 * (K * N) + 8 * T + 10 * T * (ρ * √T) / σbar with hc
  have hc₀ : 0 ≤ c₀ := by have := sub_pos.2 hab; positivity
  have hc0 : 0 ≤ c := by positivity
  have hE0 : 0 ≤ 10 * T * (ρ * √T) / σbar := by positivity
  -- the core, for each table
  have hcoreB : ∀ x, randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun u ↦ Algorithm.deterministic
        (fun r p ↦ coreArm e π (T - cycleStart σp A N x N)
          (meanHat N x (refArm e σp A N x)) σbar u
            (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
        (measurable_coreArm_histReward_left e π (T - cycleStart σp A N x N)
          (meanHat N x (refArm e σp A N x)) σbar u)) (ν' x) (T - cycleStart σp A N x N) ≤
      V + ENNReal.ofReal ((6 * T + 10 * T * (ρ * √T) / σbar) * D x) +
        B.indicator (fun _ ↦ ENNReal.ofReal (10 * T * ρ)) x := fun x ↦ by
    have hDx := hD0 x
    have hoff := (randomizedRegret_le_of_gap_le (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun u ↦ Algorithm.deterministic
        (fun r p ↦ coreArm e π (T - cycleStart σp A N x N)
          (meanHat N x (refArm e σp A N x)) σbar u
            (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
        (measurable_coreArm_histReward_left e π (T - cycleStart σp A N x N)
          (meanHat N x (refArm e σp A N x)) σbar u)) (ν' x) (T - cycleStart σp A N x N)
      (gap_virtual_le e hσp0.le hN1 x (hmean x))).trans (ENNReal.ofReal_le_ofReal
        (show _ ≤ 10 * T * ρ + 6 * T * D x from
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le T _)) (by positivity)).trans_eq
            (by ring)))
    by_cases hB : x ∈ B
    · rw [Set.indicator_of_mem hB]
      refine hoff.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
      refine add_le_add (le_add_left (ENNReal.ofReal_le_ofReal ?_)) le_rfl
      gcongr
      linarith
    rw [Set.indicator_of_notMem hB, add_zero]
    by_cases hDs : D x ≤ σbar / √T
    · exact le_add_right (core_le_of_good e π hσbar hσp hcore hν hN1 hT
        (by have := hL x; omega) (Nat.sub_le _ _) hM x hDs
        (fun k ↦ not_lt.1 fun h ↦ hB ⟨k, h⟩) (ν' x) (hν' x))
    · refine hoff.trans (le_add_left (ENNReal.ofReal_le_ofReal ?_))
      rw [not_le, div_lt_iff₀ hs] at hDs
      have : 10 * T * ρ ≤ 10 * T * (ρ * √T) / σbar * D x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσbar]
        calc 10 * T * ρ * σbar ≤ 10 * T * ρ * (D x * √T) := by gcongr
          _ = _ := by ring
      linarith
  -- the cost of Stage 1 and the loss of the best arm, for each table
  have hstage : ∀ x, ∑ k, Bandits.gap ν k * pulls σp A N x k +
      ((T - cycleStart σp A N x N : ℕ) : ℝ) *
        ((⨆ i, (ν i)[id]) - ⨆ i, (ν (virtualArm e σp A N x i))[id]) ≤
      c₀ + (8 * (K * N) + 2 * T) * D x := fun x ↦ by
    have hDx := hD0 x
    have h1 : ∑ k, Bandits.gap ν k * pulls σp A N x k ≤ c₀ + 8 * (K * N) * D x := by
      refine (sum_le_card_nsmul univ _ (b - a + 16 * σp * √(A * N) + 8 * N * D x) fun k _ ↦
        screen_cost a b σbar σp hab hσbar hσp ν hν (fun k ↦ (ν k)[id]) (fun _ ↦ rfl) A hA N hN1
          x k).trans_eq ?_
      rw [card_univ, nsmul_eq_mul]
      ring
    have h2 := mul_le_mul (Nat.cast_le (α := ℝ).2 (Nat.sub_le T (cycleStart σp A N x N)))
      ((iSup_sub_iSup_virtualArm_le e hσp0.le A N x fun j ↦ (ν j)[id]).trans_eq'
        (rfl : (⨆ i, (ν i)[id]) - ⨆ i, (ν (virtualArm e σp A N x i))[id] = _))
      (sub_nonneg.2 (ciSup_le fun i ↦ le_ciSup (f := fun i ↦ (ν i)[id])
        (Set.finite_range _).bddAbove _)) (Nat.cast_nonneg _)
    linarith
  -- the sum of the bounds, and its expectation
  refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal c₀ + V + ENNReal.ofReal c *
    ENNReal.ofReal (D x) + B.indicator (fun _ ↦ ENNReal.ofReal (10 * T * ρ)) x) fun x ↦ ?_).trans ?_
  · have hDx := hD0 x
    refine (add_le_add (ENNReal.ofReal_le_ofReal (hstage x)) (hcoreB x)).trans_eq ?_
    beta_reduce
    rw [ENNReal.ofReal_add hc₀ (by positivity),
      show ENNReal.ofReal c * ENNReal.ofReal (D x) =
        ENNReal.ofReal ((8 * (K * N) + 2 * T) * D x) +
          ENNReal.ofReal ((6 * T + 10 * T * (ρ * √T) / σbar) * D x) by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0, hc]
        congr 1
        ring]
    ring
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const,
    measure_univ, mul_one, lintegral_const_mul _ hDm]
  have hE := lintegral_sum_excess_le hν hσp0 (by linarith : 0 < A) hN1
  have hP := measure_exists_varHat_le hν hab hσbar hσp hη hN1
  have hη0 := hη.1
  clear_value c c₀
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hc₀ (by positivity), ENNReal.ofReal_mul hc0,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 * T * ρ)]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right hE _))
    ((lintegral_indicator_const_le _ _).trans (mul_le_mul_right hP _))).trans_eq ?_
  ring

end Table

section Parameters

/-- `t^n e^{-t/2} → 0`. -/
private lemma tendsto_pow_mul_exp_neg_half (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-t / 2)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_div_const (zero_lt_two' ℝ))).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply, id, neg_div]
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]

/-- **The level `t`** [INC-P001, proof of `thm:u-upper`, Step 0, `(eq:u-P1)` and `(eq:u-P2)`], for
the choice `A = t`, `δ = 1/t²`. -/
private lemma exists_level (K σp σbar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 8 ≤ t ∧ 16 * σp * √(K / t) ≤ ε ∧
      (16 + 20 * σp * √K / σbar * t ^ 2) * (K * (17.2 * σp) * √(2 * K)) *
        (t * Real.exp (-t / 2)) ≤ ε := by
  have h1 : Tendsto (fun t : ℝ ↦ 16 * σp * √(K / t)) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds (x := K).div_atTop tendsto_id)).const_mul (16 * σp)
    simpa using this
  have h2 : Tendsto (fun t : ℝ ↦ (16 + 20 * σp * √K / σbar * t ^ 2) *
      (K * (17.2 * σp) * √(2 * K)) * (t * Real.exp (-t / 2))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_half 1).const_mul (16 * (K * (17.2 * σp) * √(2 * K)))).add
      ((tendsto_pow_mul_exp_neg_half 3).const_mul
        (20 * σp * √K / σbar * (K * (17.2 * σp) * √(2 * K))))
    rw [mul_zero, mul_zero, add_zero] at this
    exact this.congr fun t ↦ by ring
  obtain ⟨t, h8, h3, h4⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    ((h1.eventually (eventually_le_nhds hε)).and (h2.eventually (eventually_le_nhds hε)))).exists
  exact ⟨t, h8, h3, h4⟩

/-- **The parameters** [INC-P001, proof of `thm:u-upper`, Steps 0 and 6]: with `A = t` and
`δ = 1/t²`, `t` large, the local means of the core stay in a box that depends on `t` only, and the
terms of `expectedRegret_screenCore_le` other than the core are at most `4 ε √T` for `T` large. -/
lemma exists_screen_parameters {K σp σbar ε : ℝ} (w : ℝ) (hK : 1 ≤ K) (hσp : 0 < σp)
    (hσbar : 0 < σbar) (hε : 0 < ε) :
    ∃ t : ℝ, 8 ≤ t ∧ ∀ η : ℝ, 0 < η → ∃ T₁ : ℕ, ∀ T ≥ T₁, ∀ N : ℕ, N = ⌊1 / t ^ 2 * T / K⌋₊ →
      0 < T ∧ 1 ≤ N ∧ K * N ≤ T / 2 ∧
      5 * (radius σp t N N * √T) / σbar + 3 ≤ 10 * σp * √(K * t ^ 3) / σbar + 3 ∧
      K * (w + 16 * σp * √(t * N)) +
        (8 * (K * N) + 8 * T + 10 * T * (radius σp t N N * √T) / σbar) *
          (K * (17.2 * σp * Real.exp (-t / 2) / √N)) +
        10 * T * radius σp t N N * (K *
          (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η))) ≤ 4 * ε * √T := by
  obtain ⟨t, ht, hP1, hP2⟩ := exists_level K σp σbar hε
  have hK0 : 0 < K := by linarith
  have ht0 : 0 < t := by linarith
  refine ⟨t, ht, fun η hη ↦ ?_⟩
  set C := 64 * σp ^ 4 / (η ^ 2 * σbar ^ 4) + 2 / η with hC
  have hC0 : 0 < C := by positivity
  set r := 2 * σp * √(K * t ^ 3) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨⌈2 * K * t ^ 2⌉₊ + ⌈(K * w / ε) ^ 2⌉₊ + ⌈10 * r * K * C * (2 * K * t ^ 2) / ε⌉₊,
    fun T hT N hN ↦ ?_⟩
  have hT1 : 2 * K * t ^ 2 ≤ T := Nat.ceil_le.1 (by omega)
  have hT2 : (K * w / ε) ^ 2 ≤ T := Nat.ceil_le.1 (by omega)
  have hT3 : 10 * r * K * C * (2 * K * t ^ 2) / ε ≤ T := Nat.ceil_le.1 (by omega)
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT1
  -- `T / (2 K t²) ≤ N ≤ T / (K t²)`
  rw [show 1 / t ^ 2 * T / K = T / (K * t ^ 2) by field_simp] at hN
  have hNu : N * (K * t ^ 2) ≤ T := by
    rw [← le_div_iff₀ (by positivity), hN]
    exact Nat.floor_le (by positivity)
  have hNl : (T : ℝ) ≤ 2 * K * t ^ 2 * N := by
    have h1 : 2 ≤ T / (K * t ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h := Nat.lt_floor_add_one (T / (K * t ^ 2))
    rw [← hN] at h
    have h2 : T / (K * t ^ 2) ≤ 2 * N := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hN0 : (0 : ℝ) < N := pos_of_mul_pos_right (hT0.trans_le hNl) (by positivity)
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT0
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hss : √(T : ℝ) * √T = T := Real.mul_self_sqrt hT0.le
  have hKN : K * N ≤ T / 2 := by
    have : 2 ≤ t ^ 2 := by nlinarith
    nlinarith [mul_pos hK0 hN0]
  -- the radius
  have hρ0 := radius_nonneg hσp.le t N N
  have hρ : radius σp t N N * √T ≤ r := by
    have h2 : √(2 / N * t) * √T ≤ 2 * √(K * t ^ 3) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ hN0]
      nlinarith
    rw [radius, div_self hN0.ne', Real.log_one, mul_zero, add_zero, mul_assoc, hr]
    nlinarith
  have hinv : √(T : ℝ) / √N ≤ √(2 * K) * t := by
    rw [div_le_iff₀ hsN]
    calc √(T : ℝ) ≤ √(2 * K * t ^ 2 * N) := Real.sqrt_le_sqrt hNl
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq ht0.le]
  refine ⟨by exact_mod_cast hT0, by exact_mod_cast hN0, hKN, ?_, ?_⟩
  · have h : 5 * (radius σp t N N * √T) ≤ 10 * σp * √(K * t ^ 3) := by linarith
    gcongr
  -- the cost of Stage 1
  have h1 : K * w ≤ ε * √T := by
    have := Real.le_sqrt_of_sq_le hT2
    rwa [div_le_iff₀ hε, mul_comm (√_)] at this
  have h2 : K * (16 * σp * √(t * N)) ≤ ε * √T := by
    have h : K * √(t * N) ≤ √(K / t) * √T := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ ht0]
      nlinarith
    calc _ = 16 * σp * (K * √(t * N)) := by ring
      _ ≤ 16 * σp * (√(K / t) * √T) := by gcongr
      _ = 16 * σp * √(K / t) * √T := by ring
      _ ≤ _ := by gcongr
  -- the terms in `E[D]`
  have h3 : (8 * (K * N) + 8 * T + 10 * T * (radius σp t N N * √T) / σbar) *
      (K * (17.2 * σp * Real.exp (-t / 2) / √N)) ≤ ε * √T := by
    have hr2 : r ≤ 2 * σp * √K * t ^ 2 := by
      rw [hr, Real.sqrt_mul hK0.le, ← mul_assoc]
      gcongr
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have hc : 8 * (K * N) + 8 * T + 10 * T * (radius σp t N N * √T) / σbar ≤
        T * (16 + 20 * σp * √K / σbar * t ^ 2) := by
      have h := hρ.trans hr2
      calc _ ≤ 8 * T + 8 * T + 10 * T * (2 * σp * √K * t ^ 2) / σbar := by
            gcongr
            linarith
        _ = _ := by ring
    calc _ ≤ T * (16 + 20 * σp * √K / σbar * t ^ 2) *
          (K * (17.2 * σp * Real.exp (-t / 2) / √N)) := by gcongr
      _ = (16 + 20 * σp * √K / σbar * t ^ 2) * (K * (17.2 * σp)) * Real.exp (-t / 2) *
          (√T / √N) * √T := by nth_rw 1 [← hss]; ring
      _ ≤ (16 + 20 * σp * √K / σbar * t ^ 2) * (K * (17.2 * σp)) * Real.exp (-t / 2) *
          (√(2 * K) * t) * √T := by gcongr
      _ = (16 + 20 * σp * √K / σbar * t ^ 2) * (K * (17.2 * σp) * √(2 * K)) *
          (t * Real.exp (-t / 2)) * √T := by ring
      _ ≤ _ := by gcongr
  -- the variance estimates
  have h4 : 10 * T * radius σp t N N * (K *
      (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η))) ≤ ε * √T := by
    have hNC : (T : ℝ) / N ≤ 2 * K * t ^ 2 := by rwa [div_le_iff₀ hN0]
    rw [div_le_iff₀ hε] at hT3
    rw [← mul_le_mul_iff_left₀ hs, mul_assoc ε, hss]
    calc _ = 10 * (radius σp t N N * √T) * K * C * (T / N) := by
          rw [hC]
          field_simp
      _ ≤ 10 * r * K * C * (2 * K * t ^ 2) := by gcongr
      _ ≤ _ := by linarith
  linarith

end Parameters

/-- [INC-P001, Theorem `thm:u-upper`, the bound on Screen-Core] Let `K ≥ 2`, `a < b` and
`0 < σ̄ ≤ σ_p`. For every `ε ∈ (0, 1]` there are `δ ∈ (0, 1/2]`, `A ≥ 8`, a continuous batched
policy `π°` and `T_1` such that `R_T(SC(δ, A, π°), ν) ≤ (σ̄ V_K + (3σ̄ + 4) ε) √T` for every
`T ≥ T_1` and every `ν ∈ 𝒞(a, b, σ̄, σ_p)^K`.

As in the paper: the parameters `δ`, `A` (`exists_screen_parameters`), the box, the core and the
tolerance `η` (`exists_core_policy`), then `T_1`; the bounds of Steps 2 to 6 are
`expectedRegret_screenCore_le`. The proof gives `2σ̄ + 4` for `3σ̄ + 4`, and does not use
`ε ≤ 1`. -/
@[nolint unusedArguments]
theorem screenCore_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {a b σbar σp : ℝ} (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    {ε : ℝ} (hε : 0 < ε) (_hε₁ : ε ≤ 1) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ A : ℝ, 8 ≤ A ∧
      ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.IsPathContinuous ∧
        ∃ T₁ : ℕ, ∀ T ≥ T₁,
          ∀ ν ∈ Incognita.StochasticBandits.productClass
              (fun _ : α ↦ Incognita.StochasticBandits.subGaussClass a b σbar σp),
            ∀ [ProbabilityTheory.IsMarkovKernel ν],
              Incognita.StochasticBandits.ScreenCore.expectedRegret e σbar σp δ A π ν T ≤
                (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α +
                  ENNReal.ofReal ((3 * σbar + 4) * ε)) * ENNReal.ofReal (Real.sqrt T) := by
  obtain ⟨t, ht, hpar⟩ := exists_screen_parameters (K := Fintype.card α) (b - a)
    (by exact_mod_cast Fintype.card_pos) (hσbar.trans_le hσp) hσbar hε
  have ht2 : 2 ≤ t ^ 2 := by nlinarith
  obtain ⟨π, hπ, η, hη, T₀, hcore⟩ := exists_core_policy e hσbar
    (10 * σp * √(Fintype.card α * t ^ 3) / σbar + 3)
    (16 * (σp ^ 2 + σbar ^ 2) ^ 2 / σbar ^ 4) hε
  obtain ⟨T₁, hT₁⟩ := hpar η hη.1
  refine ⟨1 / t ^ 2, ⟨by positivity, one_div_le_one_div_of_le two_pos ht2⟩, t, ht, π, hπ,
    max T₁ (2 * T₀), fun T hT ν hν _ ↦ ?_⟩
  obtain ⟨hT0, hN1, hKN, hM, hbound⟩ := hT₁ T (le_of_max_le_left hT) _ rfl
  have hTN : T₀ + Fintype.card α * ⌊1 / t ^ 2 * T / Fintype.card α⌋₊ ≤ T := by
    have h : (2 * T₀ : ℝ) ≤ T := by exact_mod_cast le_of_max_le_right hT
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  refine (expectedRegret_screenCore_le e π hab hσbar hσp ht ⟨hη.1, hη.2.trans (by norm_num)⟩
    hcore hν rfl hN1 hT0 hTN hM).trans ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal hbound) le_rfl).trans ?_
  have h2 : ENNReal.ofReal σbar * ENNReal.ofReal (2 * ε) + ENNReal.ofReal (4 * ε) ≤
      ENNReal.ofReal ((3 * σbar + 4) * ε) := by
    rw [← ENNReal.ofReal_mul hσbar.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hσbar hε])
  calc _ = (ENNReal.ofReal σbar * value α + (ENNReal.ofReal σbar * ENNReal.ofReal (2 * ε) +
        ENNReal.ofReal (4 * ε))) * ENNReal.ofReal √T := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * ε), ENNReal.ofReal_mul hσbar.le]
        ring
    _ ≤ _ := by gcongr

end Incognita.P001
