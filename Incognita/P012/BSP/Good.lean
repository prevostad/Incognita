/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.GoodStep
public import Incognita.ForMathlib.Probability.Distributions.Bernoulli

/-! # P012, `lem:bsp-good`: good batches are certified and accurate

`bsp_good_batches`: `∑_{j ≥ ℓ_2} (K + U_{j+1}) P_θ(ĉ_j = a, 𝒢_jᶜ) < ∞` under `BSP(ε)` at a regular
instance [INC-P012, Lemma `lem:bsp-good`].

* `BSP.isCertified_of_accurate`, `BSP.isGood_of_accurate`: Steps 1 to 4 of the paper's proof, from
  the deterministic lemmas of `Incognita/P012/BSP/GoodStep.lean`.
* `BSP.exists_inaccurate_le`: Step 5, the probability that the leader is `a` and the means are
  inaccurate is at most `C L e^{-c L^{3/4}}`, `L = log t_ℓ`.
* The sum is then bounded by the series of the wrong leaders (`bsp_wrong_leader_summable`) and by
  two series of `Grid.summable_rpow_mul_exp_neg`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

namespace BSP

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [Nontrivial α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} {ε : ℝ}

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Under every learner on an instance of `Θ_B`, almost surely every reward is `0` or `1`. -/
lemma ae_feedback_eq_zero_or_eq_one [Finite α] (alg : Algorithm Unit α ℝ) {θ : Kernel α ℝ}
    [IsMarkovKernel θ] (hθ : θ ∈ bernoulliClass α) :
    ∀ᵐ τ ∂(trajMeasure alg (Environment.bandit θ)), ∀ n,
      IT.feedback n τ = 0 ∨ IT.feedback n τ = 1 := by
  refine (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit θ)).ae_forall_feedback_mem_bandit
    (s := {0, 1}) (Set.toFinite _).measurableSet fun b ↦ ?_
  obtain ⟨p, -, -, rfl⟩ := hθ
  rw [LMLExplore.Bandits.bernoulliBandit_apply]
  exact ae_bernoulliMeasure_eq_zero_or_eq_one (p b)

lemma radius_nonneg {K : ℕ} (g : Grid K) (ℓ : ℕ) : 0 ≤ BSP.radius g ℓ :=
  Real.rpow_nonneg (Real.log_natCast_nonneg _) _

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Steps 1 to 3] Let `ℓ ≥ 1` be a rank satisfying the
conditions of the paper's `ℓ_2`, and `η ≥ 0` weights such that the constraints of `η` at the
empirical means `m̂(t_{ℓ+1})` hold up to the factor `1 - ε/20`. If the leader is `a = a⋆(θ)` at
`t_ℓ` and `t_{ℓ+1}`, the allocation at `t_ℓ` is at least `(1 - ε/20) η`, and the empirical means are
accurate at `t_{ℓ+1}`, then the leader is certified at `t_{ℓ+1}`. -/
lemma isCertified_of_accurate {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}
    {e : Fin (Fintype.card α) ≃ α} {g : Grid (Fintype.card α)} {ℓ : ℕ}
    (hΘ : Θ ⊆ bernoulliClass α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω))
    (hbin : ∀ n, Y n ω = 0 ∨ Y n ω = 1) (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ)
    (hG5 : (1 - ε / 20) * Real.log (g.t (ℓ + 1)) ≤ Real.log ((g.t (ℓ + 1) : ℝ) / 2))
    (hG7 : BSP.threshold ε g (ℓ + 1) ≤
      ((g.t (ℓ + 1) : ℝ) - g.t ℓ) * Real.log (g.t (ℓ + 1)) ^ (-(1 / 2 : ℝ)))
    {θ : Kernel α ℝ} {η : α → ℝ} (hη : ∀ b, 0 ≤ η b)
    {δ₀ Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ b, b ≠ bestArm θ → Δ ≤ meanVec θ (bestArm θ) - meanVec θ b)
    (hδΔ : δ₀ < Δ / 4) (h01 : ∀ b, δ₀ < meanVec θ b ∧ δ₀ < 1 - meanVec θ b)
    (hP1 : ∀ l ∈ BSP.localAlternatives Θ (fun b ↦ empMean A Y b (g.t (ℓ + 1)) ω) (bestArm θ)
      (BSP.radius g (ℓ + 1)), ENNReal.ofReal (1 - ε / 20) ≤ ∑ b ∈ univ.erase (bestArm θ),
        ENNReal.ofReal (η b) * LMLExplore.klBer (empMean A Y b (g.t (ℓ + 1)) ω) (meanVec l b))
    (hall : ∀ b, b ≠ bestArm θ → (1 - ε / 20) * η b ≤
      BSP.batchAllocation Θ e ε g ℓ (history O A Y (g.t ℓ) ω) b)
    (hR1' : BSP.radius g (ℓ + 1) ≤ δ₀)
    (hR2 : ∀ b, (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * η b * Real.log (g.t (ℓ + 1)) ≤
      g.netSize 2 (ℓ + 1))
    (hR3 : BSP.threshold ε g (ℓ + 1) ≤ Δ ^ 2 / 8 * g.netSize 2 (ℓ + 1))
    (hlead : BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) = bestArm θ)
    (hlead' : BSP.leader e g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) = bestArm θ)
    (hA' : ∀ b, |empMean A Y b (g.t (ℓ + 1)) ω - meanVec θ b| ≤ δ₀) :
    BSP.IsCertified Θ e ε g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) := by
  have hpm : HY.pseudoMean 0 (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1)) =
      fun b ↦ empMean A Y b (g.t (ℓ + 1)) ω := funext fun b ↦ pseudoMean_zero_history _ b
  have hv01 (b : α) : empMean A Y b (g.t (ℓ + 1)) ω ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := abs_le.mp (hA' b)
    exact ⟨by linarith [h.1, (h01 b).1], by linarith [h.2, (h01 b).2]⟩
  -- Step 1
  have hgapv (b : α) (hb : b ≠ bestArm θ) :
      Δ / 2 < empMean A Y (bestArm θ) (g.t (ℓ + 1)) ω - empMean A Y b (g.t (ℓ + 1)) ω := by
    linarith [(abs_le.mp (hA' (bestArm θ))).1, (abs_le.mp (hA' b)).2, hgap b hb]
  have hB : BSP.IsBinary (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1)) :=
    (isBinary_history le_rfl).mpr fun i _ ↦ hbin i
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · -- Steps 2 and 3
    rw [BSP.testStat, ite_eq_left hB, hlead', hpm]
    refine le_iInf₂ fun l hl ↦ ?_
    simp only [HY.count_history le_rfl]
    have hIcc (b : α) := Set.Ioo_subset_Icc_self (hv01 b)
    by_cases hcert : BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω)
    · exact threshold_le_sum_of_isCertified_prev hΘ hε hrun hℓ hlong hG5 hG7 hη hR2 hlead hcert
        hall hIcc hP1 hl.1 hl.2
    · refine ofReal_le_sum_of_le_count (hΘ hl.1) hl.2 hIcc (half_pos hΔ).le
        (fun b hb ↦ (hgapv b hb).le) (fun b ↦ (Nat.le_add_left _ _).trans
          (((bsp_batch_bounds hΘ e hε g O A Y ω hrun hℓ rfl).2 hlong).2.1 hcert b).1)
        (hR3.trans_eq (by ring))
  · rw [hpm]
    exact hv01
  · rw [hlead', hpm]
    intro b hb
    linarith [hgapv b hb]
  · rw [hlead', hpm]
    intro b hb
    linarith [hgapv b hb]

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Steps 1 to 4] Let `ℓ ≥ 1` be a rank satisfying the
conditions of the paper's `ℓ_2`; in (R1), `ρ ≤ δ₀ < Δ/4` is enough. If the leader is `a = a⋆(θ)` at
`t_ℓ` and `t_{ℓ+1}` and the empirical means are accurate at both, then `𝒢_{ℓ+1}` holds. -/
lemma isGood_of_accurate {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}
    {e : Fin (Fintype.card α) ≃ α} {g : Grid (Fintype.card α)} {ℓ : ℕ}
    (hΘ : Θ ⊆ bernoulliClass α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω))
    (hbin : ∀ n, Y n ω = 0 ∨ Y n ω = 1) (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ)
    (hG5 : (1 - ε / 20) * Real.log (g.t (ℓ + 1)) ≤ Real.log ((g.t (ℓ + 1) : ℝ) / 2))
    (hG7 : BSP.threshold ε g (ℓ + 1) ≤
      ((g.t (ℓ + 1) : ℝ) - g.t ℓ) * Real.log (g.t (ℓ + 1)) ^ (-(1 / 2 : ℝ)))
    {θ : Kernel α ℝ} {η : α → ℝ}
    (hη : η = BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0)
    {δ₀ δ₁ Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ b, b ≠ bestArm θ → Δ ≤ meanVec θ (bestArm θ) - meanVec θ b)
    (hδΔ : δ₀ < Δ / 4) (h01 : ∀ b, δ₀ < meanVec θ b ∧ δ₀ < 1 - meanVec θ b)
    (hP : ∀ v : α → ℝ, (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - meanVec θ b| ≤ δ₀) →
      ∀ ρ ∈ Set.Icc 0 δ₀,
        (∀ l ∈ BSP.localAlternatives Θ v (bestArm θ) ρ, ENNReal.ofReal (1 - ε / 20) ≤
          ∑ b ∈ univ.erase (bestArm θ),
            ENNReal.ofReal (η b) * LMLExplore.klBer (v b) (meanVec l b)) ∧
        (|v (bestArm θ) - meanVec θ (bestArm θ)| ≤ 1 / 2 * ρ → ∀ b, b ≠ bestArm θ →
          (1 - ε / 20) * η b ≤
              BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ∧
            BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ≤ η b + δ₁))
    (hR1 : BSP.radius g ℓ ≤ δ₀) (hR1' : BSP.radius g (ℓ + 1) ≤ δ₀)
    (hR2 : ∀ b, (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * η b * Real.log (g.t (ℓ + 1)) ≤
      g.netSize 2 (ℓ + 1))
    (hR3 : BSP.threshold ε g (ℓ + 1) ≤ Δ ^ 2 / 8 * g.netSize 2 (ℓ + 1))
    (hlead : BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) = bestArm θ)
    (hlead' : BSP.leader e g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) = bestArm θ)
    (hA : (∀ b, |empMean A Y b (g.t ℓ) ω - meanVec θ b| ≤ δ₀) ∧
      |empMean A Y (bestArm θ) (g.t ℓ) ω - meanVec θ (bestArm θ)| ≤ 1 / 2 * BSP.radius g ℓ)
    (hA' : (∀ b, |empMean A Y b (g.t (ℓ + 1)) ω - meanVec θ b| ≤ δ₀) ∧
      |empMean A Y (bestArm θ) (g.t (ℓ + 1)) ω - meanVec θ (bestArm θ)| ≤
        1 / 2 * BSP.radius g (ℓ + 1)) :
    BSP.IsGood Θ e ε g θ δ₁ (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) := by
  have hpm (k : ℕ) : HY.pseudoMean 0 (history O A Y (g.t k) ω) (g.t k) =
      fun b ↦ empMean A Y b (g.t k) ω := funext fun b ↦ pseudoMean_zero_history _ b
  have hIoo {v : α → ℝ} (hv : ∀ b, |v b - meanVec θ b| ≤ δ₀) (b : α) : v b ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := abs_le.mp (hv b)
    exact ⟨by linarith [h.1, (h01 b).1], by linarith [h.2, (h01 b).2]⟩
  have hP' := hP _ (hIoo hA'.1) hA'.1 _ ⟨radius_nonneg g _, hR1'⟩
  have hC : BSP.IsCertified Θ e ε g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) := by
    refine isCertified_of_accurate hΘ hε hrun hbin hℓ hlong hG5 hG7
      (fun b ↦ hη ▸ allocation_nonneg _ _ _ _ _ b) hΔ hgap hδΔ h01 hP'.1 (fun b hb ↦ ?_) hR1' hR2
      hR3 hlead hlead' hA'.1
    rw [BSP.batchAllocation, hlead, hpm]
    exact ((hP _ (hIoo hA.1) hA.1 _ ⟨radius_nonneg g _, hR1⟩).2 hA.2 b hb).1
  -- Step 4
  refine ⟨hlead', hC, fun b hb ↦ ?_⟩
  rw [BSP.batchAllocation, hlead', hpm, ← hη]
  exact (hP'.2 hA'.2 b hb).2

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Step 5, inaccurate means] With `L = log t_ℓ`, for
every large `ℓ`, the probability that the leader at `t_ℓ` is `a = a⋆(θ)` and that some mean is at
distance more than `δ₀` of its empirical mean, or `m_a` at distance more than `ρ_ℓ/2`, is at most
`C L e^{-c L^{3/4}}`. -/
lemma exists_inaccurate_le (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ ℓ in atTop,
      (trajMeasure (bsp Θ e ε g) (Environment.bandit θ)).real
        {τ | BSP.leader e g (ℓ + 1)
              (history IT.obs IT.action IT.feedback (g.t (ℓ + 1)) τ) = bestArm θ ∧
          ¬ ((∀ b, |empMean IT.action IT.feedback b (g.t (ℓ + 1)) τ - meanVec θ b| ≤ δ₀) ∧
            |empMean IT.action IT.feedback (bestArm θ) (g.t (ℓ + 1)) τ -
              meanVec θ (bestArm θ)| ≤ 1 / 2 * BSP.radius g (ℓ + 1))} ≤
        C * (g.logEnd (ℓ + 1) * Real.exp (-(c * g.logEnd (ℓ + 1) ^ (3 / 4 : ℝ)))) := by
  set P := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  obtain ⟨-, ℓ₀, hℓ₀, hG⟩ := bsp_grid_ranks hε g hx hg rfl
  have hx0 : 0 < x := by linarith
  set c := min (δ₀ ^ 2) (1 / (16 * x ^ 2))
  set C₁ := Fintype.card α * (2 + 1 / δ₀ ^ 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + 6, c, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ℓ₀,
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1] with ℓ hℓ hL1
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨hG1, -, hG3, -, hG5, hG6, -⟩ := hG (ℓ + 1) (by omega)
  rw [Nat.add_sub_cancel] at hG1
  simp only [Function.comp_apply] at hL1
  have hlogL : Real.log (g.t (ℓ + 1)) = g.logEnd (ℓ + 1) := rfl
  have hl0 := g.logEnd_pos hℓ1
  have hLl : g.logEnd (ℓ + 1) ≤ 2 * x * g.logEnd ℓ := by
    rw [g.logEnd_succ_eq hℓ1]
    exact mul_le_mul_of_nonneg_right hG3.2 hl0.le
  have ht1 : 1 ≤ g.t (ℓ + 1) := by have := g.two_le_t (ℓ := ℓ + 1) (by omega); omega
  set L := g.logEnd (ℓ + 1)
  have hL0 : 0 < L := by linarith
  set ρ := BSP.radius g (ℓ + 1) with hρ_def
  have hρ : 0 < ρ := by rw [hρ_def, BSP.radius, hlogL]; positivity
  set E₁ : α → Set _ := fun b ↦ {τ | 1 / 2 * L ^ (3 / 4 : ℝ) ≤
    (pullCount IT.action b (g.t (ℓ + 1)) τ : ℝ) ∧
      δ₀ ≤ |empMean IT.action IT.feedback b (g.t (ℓ + 1)) τ - meanVec θ b|}
  set E₂ := {τ | g.logEnd ℓ ^ 2 / 2 ≤ (pullCount IT.action (bestArm θ) (g.t (ℓ + 1)) τ : ℝ) ∧
    1 / 2 * ρ ≤ |empMean IT.action IT.feedback (bestArm θ) (g.t (ℓ + 1)) τ -
      meanVec θ (bestArm θ)|}
  refine (ENNReal.toReal_mono (measure_ne_top P ((⋃ b, E₁ b) ∪ E₂)) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add_left (measureReal_iUnion_fintype_le _) _).trans
      ?_))
  · filter_upwards [ae_run Θ e ε g θ] with τ hrun hτ
    obtain ⟨hlead, hacc⟩ := hτ
    by_cases h : ∀ b, |empMean IT.action IT.feedback b (g.t (ℓ + 1)) τ - meanVec θ b| ≤ δ₀
    · refine Or.inr ⟨?_, (not_le.mp fun h' ↦ hacc ⟨h, h'⟩).le⟩
      have h1 := netSize_le_two_mul_pullCount_leader hΘ hε hrun hℓ1 hG1
      rw [hlead] at h1
      have h2 : (g.netSize 2 (ℓ + 1) : ℝ) ≤
          2 * pullCount IT.action (bestArm θ) (g.t (ℓ + 1)) τ := by exact_mod_cast h1
      have h3 : g.logEnd ℓ ^ 2 ≤ g.netSize 2 (ℓ + 1) := by
        rw [g.netSize_succ 2 hℓ1, ← Real.rpow_two]
        exact Nat.le_ceil _
      linarith
    · obtain ⟨b, hb⟩ := not_forall.mp h
      exact Or.inl (Set.mem_iUnion.mpr
        ⟨b, half_rpow_le_pullCount hΘ hε hrun hℓ1 hG1 hG5.2 hG6 b, (not_le.mp hb).le⟩)
  · have hrp : 0 ≤ L ^ (3 / 4 : ℝ) := by positivity
    have h1 (b : α) : P.real (E₁ b) ≤
        (2 + 1 / δ₀ ^ 2) * Real.exp (-(c * L ^ (3 / 4 : ℝ))) := by
      refine (empMean_deviation _ θ (hΘ hθ) b ht1 (by positivity) hδ₀).trans ?_
      gcongr
      have := mul_le_mul_of_nonneg_right (min_le_left (δ₀ ^ 2) (1 / (16 * x ^ 2))) hrp
      linarith
    have h2 : P.real E₂ ≤ 6 * L * Real.exp (-(c * L ^ (3 / 4 : ℝ))) := by
      refine (empMean_deviation _ θ (hΘ hθ) _ ht1 (by positivity) (by positivity)).trans ?_
      have h3 : (1 / 2 * ρ) ^ 2 = 1 / 4 * (L ^ (1 / 2 : ℝ))⁻¹ := by
        rw [mul_pow, hρ_def, BSP.radius, hlogL, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le,
          ← Real.rpow_neg hL0.le]
        norm_num
      have h4 : L ^ (1 / 2 : ℝ) ≤ L := Real.rpow_le_self_of_one_le hL1 (by norm_num)
      have h5 : L ^ 2 ≤ 4 * x ^ 2 * g.logEnd ℓ ^ 2 := by
        calc L ^ 2 ≤ (2 * x * g.logEnd ℓ) ^ 2 := by gcongr
          _ = _ := by ring
      have h6 : L ^ (3 / 4 : ℝ) ≤ (L ^ (1 / 2 : ℝ))⁻¹ * L ^ 2 := by
        rw [← Real.rpow_neg hL0.le, ← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h7 : c * L ^ (3 / 4 : ℝ) ≤ 2 * (1 / 2 * ρ) ^ 2 * (g.logEnd ℓ ^ 2 / 2) := by
        calc c * L ^ (3 / 4 : ℝ) ≤ 1 / (16 * x ^ 2) * ((L ^ (1 / 2 : ℝ))⁻¹ * L ^ 2) := by
              gcongr
              exact min_le_right _ _
          _ ≤ 1 / (16 * x ^ 2) * ((L ^ (1 / 2 : ℝ))⁻¹ * (4 * x ^ 2 * g.logEnd ℓ ^ 2)) := by gcongr
          _ = _ := by
              rw [h3]
              field_simp
              ring
      have h8 : 2 + 1 / (1 / 2 * ρ) ^ 2 ≤ 6 * L := by
        rw [h3, one_div, mul_inv, inv_inv]
        linarith
      refine mul_le_mul h8 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    calc _ ≤ ∑ _b : α, (2 + 1 / δ₀ ^ 2) * Real.exp (-(c * L ^ (3 / 4 : ℝ))) +
          6 * L * Real.exp (-(c * L ^ (3 / 4 : ℝ))) :=
          add_le_add (sum_le_sum fun b _ ↦ h1 b) h2
      _ = C₁ * (1 * Real.exp (-(c * L ^ (3 / 4 : ℝ)))) +
          6 * (L * Real.exp (-(c * L ^ (3 / 4 : ℝ)))) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ C₁ * (L * Real.exp (-(c * L ^ (3 / 4 : ℝ)))) +
          6 * (L * Real.exp (-(c * L ^ (3 / 4 : ℝ)))) := by gcongr
      _ = _ := by ring

end BSP

/-- [INC-P012, Lemma `lem:bsp-good`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio
limit `x`, and a regular instance `θ ∈ Θ` with `a = a⋆(θ)` and `η⋆ = η_σ(μ(θ), a, 0)`. Let
`δ_1 > 0` with `δ_1 ≤ (ε/20) η⋆_b` for every `b ≠ a` with `η⋆_b > 0` if `Λ(θ) ≠ ∅`, and `δ_1 = 0`
if `Λ(θ) = ∅`. Under `BSP(ε)`, `∑_{j ≥ ℓ_2} (K + U_{j+1}) P_θ(ĉ_j = a, 𝒢_jᶜ) < ∞` for some
`ℓ_2 ≥ 3`.

The summability does not depend on the rank: the proof takes `ℓ_2 = 3` and uses the conditions of
the paper's `ℓ_2` for all large `j` only. -/
theorem bsp_good_batches {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ
      (Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
      (Incognita.BatchedBandits.meanVec θ) (Bandits.bestArm θ) 0) {δ₁ : ℝ}
    (hδ : (Incognita.BatchedBandits.confusing Θ θ).Nonempty →
      0 < δ₁ ∧ ∀ b, b ≠ Bandits.bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : Incognita.BatchedBandits.confusing Θ θ = ∅ → δ₁ = 0) :
    ∃ ℓ₂ : ℕ, 3 ≤ ℓ₂ ∧ Summable fun j : ℕ ↦
      (Fintype.card α + g.netSize 2 (ℓ₂ + j + 1) : ℝ) *
        (Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
          (Learning.Environment.bandit θ)).real
          {τ | Incognita.BatchedBandits.BSP.leader e g (ℓ₂ + j)
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (ℓ₂ + j)) τ) =
              Bandits.bestArm θ ∧
            ¬ Incognita.BatchedBandits.BSP.IsGood Θ e ε g θ δ₁ (ℓ₂ + j)
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (ℓ₂ + j)) τ)} := by
  obtain ⟨hε0, hε1⟩ := id hε
  have hx0 : 0 < x := by linarith
  set P := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  -- it is enough to bound the terms `j = ℓ + 2` for large `ℓ`
  set F : ℕ → ℝ := fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ) *
    P.real {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) = bestArm θ ∧
      ¬ BSP.IsGood Θ e ε g θ δ₁ j (history IT.obs IT.action IT.feedback (g.t j) τ)} with hF
  suffices h : Summable fun ℓ ↦ F (ℓ + 2) by
    refine ⟨3, le_rfl, ?_⟩
    have h' := (summable_nat_add_iff 3).mpr ((summable_nat_add_iff 2).mp h)
    simpa only [hF, add_comm _ 3] using h'
  -- the constants
  set Δ := ⨅ b : {b // b ≠ bestArm θ}, (meanVec θ (bestArm θ) - meanVec θ b)
  have hΔ : 0 < Δ := iInf_sub_pos fun b hb ↦ meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  have hη0 (b : α) : 0 ≤ η b := hη ▸ BSP.allocation_nonneg _ _ _ _ _ b
  obtain ⟨δ₀, hδ₀, hδΔ, h01, hP⟩ := exists_accuracy hΘ hε hθ hr hη hδ hδ'
  obtain ⟨-, ℓ₀, hℓ₀, hG⟩ := bsp_grid_ranks hε g hx hg rfl
  obtain ⟨C, c, hC, hc, hQ⟩ := BSP.exists_inaccurate_le hΘ e hε g hx hg θ hθ hδ₀
  set Q : ℕ → ℝ := fun ℓ ↦ P.real {τ | BSP.leader e g ℓ
      (history IT.obs IT.action IT.feedback (g.t ℓ) τ) = bestArm θ ∧
    ¬ ((∀ b, |empMean IT.action IT.feedback b (g.t ℓ) τ - meanVec θ b| ≤ δ₀) ∧
      |empMean IT.action IT.feedback (bestArm θ) (g.t ℓ) τ - meanVec θ (bestArm θ)| ≤
        1 / 2 * BSP.radius g ℓ)}
  -- the conditions (R1)–(R3) for large ranks
  have hR1 : ∀ᶠ ℓ in atTop, BSP.radius g ℓ ≤ δ₀ :=
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      g.tendsto_logEnd_atTop).eventually_le_const hδ₀
  have hR2 : ∀ᶠ ℓ in atTop, ∀ b, (1 + 3 * ε / 4) * (4 * x ^ 2) * η b * g.logEnd ℓ ≤
      g.netSize 2 ℓ := eventually_all.mpr fun b ↦
    g.eventually_mul_logEnd_le_netSize hg one_lt_two (by have := hη0 b; positivity)
  have hR3 : ∀ᶠ ℓ in atTop, 8 / Δ ^ 2 * ((1 + ε / 4) * (4 * x ^ 2)) * g.logEnd ℓ ≤
      g.netSize 2 ℓ := g.eventually_mul_logEnd_le_netSize hg one_lt_two (by positivity)
  have hs1 := tendsto_add_atTop_nat 1
  have hs2 := tendsto_add_atTop_nat 2
  -- the three series
  have hS := Grid.summable_rpow_mul_exp_neg g hx hg hc (show (0 : ℝ) < 3 / 4 by norm_num) 3
  set W : ℝ := Fintype.card α + 2
  have hS1 := bsp_wrong_leader_summable hΘ e hε g hx hg θ hθ
  have hS2 := ((summable_nat_add_iff 1).mpr hS).mul_left (W * (4 * x ^ 2) * C)
  have hS3 := ((summable_nat_add_iff 2).mpr hS).mul_left (W * C)
  refine Summable.of_norm_bounded_eventually_nat ((hS1.add hS2).add hS3) ?_
  filter_upwards [eventually_ge_atTop ℓ₀, hQ, hs1.eventually hQ, hs1.eventually hR1,
    hs2.eventually hR1, hs2.eventually hR2, hs2.eventually hR3,
    (g.tendsto_logEnd_atTop.comp hs2).eventually_ge_atTop 1] with ℓ hℓ hQ1 hQ2 hR1 hR1' hR2 hR3 hL1
  obtain ⟨-, -, hG3, -⟩ := hG (ℓ + 1) (by omega)
  obtain ⟨hG1, hG2, hG3', -, hG5, -, hG7, -⟩ := hG (ℓ + 2) (by omega)
  simp only [Function.comp_apply] at hL1
  rw [show ℓ + 2 - 1 = ℓ + 1 by omega] at hG1 hG2 hG7
  have hw0 : (0 : ℝ) ≤ Fintype.card α + g.netSize 2 (ℓ + 2 + 1) := by positivity
  have hratio : g.ratio (ℓ + 1) ^ 2 ≤ 4 * x ^ 2 := by
    calc g.ratio (ℓ + 1) ^ 2 ≤ (2 * x) ^ 2 :=
          pow_le_pow_left₀ (zero_le_one.trans (g.one_le_ratio _)) hG3.2 2
      _ = _ := by ring
  have hL0 : 0 ≤ g.logEnd (ℓ + 2) := by linarith
  -- Steps 1 to 4: the failure events
  have hsub : P.real {τ | BSP.leader e g (ℓ + 2)
        (history IT.obs IT.action IT.feedback (g.t (ℓ + 2)) τ) = bestArm θ ∧
      ¬ BSP.IsGood Θ e ε g θ δ₁ (ℓ + 2)
        (history IT.obs IT.action IT.feedback (g.t (ℓ + 2)) τ)} ≤
      P.real {τ | BSP.leader e g (ℓ + 1)
        (history IT.obs IT.action IT.feedback (g.t (ℓ + 1)) τ) ≠ bestArm θ} + Q (ℓ + 1) +
        Q (ℓ + 2) := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    filter_upwards [BSP.ae_run Θ e ε g θ,
      BSP.ae_feedback_eq_zero_or_eq_one (bsp Θ e ε g) (hΘ hθ)] with τ hrun hbin hτ
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h1 := not_not.mp h1
    refine hτ.2 (BSP.isGood_of_accurate hΘ hε hrun hbin (ℓ := ℓ + 1) (by omega) hG1 hG5.1 hG7 hη
      hΔ (fun b hb ↦ iInf_sub_le hb) hδΔ h01 hP hR1 hR1' (fun b ↦ ?_) ?_ h1 hτ.1
      (not_not.mp fun h ↦ h2 ⟨h1, h⟩) (not_not.mp fun h ↦ h3 ⟨hτ.1, h⟩))
    · refine le_trans ?_ (hR2 b)
      have := hη0 b
      change _ * g.logEnd (ℓ + 2) ≤ _
      gcongr
    · have h4 : BSP.threshold ε g (ℓ + 2) ≤
          (1 + ε / 4) * (4 * x ^ 2) * g.logEnd (ℓ + 2) := by
        rw [BSP.threshold, show ℓ + 2 - 1 = ℓ + 1 by omega]
        change _ * g.logEnd (ℓ + 2) ≤ _
        gcongr
      refine h4.trans ?_
      calc _ = Δ ^ 2 / 8 * (8 / Δ ^ 2 * ((1 + ε / 4) * (4 * x ^ 2)) * g.logEnd (ℓ + 2)) := by
            field_simp
        _ ≤ _ := by gcongr
  -- the weights
  have hw : (Fintype.card α + g.netSize 2 (ℓ + 2 + 1) : ℝ) ≤ W * g.logEnd (ℓ + 2) ^ 2 := by
    have h1 := g.netSize_succ_le 2 (ℓ := ℓ + 2) (by omega)
    rw [Real.rpow_two] at h1
    have h2 : 1 ≤ g.logEnd (ℓ + 2) ^ 2 := one_le_pow₀ hL1
    have h3 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    simp only [W]
    nlinarith
  have hw' : (Fintype.card α + g.netSize 2 (ℓ + 2 + 1) : ℝ) ≤
      W * (4 * x ^ 2) * g.logEnd (ℓ + 1) ^ 2 := by
    refine hw.trans ?_
    have h1 : g.logEnd (ℓ + 2) ≤ 2 * x * g.logEnd (ℓ + 1) := by
      rw [g.logEnd_succ_eq (by omega)]
      exact mul_le_mul_of_nonneg_right hG3'.2 (g.logEnd_nonneg _)
    calc W * g.logEnd (ℓ + 2) ^ 2 ≤ W * (2 * x * g.logEnd (ℓ + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have hcube (y : ℝ) : y ^ (3 : ℝ) = y ^ 2 * y := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  rw [Real.norm_of_nonneg (mul_nonneg hw0 measureReal_nonneg)]
  refine (mul_le_mul_of_nonneg_left hsub hw0).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right hG2 measureReal_nonneg
  · calc _ ≤ W * (4 * x ^ 2) * g.logEnd (ℓ + 1) ^ 2 * (C * (g.logEnd (ℓ + 1) *
          Real.exp (-(c * g.logEnd (ℓ + 1) ^ (3 / 4 : ℝ))))) :=
          mul_le_mul hw' hQ1 measureReal_nonneg (by positivity)
      _ = _ := by
          rw [hcube]
          ring
  · calc _ ≤ W * g.logEnd (ℓ + 2) ^ 2 * (C * (g.logEnd (ℓ + 2) *
          Real.exp (-(c * g.logEnd (ℓ + 2) ^ (3 / 4 : ℝ))))) :=
          mul_le_mul hw hQ2 measureReal_nonneg (by positivity)
      _ = _ := by
          rw [hcube]
          ring

end Incognita.P012
