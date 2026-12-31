/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.LinearIrregular

/-! # P012, after `cor:linear`: a linear instance at which the bound of `BSP(ε)` fails

Proof of the frozen statement `Incognita.Statements.P012.linear_irregular_bsp`, the example in the
text after [INC-P012, Corollary `cor:linear`], for the learner.

* `BSP.ae_eventually_leader_eq`, `BSP.ae_eventually_accurate`: for every class `Θ ⊆ Θ_B` and every
  `θ ∈ Θ`, regular or not, almost surely the leader is `a⋆(θ)` and the empirical means are accurate
  at every large batch end (Borel–Cantelli, from `lem:bsp-leader` and Step 5 of `lem:bsp-good`);
* `eventually_isCertified_irregular`: along such a run on the irregular instance, the allocation
  tends to `1 / kl(2/5, 1/2)` (`tendsto_allocation_irregular`), the leader is certified at every
  large batch end (`BSP.isCertified_of_accurate` with the weights `(0, 1 / kl(2/5, 1/2))`), and the
  arm `2` is pulled at least `log t_ℓ / (4 kl(2/5, 1/2))` times;
* the failure of the upper bound is then Fatou's lemma, since `C(θ) = 0`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Finset
open Incognita.BatchedBandits
open LMLExplore (klBer)

open scoped ENNReal Topology

namespace Incognita.P012

namespace BSP

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} {ε : ℝ}

/-- For `θ ∈ Θ ⊆ Θ_B`, regular or not, almost surely the leader of `BSP(ε)` is `a⋆(θ)` at every
large batch end: Borel–Cantelli and [INC-P012, Lemma `lem:bsp-leader`], the batches having at least
one round. -/
lemma ae_eventually_leader_eq (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∀ᵐ τ ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ)), ∀ᶠ ℓ in atTop,
      BSP.leader e g ℓ (history IT.obs IT.action IT.feedback (g.t ℓ) τ) = bestArm θ := by
  set P := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  have h : Summable fun ℓ ↦ P.real
      {τ | BSP.leader e g ℓ (history IT.obs IT.action IT.feedback (g.t ℓ) τ) ≠ bestArm θ} := by
    refine (summable_wrong_leader hΘ e hε g hx hg θ hθ).of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) fun ℓ ↦ le_mul_of_one_le_left measureReal_nonneg ?_
    have h1 : (g.t ℓ : ℝ) + 1 ≤ g.t (ℓ + 1) := by exact_mod_cast g.strictMono ℓ.lt_succ_self
    linarith
  have h' := h.tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  exact (ae_eventually_notMem h').mono fun τ hτ ↦ hτ.mono fun ℓ hℓ ↦ not_not.1 hℓ

/-- For `θ ∈ Θ ⊆ Θ_B`, regular or not, and `δ₀ > 0`, almost surely under `BSP(ε)`, at every large
batch end, the empirical means are at distance at most `δ₀` of the means, and that of `a⋆(θ)` at
distance at most `ρ_ℓ/2`: Borel–Cantelli and `BSP.exists_inaccurate_le`. -/
lemma ae_eventually_accurate (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) :
    ∀ᵐ τ ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ)), ∀ᶠ ℓ in atTop,
      (∀ b, |empMean IT.action IT.feedback b (g.t ℓ) τ - meanVec θ b| ≤ δ₀) ∧
        |empMean IT.action IT.feedback (bestArm θ) (g.t ℓ) τ - meanVec θ (bestArm θ)| ≤
          1 / 2 * BSP.radius g ℓ := by
  obtain ⟨C, c, -, hc, hQ⟩ := exists_inaccurate_le hΘ e hε g hx hg θ hθ hδ₀
  have hS := (summable_nat_add_iff 1).2
    ((Grid.summable_rpow_mul_exp_neg g hx hg hc (show (0 : ℝ) < 3 / 4 by norm_num) 1).mul_left C)
  have h := (Summable.of_norm_bounded_eventually_nat hS (hQ.mono fun ℓ hℓ ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.rpow_one]
    exact hℓ)).tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  filter_upwards [ae_eventually_notMem h, ae_eventually_leader_eq hΘ e hε g hx hg θ hθ]
    with τ h1 h2
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h1, h2, eventually_ge_atTop 1]
    with ℓ h1 h2 hℓ
  rw [Nat.sub_add_cancel hℓ] at h1
  exact not_not.1 fun h ↦ h1 ⟨h2, h⟩

/-- For `θ ∈ Θ ⊆ Θ_B`, regular or not, almost surely under `BSP(ε)`, the empirical means at the
batch ends tend to the means. -/
lemma ae_tendsto_empMean (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∀ᵐ τ ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ)),
      Tendsto (fun ℓ b ↦ empMean IT.action IT.feedback b (g.t ℓ) τ) atTop (𝓝 (meanVec θ)) := by
  filter_upwards [ae_all_iff.2 fun k : ℕ ↦ ae_eventually_accurate hΘ e hε g hx hg θ hθ
    (Nat.one_div_pos_of_nat (α := ℝ) (n := k))] with τ hτ
  refine tendsto_pi_nhds.2 fun b ↦ Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  exact (hτ k).mono fun ℓ hℓ ↦ (hℓ.1 b).trans_lt hk

lemma tendsto_radius {K : ℕ} (g : Grid K) : Tendsto (BSP.radius g) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp g.tendsto_logEnd_atTop

end BSP

/-- **A run on the irregular instance** [INC-P012, the example after Corollary `cor:linear`]: if the
rewards are binary, the leader is the arm `1` at every large batch end and the empirical means tend
to `(1/2, 2/5)`, with `|m̂_1 - 1/2| ≤ ρ_ℓ/2`, then `η̂_{ℓ,2} → 1 / kl(2/5, 1/2)`, the leader is
certified at every large batch end, and `N_2(t_ℓ) ≥ log t_ℓ / (4 kl(2/5, 1/2))` for large `ℓ`. -/
lemma eventually_isCertified_irregular {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → Bool}
    {Y : ℕ → Ω → ℝ} {ω : Ω} {q : unitInterval} (hq : (q : ℝ) = 2 / 5)
    {φ : Bool → EuclideanSpace ℝ (Fin 2)}
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) {Θ : Set (Kernel Bool ℝ)} (hΘ : Θ = linearClass φ D)
    {e : Fin (Fintype.card Bool) ≃ Bool} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {g : Grid (Fintype.card Bool)} {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω))
    (hbin : ∀ n, Y n ω = 0 ∨ Y n ω = 1)
    (hlead : ∀ᶠ ℓ in atTop, BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) = true)
    (hmean : Tendsto (fun ℓ b ↦ empMean A Y b (g.t ℓ) ω) atTop
      (𝓝 fun b ↦ if b then 1 / 2 else 2 / 5))
    (hrad : ∀ᶠ ℓ in atTop, |empMean A Y true (g.t ℓ) ω - 1 / 2| ≤ 1 / 2 * BSP.radius g ℓ) :
    Tendsto (fun ℓ ↦ BSP.batchAllocation Θ e ε g ℓ (history O A Y (g.t ℓ) ω) false) atTop
      (𝓝 (1 / (klBer (2 / 5) (1 / 2)).toReal)) ∧
    (∀ᶠ ℓ in atTop, BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω)) ∧
    ∀ᶠ ℓ in atTop, 1 / (klBer (2 / 5) (1 / 2)).toReal / 4 * g.logEnd ℓ ≤
      pullCount A false (g.t ℓ) ω := by
  obtain ⟨hε0, hε1⟩ := id hε
  have hsub : Θ ⊆ bernoulliClass Bool := hΘ ▸ linearClass_subset φ D
  have hbest : bestArm (twoArmInstance q) = true := bestArm_of_lt_half (by rw [hq]; norm_num)
  have hm := meanVec_irregular hq
  have hk0 := toReal_klBer_irregular_pos
  have hρ := BSP.tendsto_radius g
  have hρ0 : ∀ᶠ ℓ in atTop, 0 < BSP.radius g ℓ :=
    (eventually_ge_atTop 1).mono fun ℓ hℓ ↦ Real.rpow_pos_of_pos (g.logEnd_pos hℓ) _
  set κ := 1 / (klBer (2 / 5) (1 / 2)).toReal with hκ
  have hκ0 : 0 < κ := one_div_pos.2 hk0
  -- the allocation
  have hall : Tendsto (fun ℓ ↦ BSP.batchAllocation Θ e ε g ℓ (history O A Y (g.t ℓ) ω) false) atTop
      (𝓝 κ) := by
    refine (tendsto_allocation_irregular hφ hD hΘ
      (exponent_pos (α := Bool) hε0) hmean hρ hρ0 hrad).congr' ?_
    filter_upwards [hlead] with ℓ hℓ
    rw [BSP.batchAllocation, hℓ, show HY.pseudoMean 0 (history O A Y (g.t ℓ) ω) (g.t ℓ) =
      fun b ↦ empMean A Y b (g.t ℓ) ω from funext fun b ↦ BSP.pseudoMean_zero_history _ b]
  have hs1 := tendsto_add_atTop_nat 1
  obtain ⟨-, ℓ₀, hℓ₀, hG⟩ := bsp_grid_ranks hε g hx hg rfl
  -- the constraints of the weights `(0, κ)`
  have hkl : ∀ᶠ ℓ in atTop, 1 - ε / 20 <
      κ * (klBer (empMean A Y false (g.t ℓ) ω) (1 / 2 - 3 / 2 * BSP.radius g ℓ)).toReal := by
    have h1 := (hρ.const_mul (3 / 2)).const_sub (1 / 2)
    rw [mul_zero, sub_zero] at h1
    have h2 := (tendsto_klBer_irregular
      (by simpa using tendsto_pi_nhds.1 hmean false) h1).const_mul κ
    rw [hκ, one_div_mul_cancel hk0.ne'] at h2
    exact h2.eventually_const_lt (by linarith)
  have hacc : ∀ᶠ ℓ in atTop, ∀ b,
      |empMean A Y b (g.t ℓ) ω - meanVec (twoArmInstance q) b| ≤ 1 / 50 := by
    refine eventually_all.2 fun b ↦ ?_
    rw [hm]
    exact ((Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hmean b)) (1 / 50) (by norm_num)).mono
      fun ℓ hℓ ↦ hℓ.le
  have hcert : ∀ᶠ ℓ in atTop, BSP.IsCertified Θ e ε g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) := by
    filter_upwards [eventually_ge_atTop ℓ₀, hlead, hs1.eventually hlead, hs1.eventually hacc,
      hs1.eventually hrad, hs1.eventually hkl,
      hs1.eventually (hρ.eventually_le_const (show (0 : ℝ) < 1 / 50 by norm_num)),
      hall.eventually_const_lt (show (1 - ε / 20) * κ < κ by nlinarith),
      hs1.eventually (g.eventually_mul_logEnd_le_netSize hg one_lt_two
        (show 0 ≤ (1 + 3 * ε / 4) * (4 * x ^ 2) * κ by positivity)),
      hs1.eventually (g.eventually_mul_logEnd_le_netSize hg one_lt_two
        (show 0 ≤ 800 * ((1 + ε / 4) * (4 * x ^ 2)) by positivity))]
      with ℓ hℓ hl hl' hA hrad hkl hR1 hall hR2 hR3
    obtain ⟨-, -, hG3, -⟩ := hG ℓ hℓ
    obtain ⟨hG1, -, -, -, hG5, -, hG7, -⟩ := hG (ℓ + 1) (by omega)
    rw [Nat.add_sub_cancel] at hG1 hG7
    have hL0 : 0 ≤ g.logEnd (ℓ + 1) := g.logEnd_nonneg _
    have hratio : g.ratio ℓ ^ 2 ≤ 4 * x ^ 2 := by
      calc g.ratio ℓ ^ 2 ≤ (2 * x) ^ 2 :=
            pow_le_pow_left₀ (zero_le_one.trans (g.one_le_ratio _)) hG3.2 2
        _ = _ := by ring
    refine BSP.isCertified_of_accurate (θ := twoArmInstance q) (η := fun b ↦ if b then 0 else κ)
      (δ₀ := 1 / 50) (Δ := 1 / 10) hsub hε hrun hbin (by omega) hG1 hG5.1 hG7
      (fun b ↦ by split_ifs <;> positivity) (by norm_num) (fun b hb ↦ ?_) (by norm_num)
      (fun b ↦ ?_) (fun l hlΛ ↦ ?_) (fun b hb ↦ ?_) hR1 (fun b ↦ ?_) ?_ (hl.trans hbest.symm)
      (hl'.trans hbest.symm) hA
    · rw [hbest] at hb ⊢
      rw [hm, Bool.eq_false_of_not_eq_true hb]
      norm_num
    · rw [hm]
      cases b <;> norm_num
    · -- a localised alternative has `m_2 > m_1 ≥ 1/2 - 3ρ/2`
      rw [hbest] at hlΛ ⊢
      have h2 := (abs_le.1 (hA false)).2
      simp only [hm, Bool.false_eq_true, ite_false] at h2
      have h := klBer_le_of_mem_localAlternatives_irregular hφ hD hΘ hrad (by linarith) hlΛ
      rw [show (univ.erase true : Finset Bool) = {false} by decide, sum_singleton]
      simp only [Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_toReal (LMLExplore.klBer_ne_top (meanVec_mem_Ioo (hsub hlΛ.1) false)),
        ← ENNReal.ofReal_mul hκ0.le]
      exact ENNReal.ofReal_le_ofReal (hkl.le.trans (mul_le_mul_of_nonneg_left h hκ0.le))
    · rw [hbest] at hb
      rw [Bool.eq_false_of_not_eq_true hb]
      exact hall.le
    · refine le_trans ?_ hR2
      change _ * g.logEnd (ℓ + 1) ≤ _
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        gcongr
      · simp only [ite_true, mul_zero, zero_mul]
        positivity
    · have h4 : BSP.threshold ε g (ℓ + 1) ≤ (1 + ε / 4) * (4 * x ^ 2) * g.logEnd (ℓ + 1) := by
        rw [BSP.threshold, Nat.add_sub_cancel]
        change _ * g.logEnd (ℓ + 1) ≤ _
        gcongr
      linarith
  have hcert' : ∀ᶠ ℓ in atTop, BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) := by
    rw [← map_add_atTop_eq_nat 1]
    exact hcert
  refine ⟨hall, hcert', ?_⟩
  -- the pulls of the arm `2` in a batch with a certified leader
  have hcount : ∀ᶠ ℓ in atTop, κ / 4 * g.logEnd (ℓ + 1) ≤ pullCount A false (g.t (ℓ + 1)) ω := by
    filter_upwards [eventually_ge_atTop ℓ₀, hlead, hcert',
      hall.eventually_const_lt (half_lt_self hκ0), hs1.eventually
        (g.eventually_mul_logEnd_le_netSize hg one_lt_two (show 0 ≤ κ / 4 by positivity))]
      with ℓ hℓ hl hC hall hU
    obtain ⟨hG1, -, -, -, hG5, -⟩ := hG (ℓ + 1) (by omega)
    rw [Nat.add_sub_cancel] at hG1
    have hL0 : 0 ≤ g.logEnd (ℓ + 1) := g.logEnd_nonneg _
    refine (BSP.le_target_of_isCertified hC hU (Or.inr ?_)).trans (Nat.cast_le.2
      (((bsp_batch_bounds hsub e hε g O A Y ω hrun (by omega) rfl).2 hG1).2.2 hC false
        (by simpa using hl)))
    have h1 : 1 / 2 * g.logEnd (ℓ + 1) ≤ Real.log (⌈(g.t (ℓ + 1) : ℝ) / 2⌉₊ : ℕ) := by
      refine le_trans ?_ (hG5.1.trans (BSP.log_half_le g (by omega)))
      change _ ≤ _ * g.logEnd (ℓ + 1)
      gcongr
      linarith
    have h2 : 1 ≤ (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (g.one_le_ratio ℓ))
    have h3 := (half_pos hκ0).le.trans hall.le
    calc κ / 4 * g.logEnd (ℓ + 1) = 1 * (κ / 2) * (1 / 2 * g.logEnd (ℓ + 1)) := by ring
      _ ≤ _ := by gcongr
  rw [← map_add_atTop_eq_nat 1]
  exact hcount

/-- [INC-P012, Corollary `cor:linear`, the example in the text after it, the learner] On the class
`Θ_lin` of the canonical features on the open triangle with vertices `(0.5, 0.5)`, `(0.3, 0.48)`,
`(0.8, 0.1)`, at `θ = (Ber(0.5), Ber(0.4))`, for every `ε ∈ (0, 1)` and every grid with ratio limit
`x ∈ (1, ∞)`: under `BSP(ε)`, almost surely the leader is the arm `1` and is certified at every
large batch end, and `η̂_{ℓ,2} → 1 / kl(0.4, 0.5)`; and the upper bound
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ) = 0` is false. -/
theorem linear_irregular_bsp {q : unitInterval}
    (hq : (q : ℝ) = 2 / 5) {φ : Bool → EuclideanSpace ℝ (Fin 2)}
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]}))
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    (∀ᵐ τ ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
        (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q))),
      (∀ᶠ ℓ : ℕ in Filter.atTop,
        Incognita.BatchedBandits.BSP.leader e g ℓ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
              (g.t ℓ) τ) = true ∧
          Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
              (g.t ℓ) τ)) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ Incognita.BatchedBandits.BSP.batchAllocation Θ e ε g ℓ
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback (g.t ℓ) τ)
          false)
        Filter.atTop (nhds (1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal))) ∧
    ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal
        ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  have hsub : Θ ⊆ bernoulliClass Bool := hΘ ▸ linearClass_subset φ D
  obtain ⟨-, ⟨hθ, hbest, -, hC, -⟩, -⟩ := linear_irregular_allocation hq hφ hD hΘ
  have hm := meanVec_irregular hq
  set P := trajMeasure (bsp Θ e ε g) (Environment.bandit (twoArmInstance q))
  set H := fun ℓ ↦ history (IT.obs (𝓐 := Bool) (𝓨 := ℝ)) IT.action IT.feedback (g.t ℓ)
  have hrun : ∀ᵐ τ ∂P, (∀ᶠ ℓ in atTop, BSP.leader e g ℓ (H ℓ τ) = true) ∧
      Tendsto (fun ℓ ↦ BSP.batchAllocation Θ e ε g ℓ (H ℓ τ) false) atTop
        (𝓝 (1 / (klBer (2 / 5) (1 / 2)).toReal)) ∧
      (∀ᶠ ℓ in atTop, BSP.IsCertified Θ e ε g ℓ (H ℓ τ)) ∧
      ∀ᶠ ℓ in atTop, 1 / (klBer (2 / 5) (1 / 2)).toReal / 4 * g.logEnd ℓ ≤
        pullCount IT.action false (g.t ℓ) τ := by
    filter_upwards [BSP.ae_run Θ e ε g (twoArmInstance q),
      BSP.ae_feedback_eq_zero_or_eq_one (bsp Θ e ε g) (hsub hθ),
      BSP.ae_eventually_leader_eq hsub e hε g hx hg _ hθ,
      BSP.ae_tendsto_empMean hsub e hε g hx hg _ hθ,
      BSP.ae_eventually_accurate hsub e hε g hx hg _ hθ one_pos] with τ h1 h2 h3 h4 h5
    rw [hbest] at h3
    refine ⟨h3, eventually_isCertified_irregular hq hφ hD hΘ hε hx hg h1 h2 h3 (hm ▸ h4)
      (h5.mono fun ℓ hℓ ↦ ?_)⟩
    simpa only [hbest, hm, ite_true] using hℓ.2
  refine ⟨hrun.mono fun τ h ↦ ⟨h.1.and h.2.2.1, h.2.1⟩, ?_⟩
  rw [hC, mul_zero]
  set κ := 1 / (klBer (2 / 5) (1 / 2)).toReal / 4
  have hκ : 0 < κ := div_pos (one_div_pos.2 toReal_klBer_irregular_pos) (by norm_num)
  -- Fatou's lemma for `N_2(t_ℓ) / (10 log t_ℓ)`
  set f : ℕ → (ℕ → Round Unit Bool ℝ) → ℝ := fun ℓ τ ↦
    1 / 10 * (pullCount IT.action false (g.t ℓ) τ : ℝ) / g.logEnd ℓ
  have hint (ℓ : ℕ) : Integrable (f ℓ) P :=
    ((integrable_pullCount (fun n ↦ IT.measurable_action n) false _).const_mul _).div_const _
  have hf0 (ℓ : ℕ) (τ) : 0 ≤ f ℓ τ :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (g.logEnd_nonneg ℓ)
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 10 * κ) := ENNReal.ofReal_pos.2 (by positivity)
    _ = ∫⁻ _, ENNReal.ofReal (1 / 10 * κ) ∂P := by simp
    _ ≤ ∫⁻ τ, liminf (fun ℓ ↦ ENNReal.ofReal (f ℓ τ)) atTop ∂P := by
        refine lintegral_mono_ae (hrun.mono fun τ h ↦ le_liminf_of_le (by isBoundedDefault) ?_)
        filter_upwards [h.2.2.2, eventually_ge_atTop 1] with ℓ hℓ hℓ1
        refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (g.logEnd_pos hℓ1)).2 ?_)
        linarith
    _ ≤ liminf (fun ℓ ↦ ∫⁻ τ, ENNReal.ofReal (f ℓ τ) ∂P) atTop :=
        lintegral_liminf_le' fun ℓ ↦ (hint ℓ).aemeasurable.ennreal_ofReal
    _ ≤ limsup (fun ℓ ↦ ∫⁻ τ, ENNReal.ofReal (f ℓ τ) ∂P) atTop := liminf_le_limsup
    _ = _ := by
        congr 1
        funext ℓ
        rw [← ofReal_integral_eq_lintegral_ofReal (hint ℓ) (ae_of_all _ (hf0 ℓ)), integral_div,
          integral_const_mul, Fintype.sum_bool, gap_twoArmInstance, gap_twoArmInstance, hq]
        norm_num [Grid.logEnd]

end Incognita.P012
