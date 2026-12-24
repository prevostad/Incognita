/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Sums
public import Incognita.P012.BSP.Allocation
public import Incognita.P012.BSP.Batch
public import Incognita.P012.BSP.GridRanks
public import Incognita.P012.BSP.Hoeffding
public import Incognita.P012.BSP.MultiKL

/-! # P012, `lem:bsp-leader`: the batches of BSP with a wrong leader are summable

`bsp_wrong_leader_summable`: `∑_{j ≥ 1} B_{j+1} P_θ(ĉ_j ≠ a⋆(θ)) < ∞` under `BSP(ε)`
[INC-P012, Lemma `lem:bsp-leader`].

* `Grid.summable_rpow_mul_exp_neg`: on a grid with ratio limit `x > 1`,
  `∑_j L_j^β e^{-c L_j^p} < ∞`, `L_j = log t_j`. Both series of the lemma, and those of
  Lemma `lem:bsp-good`, are bounded by series of this form.
* `BSP.wrong_leader_cases`: the deterministic step. A wrong leader at `t_{ℓ+1}` needs an inaccurate
  mean of a well-sampled arm, or a wrong certified leader at `t_ℓ`.
* `BSP.threshold_le_sum_of_isCertified`: a wrong certified leader needs a large statistic
  `∑_b N_b(t_ℓ) kl(m̂_b(t_ℓ), m_b)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

/-- On a grid with ratio limit `x > 1`, `L_j = log t_j` grows geometrically, so
`∑_j L_j^β e^{-c L_j^p} < ∞` for all `c, p > 0` and every `β`: the terms are at most `1 / L_j` for
large `j`. -/
lemma Grid.summable_rpow_mul_exp_neg {K : ℕ} (g : Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (β : ℝ) :
    Summable fun j ↦ g.logEnd j ^ β * Real.exp (-(c * g.logEnd j ^ p)) := by
  have hinv : Summable fun j ↦ (g.logEnd j)⁻¹ := by
    refine summable_of_ratio_test_tendsto_lt_one (inv_lt_one_of_one_lt₀ hx)
      ((eventually_ge_atTop 1).mono fun j hj ↦ inv_ne_zero (g.logEnd_pos hj).ne')
      (((hg.comp (tendsto_add_atTop_nat 1)).inv₀ (by linarith)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have h0 := g.logEnd_pos hj
    have h1 := g.logEnd_pos (hj.trans j.le_succ)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h1.le), Real.norm_of_nonneg (inv_nonneg.mpr h0.le),
      g.logEnd_succ_eq hj]
    simp only [Function.comp_apply]
    field_simp
  refine Summable.of_norm_bounded_eventually_nat hinv ?_
  filter_upwards [g.tendsto_logEnd_atTop.eventually
    (eventually_rpow_mul_exp_neg_le (A := β) (b := 0) hc hp),
    g.tendsto_logEnd_atTop.eventually_ge_atTop 1] with j hj hj1
  have h0 : 0 < g.logEnd j := by linarith
  rw [Real.rpow_zero, div_one] at hj
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
  exact hj.trans (Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num))

namespace BSP

section Run

variable {α Ω : Type*} [DecidableEq α] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- Along a run, the empirical mean read by BSP is LML's `empMean`. -/
lemma pseudoMean_zero_history (t : ℕ) (b : α) :
    HY.pseudoMean 0 (history O A Y t ω) t b = empMean A Y b t ω := by
  rw [HY.pseudoMean, HY.sum_ind_mul_feedback_history le_rfl, HY.count_history le_rfl, add_zero,
    empMean, sumRewards]

variable [Fintype α] [MeasurableSpace α] {Θ : Set (Kernel α ℝ)} {ε : ℝ}

/-- [INC-P012, proof of Lemma `lem:bsp-leader`, Step 2] If the leader at `t_ℓ` is certified and is
not the optimal arm of `θ ∈ Θ`, then `∑_b N_b(t_ℓ) kl(m̂_b(t_ℓ), m_b(θ)) ≥ h_ℓ`: `θ` is in the
infimum defining `Z_ℓ`. -/
lemma threshold_le_sum_of_isCertified [Nonempty α] {K : ℕ} {e : Fin K ≃ α} {g : Grid K}
    {θ : Kernel α ℝ} (hθ : θ ∈ Θ) {ℓ : ℕ}
    (hC : BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω))
    (hne : BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) ≠ bestArm θ) :
    ENNReal.ofReal (BSP.threshold ε g ℓ) ≤ ∑ b, (pullCount A b (g.t ℓ) ω : ℝ≥0∞) *
      LMLExplore.klBer (empMean A Y b (g.t ℓ) ω) (meanVec θ b) := by
  have h := hC.threshold_le
  rw [BSP.testStat, ite_eq_left hC.isBinary] at h
  refine (h.trans (iInf₂_le θ ⟨hθ, hne.symm⟩)).trans_eq (sum_congr rfl fun b _ ↦ ?_)
  rw [HY.count_history le_rfl, pseudoMean_zero_history]

/-- [INC-P012, proof of Lemma `lem:bsp-leader`, Steps 1 and 2] If batch `ℓ + 1` is long and the
leader at `t_{ℓ+1}` is not `a`, then either a well-sampled arm has an empirical mean at distance at
least `Δ/2` of its mean, `Δ` a lower bound of the gaps, or the leader at `t_ℓ` was not `a` and was
certified. -/
lemma wrong_leader_cases [Nontrivial α] [MeasurableSingletonClass α] (hΘ : Θ ⊆ bernoulliClass α)
    {e : Fin (Fintype.card α) ≃ α} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {g : Grid (Fintype.card α)}
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ) {a : α} {m : α → ℝ} {Δ : ℝ} (hΔ : ∀ b, b ≠ a → Δ ≤ m a - m b)
    (hne : BSP.leader e g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) ≠ a) :
    (∃ b, g.netSize 2 (ℓ + 1) ≤ 2 * pullCount A b (g.t (ℓ + 1)) ω ∧
      Δ / 2 ≤ |empMean A Y b (g.t (ℓ + 1)) ω - m b|) ∨
    (BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) ≠ a ∧
      BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω)) := by
  obtain ⟨⟨-, -, h2⟩, h3, -⟩ := (bsp_batch_bounds hΘ e hε g O A Y ω hrun hℓ rfl).2 hlong
  by_cases ha : HY.IsWellSampled (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1))
      (g.netSize 2 (ℓ + 1)) a
  · left
    obtain ⟨hL, hmax, -⟩ := BSP.leader_of_exists e g (ℓ + 1) _ ⟨a, ha⟩
    have h := hmax a ha
    have hgap := hΔ _ hne
    rw [pseudoMean_zero_history, pseudoMean_zero_history] at h
    rw [HY.isWellSampled_history_iff_le_pullCount le_rfl] at ha hL
    by_contra! hcon
    have h4 := abs_lt.mp (hcon _ ha)
    have h5 := abs_lt.mp (hcon _ hL)
    linarith [h4.1, h5.2]
  · right
    refine ⟨fun h ↦ ha (h ▸ h2), ?_⟩
    by_contra hC
    exact ha (h3 hC a).2

/-- Along almost every run of `BSP(ε)`, the actions follow the rule of BSP. -/
lemma ae_run [Nonempty α] [MeasurableSingletonClass α] {K : ℕ} (Θ : Set (Kernel α ℝ))
    (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (θ : Kernel α ℝ) [IsMarkovKernel θ] :
    ∀ᵐ τ ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ)), ∀ n,
      IT.action n τ = BSP.next Θ e ε g n (history IT.obs IT.action IT.feedback n τ) :=
  (IT.isAlgEnvSeq_trajMeasure (bsp Θ e ε g) _).action_ae_all_eq_deterministic

end Run

end BSP

/-- [INC-P012, Lemma `lem:bsp-leader`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio
limit `x`, and `θ ∈ Θ`. Under `BSP(ε)`, `∑_{j ≥ 1} B_{j+1} P_θ(ĉ_j ≠ a⋆(θ)) < ∞`.

With `L = log t_{j+1}`, the term is at most
`K (2 + 4/Δ²) e^{L - Δ² L² / (64 x⁴)} + (160 K/ε)^K (L / log(1 + ε/40) + 2)^K e^{-ε L / 16}`. -/
theorem bsp_wrong_leader_summable {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) *
      (Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
          (Learning.Environment.bandit θ)).real
        {τ | Incognita.BatchedBandits.BSP.leader e g (j + 1)
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
                (g.t (j + 1)) τ) ≠
            Bandits.bestArm θ} := by
  obtain ⟨hε0, hε1⟩ := id hε
  set P := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  set a := bestArm θ
  set m := meanVec θ
  have hlt (b : α) (hb : b ≠ a) : m b < m a := meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  set Δ := ⨅ b : {b // b ≠ a}, (m a - m b)
  have hΔ : 0 < Δ := iInf_sub_pos hlt
  obtain ⟨-, ℓ₀, hℓ₀, hG⟩ := bsp_grid_ranks hε g hx hg rfl
  set lam := Real.log (1 + ε / 40)
  have hlam : 0 < lam := Real.log_pos (by linarith)
  set c₁ := Δ ^ 2 / (64 * x ^ 4)
  have hc₁ : 0 < c₁ := by positivity
  set C₁ := Fintype.card α * (2 + 1 / (Δ / 2) ^ 2)
  set C₂ := (4 * Fintype.card α / (ε / 40)) ^ Fintype.card α * (1 / lam + 2) ^ Fintype.card α
  have hC₂ : 0 ≤ C₂ := by positivity
  have hS1 := (summable_nat_add_iff 2).mpr
    (Grid.summable_rpow_mul_exp_neg g hx hg one_pos one_pos 0)
  have hS2 := (summable_nat_add_iff 2).mpr
    (Grid.summable_rpow_mul_exp_neg g hx hg (show 0 < ε / 16 by positivity) one_pos
      (Fintype.card α))
  refine Summable.of_norm_bounded_eventually_nat ((hS1.mul_left C₁).add (hS2.mul_left C₂)) ?_
  have hlog := (tendsto_add_atTop_iff_nat 2).mpr g.tendsto_logEnd_atTop
  filter_upwards [eventually_ge_atTop ℓ₀, hlog.eventually_ge_atTop (max 1 (2 / c₁))] with ℓ hℓ hL
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨hG1, -, hG3, -⟩ := hG (ℓ + 1) (by omega)
  obtain ⟨-, -, hG3', -⟩ := hG (ℓ + 2) (by omega)
  obtain ⟨-, -, -, hG4, -⟩ := hG (ℓ + 1) (by omega)
  rw [Nat.add_sub_cancel] at hG1 hG4
  set L := g.logEnd (ℓ + 2) with hL_def
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 ≤ L * c₁ := (div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hL)
  have hexp : (g.t (ℓ + 2) : ℝ) = Real.exp L := (g.exp_logEnd (by omega)).symm
  have hl0 := g.logEnd_pos hℓ1
  have hLl : L ≤ 4 * x ^ 2 * g.logEnd ℓ := by
    rw [hL_def, g.logEnd_succ_eq (by omega), g.logEnd_succ_eq hℓ1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl0.le
    have h0 := g.one_le_ratio (ℓ + 1)
    calc g.ratio (ℓ + 2) * g.ratio (ℓ + 1) ≤ 2 * x * (2 * x) := by
          gcongr
          exacts [hG3'.2, hG3.2]
      _ = 4 * x ^ 2 := by ring
  have hB : 0 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1) := sub_nonneg.mpr (g.t_le_t (by omega))
  rw [Real.norm_of_nonneg (mul_nonneg hB measureReal_nonneg)]
  -- the two events
  set n₀ := g.logEnd ℓ ^ 2 / 2 with hn₀
  set δ := (1 + ε / 8) * L
  set E₁ : α → Set _ := fun b ↦ {τ | n₀ ≤ (pullCount IT.action b (g.t (ℓ + 1)) τ : ℝ) ∧
    Δ / 2 ≤ |empMean IT.action IT.feedback b (g.t (ℓ + 1)) τ - m b|}
  set E₂ := {τ | ENNReal.ofReal δ ≤ ∑ b, (pullCount IT.action b (g.t ℓ) τ : ℝ≥0∞) *
    LMLExplore.klBer (empMean IT.action IT.feedback b (g.t ℓ) τ) (m b)}
  have hsub : P.real {τ | BSP.leader e g (ℓ + 1)
      (history IT.obs IT.action IT.feedback (g.t (ℓ + 1)) τ) ≠ a} ≤ ∑ b, P.real (E₁ b) +
        P.real E₂ := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top P ((⋃ b, E₁ b) ∪ E₂))
      (measure_mono_ae ?_)) ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_iUnion_fintype_le _) _))
    filter_upwards [BSP.ae_run Θ e ε g θ] with τ hrun hne
    rcases BSP.wrong_leader_cases hΘ hε hrun hℓ1 hG1 (fun b hb ↦ iInf_sub_le hb) hne with
      ⟨b, hb, hb'⟩ | ⟨h, hC⟩
    · refine Or.inl (Set.mem_iUnion.mpr ⟨b, ?_, hb'⟩)
      have h1 : g.logEnd ℓ ^ 2 ≤ g.netSize 2 (ℓ + 1) := by
        rw [g.netSize_succ 2 hℓ1, ← Real.rpow_two]
        exact Nat.le_ceil _
      have h2 : (g.netSize 2 (ℓ + 1) : ℝ) ≤ 2 * pullCount IT.action b (g.t (ℓ + 1)) τ := by
        exact_mod_cast hb
      rw [hn₀]
      linarith
    · exact Or.inr ((ENNReal.ofReal_le_ofReal hG4).trans
        (BSP.threshold_le_sum_of_isCertified hθ hC h))
  -- the inaccurate means
  have hP1 : (g.t (ℓ + 2) : ℝ) * ∑ b, P.real (E₁ b) ≤
      C₁ * (L ^ (0 : ℝ) * Real.exp (-(1 * L ^ (1 : ℝ)))) := by
    have h1 (b : α) : P.real (E₁ b) ≤ (2 + 1 / (Δ / 2) ^ 2) * Real.exp (-(c₁ * L ^ 2)) := by
      refine (empMean_deviation _ θ (hΘ hθ) b (by have := g.two_le_t (ℓ := ℓ + 1) (by omega); omega)
        (by positivity) (half_pos hΔ)).trans ?_
      gcongr
      have h2 : L ^ 2 ≤ (4 * x ^ 2 * g.logEnd ℓ) ^ 2 := by gcongr
      have h3 : c₁ * L ^ 2 ≤ c₁ * (4 * x ^ 2 * g.logEnd ℓ) ^ 2 := by gcongr
      have h4 : c₁ * (4 * x ^ 2 * g.logEnd ℓ) ^ 2 = Δ ^ 2 / 4 * g.logEnd ℓ ^ 2 := by
        simp only [c₁]
        field_simp
        ring
      rw [hn₀]
      linarith
    calc (g.t (ℓ + 2) : ℝ) * ∑ b, P.real (E₁ b)
        ≤ Real.exp L * ∑ _b : α, (2 + 1 / (Δ / 2) ^ 2) * Real.exp (-(c₁ * L ^ 2)) := by
          rw [hexp]
          gcongr with b
          exact h1 b
      _ = C₁ * Real.exp (L - c₁ * L ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ _ := by
          rw [Real.rpow_zero, Real.rpow_one, one_mul, one_mul]
          gcongr
          nlinarith
  -- the wrong certified leader
  have hP2 : (g.t (ℓ + 2) : ℝ) * P.real E₂ ≤
      C₂ * (L ^ (Fintype.card α : ℝ) * Real.exp (-(ε / 16 * L ^ (1 : ℝ)))) := by
    have h1 := multi_arm_klBer_tail (bsp Θ e ε g) θ (hΘ hθ) (g.two_le_t hℓ1) (δ := δ)
      (c := ε / 40) (by positivity) ⟨by positivity, by linarith⟩
    have h2 : Real.log (g.t ℓ) / lam + 2 ≤ (1 / lam + 2) * L := by
      have h3 : Real.log (g.t ℓ) ≤ L := g.logEnd_monotone (by omega)
      have h4 : Real.log (g.t ℓ) / lam ≤ L / lam := by gcongr
      calc _ ≤ L / lam + 2 * L := by linarith
        _ = _ := by ring
    have h2' : 0 ≤ Real.log (g.t ℓ) / lam + 2 :=
      add_nonneg (div_nonneg hl0.le hlam.le) zero_le_two
    have h5 : L + -((1 - ε / 40) / (1 + ε / 40) * δ) ≤ -(ε / 16 * L) := by
      have h6 : 1 + ε / 16 ≤ (1 - ε / 40) / (1 + ε / 40) * (1 + ε / 8) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have h7 := mul_le_mul_of_nonneg_right h6 (zero_le_one.trans hL1)
      simp only [δ]
      linarith
    calc (g.t (ℓ + 2) : ℝ) * P.real E₂
        ≤ Real.exp L * ((4 * Fintype.card α / (ε / 40)) ^ Fintype.card α *
            ((1 / lam + 2) * L) ^ Fintype.card α *
            Real.exp (-((1 - ε / 40) / (1 + ε / 40) * δ))) := by
          rw [hexp]
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = C₂ * (L ^ Fintype.card α * Real.exp (L + -((1 - ε / 40) / (1 + ε / 40) * δ))) := by
          rw [Real.exp_add, mul_pow]
          ring
      _ ≤ _ := by
          rw [Real.rpow_natCast, Real.rpow_one]
          gcongr
  calc _ ≤ (g.t (ℓ + 2) : ℝ) * (∑ b, P.real (E₁ b) + P.real E₂) := by
        refine mul_le_mul ?_ hsub measureReal_nonneg (Nat.cast_nonneg _)
        linarith [g.t_pos (ℓ := ℓ + 1) (by omega)]
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add hP1 hP2

end Incognita.P012
