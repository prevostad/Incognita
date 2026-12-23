/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.Continuity
public import Incognita.P012.BSP.Leader

/-! # P012, `lem:bsp-good`: the deterministic steps

Steps 1 to 4 of the proof of [INC-P012, Lemma `lem:bsp-good`]: along a run of `BSP(ε)`, if the
leader is `a = a⋆(θ)` at two consecutive batch ends and the empirical means are accurate at both,
the second batch end is good.

* `exists_accuracy`: the accuracy `δ₀` of the setting, with the conditions (P1) and (P2).
* `BSP.ofReal_le_sum_klBer`: Pinsker's inequality at one arm bounds the statistic from below.
* `BSP.le_target_of_isCertified`, `BSP.half_rpow_le_pullCount`: the targets of a certified batch,
  and the sample sizes `N_b(t_{ℓ+1}) ≥ (log t_{ℓ+1})^{3/4} / 2` of Step 5.
* `BSP.isGood_of_accurate`: Steps 1 to 4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  {Θ : Set (Kernel α ℝ)} {ε : ℝ}

/-- [INC-P012, proof of Lemma `lem:bsp-good`, the setting] At a regular instance `θ` with means `m`
and `η⋆ = η_σ(m, a, 0)`, there is `δ₀ > 0`, smaller than `Δ/4`, than the means and than their
distances to `1`, such that for `ϑ ∈ (0, 1)^α` with `max_b |ϑ_b - m_b| ≤ δ₀` and `ρ ∈ [0, δ₀]`:
(P1) `∑_{b ≠ a} η⋆_b kl(ϑ_b, m_b(λ)) ≥ 1 - ε/20` for every `λ ∈ Λ_ρ(ϑ, a)`; (P2) if
`|ϑ_a - m_a| ≤ ρ/2`, then `(1 - ε/20) η⋆_b ≤ η_{σ,b}(ϑ, a, ρ) ≤ η⋆_b + δ₁` for `b ≠ a`. -/
lemma exists_accuracy [Nontrivial α] [MeasurableSingletonClass α] (hΘ : Θ ⊆ bernoulliClass α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {θ : Kernel α ℝ} (hθ : θ ∈ Θ) (hr : IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0)
    {δ₁ : ℝ}
    (hδ : (confusing Θ θ).Nonempty →
      0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : confusing Θ θ = ∅ → δ₁ = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      δ₀ < (⨅ b : {b // b ≠ bestArm θ}, (meanVec θ (bestArm θ) - meanVec θ b)) / 4 ∧
      (∀ b, δ₀ < meanVec θ b ∧ δ₀ < 1 - meanVec θ b) ∧
      ∀ v : α → ℝ, (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - meanVec θ b| ≤ δ₀) →
        ∀ ρ ∈ Set.Icc 0 δ₀,
          (∀ l ∈ BSP.localAlternatives Θ v (bestArm θ) ρ, ENNReal.ofReal (1 - ε / 20) ≤
            ∑ b ∈ univ.erase (bestArm θ),
              ENNReal.ofReal (η b) * LMLExplore.klBer (v b) (meanVec l b)) ∧
          (|v (bestArm θ) - meanVec θ (bestArm θ)| ≤ 1 / 2 * ρ → ∀ b, b ≠ bestArm θ →
            (1 - ε / 20) * η b ≤
                BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ∧
              BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ≤
                η b + δ₁) := by
  obtain ⟨⟨hΔ, hd⟩, hi, hii, hiii⟩ := bsp_allocation_continuity hΘ hε rfl hθ hr rfl rfl rfl hη rfl
  have hη0 (b : α) : 0 ≤ η b := hη ▸ BSP.allocation_nonneg _ _ _ _ _ b
  obtain ⟨δa, hδa, ha⟩ := hii (ε / 20) ⟨by linarith [hε.1], by linarith [hε.2]⟩
  -- (P2)
  obtain ⟨δb, hδb, hb⟩ : ∃ δb ∈ Set.Ioo 0 (min ((⨅ b : {b // b ≠ bestArm θ},
      (meanVec θ (bestArm θ) - meanVec θ b)) / 4) (min (⨅ b, meanVec θ b / 2)
        (⨅ b, (1 - meanVec θ b) / 2))), ∀ v : α → ℝ, (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ b, |v b - meanVec θ b| ≤ δb) → ∀ ρ ∈ Set.Icc 0 δb,
        |v (bestArm θ) - meanVec θ (bestArm θ)| ≤ 1 / 2 * ρ → ∀ b, b ≠ bestArm θ →
          (1 - ε / 20) * η b ≤
              BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ∧
            BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) v (bestArm θ) ρ b ≤ η b + δ₁ := by
    rcases (confusing Θ θ).eq_empty_or_nonempty with hΛ | hΛ
    · obtain ⟨δb, hδb, hb⟩ := hi hΛ
      have h0 : η = 0 := hη.trans
        (hb _ (fun b ↦ by simpa using hδb.1.le) 0 ⟨le_rfl, hδb.1.le⟩).2
      refine ⟨δb, hδb, fun v _ hv ρ hρ _ b _ ↦ ?_⟩
      rw [(hb v hv ρ hρ).2, h0, hδ' hΛ]
      simp
    · obtain ⟨δb, hδb, hb⟩ := hiii δ₁ (hδ hΛ).1
      refine ⟨δb, hδb, fun v hv01 hv ρ hρ hva b hba ↦ ?_⟩
      have h := abs_le.mp (hb v hv01 hv ρ hρ hva b hba)
      refine ⟨?_, by linarith [h.2]⟩
      rcases (hη0 b).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact BSP.allocation_nonneg _ _ _ _ _ b
      · linarith [h.1, (hδ hΛ).2 b hba h0]
  have hlt := lt_min_iff.mp ((min_le_left δa δb).trans_lt hδa.2)
  have hlt' := lt_min_iff.mp hlt.2
  refine ⟨min δa δb, lt_min hδa.1 hδb.1, hlt.1, fun b ↦ ⟨?_, ?_⟩, fun v hv01 hv ρ hρ ↦ ⟨?_, ?_⟩⟩
  · have h1 := hlt'.1.trans_le (ciInf_le (Set.finite_range fun b ↦ meanVec θ b / 2).bddBelow b)
    linarith [lt_min hδa.1 hδb.1]
  · have h1 := hlt'.2.trans_le
      (ciInf_le (Set.finite_range fun b ↦ (1 - meanVec θ b) / 2).bddBelow b)
    linarith [lt_min hδa.1 hδb.1]
  · exact le_iInf₂_iff.mp (ha v hv01 (fun b ↦ (hv b).trans (min_le_left _ _)) ρ
      ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩)
  · exact hb v hv01 (fun b ↦ (hv b).trans (min_le_right _ _)) ρ
      ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩

namespace BSP

omit [DecidableEq α] [MeasurableSpace α] in
/-- Pinsker's inequality at the arm `b` alone:
`∑_c N_c kl(v_c, u_c) ≥ N_b kl(v_b, u_b) ≥ 2 N_b (v_b - u_b)²`. -/
lemma ofReal_le_sum_klBer {v u : α → ℝ} (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ b, u b ∈ Set.Icc (0 : ℝ) 1) (N : α → ℕ) (b : α) {h : ℝ}
    (hh : h ≤ N b * (2 * (v b - u b) ^ 2)) :
    ENNReal.ofReal h ≤ ∑ b, (N b : ℝ≥0∞) * LMLExplore.klBer (v b) (u b) := by
  refine le_trans ?_ (single_le_sum (f := fun b ↦ (N b : ℝ≥0∞) * LMLExplore.klBer (v b) (u b))
    (fun _ _ ↦ zero_le) (mem_univ b))
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact LMLExplore.ofReal_two_mul_sq_le_klBer (hv b) (hu b)

omit [DecidableEq α] in
/-- [INC-P012, proof of Lemma `lem:bsp-good`, Step 2] If the gaps of `v` at `a` are at least `D` and
every count is at least `U`, then `∑_b N_b kl(v_b, m_b(λ)) ≥ (D²/2) U` for every instance `λ` with
another optimal arm than `a`. -/
lemma ofReal_le_sum_of_le_count [Nonempty α] [MeasurableSingletonClass α] {l : Kernel α ℝ}
    (hl : l ∈ bernoulliClass α) {a : α} (hla : bestArm l ≠ a) {v : α → ℝ}
    (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1) {D : ℝ} (hD : 0 ≤ D) (hgap : ∀ b, b ≠ a → D ≤ v a - v b)
    {N : α → ℕ} {U : ℕ} (hN : ∀ b, U ≤ N b) {h : ℝ} (hh : h ≤ D ^ 2 / 2 * U) :
    ENNReal.ofReal h ≤ ∑ b, (N b : ℝ≥0∞) * LMLExplore.klBer (v b) (meanVec l b) := by
  have hlt := meanVec_lt_bestArm_of_mem_bernoulliClass hl hla.symm
  have hu (b : α) := Set.Ioo_subset_Icc_self (meanVec_mem_Ioo hl b)
  obtain ⟨b, hb⟩ : ∃ b, D / 2 ≤ |v b - meanVec l b| := by
    by_contra! hcon
    linarith [(abs_lt.mp (hcon a)).2, (abs_lt.mp (hcon (bestArm l))).1, hgap _ hla]
  refine ofReal_le_sum_klBer hv hu N b (hh.trans ?_)
  have h1 : (D / 2) ^ 2 ≤ (v b - meanVec l b) ^ 2 := by
    rw [← sq_abs (v b - meanVec l b)]
    gcongr
  have h2 : (U : ℝ) ≤ N b := Nat.cast_le.mpr (hN b)
  calc D ^ 2 / 2 * U = U * (2 * (D / 2) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- A lower bound of the target of an arm when the leader is certified. -/
lemma le_target_of_isCertified [Nonempty α] {K n : ℕ} {e : Fin K ≃ α} {g : Grid K} {ℓ t : ℕ}
    {h : Hist Unit α ℝ n} (hC : BSP.IsCertified Θ e ε g ℓ h) {b : α} {y : ℝ}
    (hU : y ≤ g.netSize 2 (ℓ + 1))
    (hy : y ≤ Real.log t ^ (3 / 4 : ℝ) ∨
      y ≤ (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * BSP.batchAllocation Θ e ε g ℓ h b * Real.log t) :
    y ≤ BSP.target Θ e ε g ℓ h t b := by
  rw [BSP.target, ite_eq_left hC]
  push_cast
  refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) (le_min hU (le_max_iff.mpr ?_))
  exact hy.imp (fun h ↦ h.trans (Nat.le_ceil _)) fun h ↦ h.trans (Nat.le_ceil _)

variable [Nontrivial α] [MeasurableSingletonClass α] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {Y : ℕ → Ω → ℝ} {ω : Ω} {e : Fin (Fintype.card α) ≃ α} {g : Grid (Fintype.card α)} {ℓ : ℕ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] [Nontrivial α] [Fintype α] in
/-- `log(t/2) ≤ log ⌈t/2⌉` for a batch end `t`. -/
lemma log_half_le {K : ℕ} (g : Grid K) (hℓ : 1 ≤ ℓ) :
    Real.log ((g.t ℓ : ℝ) / 2) ≤ Real.log (⌈(g.t ℓ : ℝ) / 2⌉₊ : ℕ) :=
  Real.log_le_log (by have := g.t_pos hℓ; positivity) (Nat.le_ceil _)

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Step 5, the sample sizes] If batch `ℓ + 1` is long and
satisfies (G5) and (G6), every arm has `N_b(t_{ℓ+1}) ≥ (log t_{ℓ+1})^{3/4} / 2`. -/
lemma half_rpow_le_pullCount (hΘ : Θ ⊆ bernoulliClass α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ)
    (hG5 : 1 / 2 * Real.log (g.t (ℓ + 1)) ^ (3 / 4 : ℝ) ≤
      Real.log ((g.t (ℓ + 1) : ℝ) / 2) ^ (3 / 4 : ℝ))
    (hG6 : ⌈Real.log (g.t (ℓ + 1)) ^ (3 / 4 : ℝ)⌉₊ ≤ g.netSize 2 (ℓ + 1)) (b : α) :
    1 / 2 * Real.log (g.t (ℓ + 1)) ^ (3 / 4 : ℝ) ≤ pullCount A b (g.t (ℓ + 1)) ω := by
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := (bsp_batch_bounds hΘ e hε g O A Y ω hrun hℓ rfl).2 hlong
  have h0 : 0 ≤ Real.log (g.t (ℓ + 1)) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hU : 1 / 2 * Real.log (g.t (ℓ + 1)) ^ (3 / 4 : ℝ) ≤ g.netSize 2 (ℓ + 1) := by
    linarith [Nat.ceil_le.mp hG6]
  by_cases hb : b = BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)
  · exact hU.trans (h2.trans (hb ▸ h1))
  by_cases hC : BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω)
  · refine (le_target_of_isCertified hC hU (Or.inl (hG5.trans ?_))).trans
      (Nat.cast_le.mpr (h4 hC b hb))
    have ht : (2 : ℝ) ≤ g.t (ℓ + 1) := by exact_mod_cast g.two_le_t (by omega)
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (log_half_le g (by omega))
      (by norm_num)
  · exact hU.trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (h3 hC b).1))

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Step 5, the sample sizes] If batch `ℓ + 1` is long,
the leader at `t_{ℓ+1}` is well sampled. -/
lemma netSize_le_two_mul_pullCount_leader (hΘ : Θ ⊆ bernoulliClass α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ) :
    g.netSize 2 (ℓ + 1) ≤ 2 * pullCount A
      (BSP.leader e g (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω)) (g.t (ℓ + 1)) ω := by
  obtain ⟨⟨-, -, h⟩, -⟩ := (bsp_batch_bounds hΘ e hε g O A Y ω hrun hℓ rfl).2 hlong
  exact (HY.isWellSampled_history_iff_le_pullCount le_rfl _ _).mp
    (BSP.leader_of_exists e g (ℓ + 1) _ ⟨_, h⟩).1

/-- [INC-P012, proof of Lemma `lem:bsp-good`, Step 3] The statistic at `t_{ℓ+1}` when the leader `a`
at `t_ℓ` was certified with an allocation at least `(1 - ε/20) η⋆`: for every `λ ∈ Θ` with another
optimal arm, `∑_b N_b(t_{ℓ+1}) kl(v_b, m_b(λ)) ≥ h_{ℓ+1}`, where `v` satisfies (P1). -/
lemma threshold_le_sum_of_isCertified_prev (hΘ : Θ ⊆ bernoulliClass α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) (hℓ : 1 ≤ ℓ)
    (hlong : 2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤
      (g.t (ℓ + 1) : ℝ) - g.t ℓ)
    (hG5 : (1 - ε / 20) * Real.log (g.t (ℓ + 1)) ≤ Real.log ((g.t (ℓ + 1) : ℝ) / 2))
    (hG7 : BSP.threshold ε g (ℓ + 1) ≤
      ((g.t (ℓ + 1) : ℝ) - g.t ℓ) * Real.log (g.t (ℓ + 1)) ^ (-(1 / 2 : ℝ)))
    {a : α} {η v : α → ℝ} (hη : ∀ b, 0 ≤ η b)
    (hR2 : ∀ b, (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * η b * Real.log (g.t (ℓ + 1)) ≤
      g.netSize 2 (ℓ + 1))
    (hlead : BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) = a)
    (hC : BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω))
    (hall : ∀ b, b ≠ a → (1 - ε / 20) * η b ≤
      BSP.batchAllocation Θ e ε g ℓ (history O A Y (g.t ℓ) ω) b)
    (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1)
    (hP1 : ∀ l ∈ BSP.localAlternatives Θ v a (BSP.radius g (ℓ + 1)),
      ENNReal.ofReal (1 - ε / 20) ≤
        ∑ b ∈ univ.erase a, ENNReal.ofReal (η b) * LMLExplore.klBer (v b) (meanVec l b))
    {l : Kernel α ℝ} (hl : l ∈ Θ) (hla : bestArm l ≠ a) :
    ENNReal.ofReal (BSP.threshold ε g (ℓ + 1)) ≤
      ∑ b, (pullCount A b (g.t (ℓ + 1)) ω : ℝ≥0∞) * LMLExplore.klBer (v b) (meanVec l b) := by
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨⟨h1, -, -⟩, -, h4⟩ :=
    (bsp_batch_bounds hΘ e ⟨hε0, hε1⟩ g O A Y ω hrun hℓ rfl).2 hlong
  rw [hlead] at h1 h4
  have hL : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  set L := Real.log (g.t (ℓ + 1))
  by_cases hlρ : |meanVec l a - v a| ≤ BSP.radius g (ℓ + 1)
  · -- `λ` is a localised alternative: the counts are at least `κ η⋆`
    set κ := (1 + 3 * ε / 4) * (1 - ε / 20) ^ 2 * g.ratio ℓ ^ 2 * L with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hcount (b : α) (hb : b ≠ a) : κ * η b ≤ pullCount A b (g.t (ℓ + 1)) ω := by
      refine (le_target_of_isCertified hC ?_ (Or.inr ?_)).trans (Nat.cast_le.mpr (h4 hC b hb))
      · refine le_trans ?_ (hR2 b)
        have h5 : (1 - ε / 20) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h6 : 0 ≤ (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * η b * L := by
          have := hη b
          positivity
        calc κ * η b = (1 - ε / 20) ^ 2 * ((1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * η b * L) := by
              rw [hκ]; ring
          _ ≤ _ := mul_le_of_le_one_left h6 h5
      · have h5 := hG5.trans (log_half_le g (by omega))
        have h6 := hall b hb
        have h7 : 0 ≤ (1 - ε / 20) * η b := mul_nonneg (by linarith) (hη b)
        have h8 : 0 ≤ (1 - ε / 20) * L := mul_nonneg (by linarith) hL.le
        calc κ * η b = (1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * ((1 - ε / 20) * η b) *
              ((1 - ε / 20) * L) := by rw [hκ]; ring
          _ ≤ _ := by
            have h9 := h7.trans h6
            gcongr
    have hthr : BSP.threshold ε g (ℓ + 1) ≤ κ * (1 - ε / 20) := by
      rw [BSP.threshold, Nat.add_sub_cancel]
      have h5 : 1 + ε / 4 ≤ (1 + 3 * ε / 4) * (1 - ε / 20) ^ 3 := by
        have h6 : 1 - 3 * ε / 20 ≤ (1 - ε / 20) ^ 3 := by nlinarith [sq_nonneg ε]
        nlinarith
      have h7 : 0 ≤ g.ratio ℓ ^ 2 * L := by positivity
      calc _ = (1 + ε / 4) * (g.ratio ℓ ^ 2 * L) := by ring
        _ ≤ (1 + 3 * ε / 4) * (1 - ε / 20) ^ 3 * (g.ratio ℓ ^ 2 * L) := by gcongr
        _ = _ := by rw [hκ]; ring
    calc ENNReal.ofReal (BSP.threshold ε g (ℓ + 1))
        ≤ ENNReal.ofReal κ * ENNReal.ofReal (1 - ε / 20) := by
          rw [← ENNReal.ofReal_mul hκ0]
          exact ENNReal.ofReal_le_ofReal hthr
      _ ≤ ENNReal.ofReal κ * ∑ b ∈ univ.erase a,
            ENNReal.ofReal (η b) * LMLExplore.klBer (v b) (meanVec l b) := by
          gcongr
          exact hP1 l ⟨hl, hla, hlρ⟩
      _ ≤ ∑ b ∈ univ.erase a,
            (pullCount A b (g.t (ℓ + 1)) ω : ℝ≥0∞) * LMLExplore.klBer (v b) (meanVec l b) := by
          rw [mul_sum]
          refine sum_le_sum fun b hb ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_natCast]
          gcongr
          exact hcount b (ne_of_mem_erase hb)
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  · -- Pinsker's inequality at the arm `a`
    refine ofReal_le_sum_klBer hv (fun b ↦ Set.Ioo_subset_Icc_self (meanVec_mem_Ioo (hΘ hl) b)) _ a
      (hG7.trans ?_)
    have h5 : BSP.radius g (ℓ + 1) ^ 2 = L ^ (-(1 / 2 : ℝ)) := by
      rw [BSP.radius, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num
    have h6 : BSP.radius g (ℓ + 1) ^ 2 ≤ (v a - meanVec l a) ^ 2 := by
      rw [← sq_abs (v a - meanVec l a), abs_sub_comm]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hL.le _) (not_le.mp hlρ).le 2
    rw [← h5]
    calc _ = ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 * (2 * BSP.radius g (ℓ + 1) ^ 2) := by ring
      _ ≤ _ := by gcongr

end BSP

end Incognita.P012
