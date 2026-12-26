/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Nets

/-! # P015, `lem:onestep`: the count of a sub-optimal arm over one batch

Proof of the frozen statement `Incognita.Statements.P015.one_batch` [INC-P015, Lemma
`lem:onestep`]. A sub-optimal leader is controlled by Lemma `lem:leader`. The count of another arm
grows by a factor `(log(2 t_{ℓ+1}))²` at most, unless one of its nets is open
(`count_le_or_net_open`), and Lemma `lem:net` controls the open nets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Lemma `lem:onestep`] A count `N'` that is at most `max(N, T) + 1`, where `T`
is the target: it is at most `3 (log s)² N`, up to the larger net `v` when `v > 1`. -/
lemma count_le_or_net_open {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (ω : ℕ → Round Unit α ℝ) (c : α) {b w s N' v : ℝ}
    (hs : 1 ≤ Real.log s) (hN : 1 ≤ pullCount IT.action c (g.t ℓ) ω)
    (hN' : N' ≤ max (pullCount IT.action c (g.t ℓ) ω : ℝ)
      (NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω) c s) + 1)
    (hv : v = max (NAP.net g ℓ (IT.hist (g.t ℓ) ω) c s b ((1 + w / 4) * g.ratio ℓ))
      (NAP.net g ℓ (IT.hist (g.t ℓ) ω) c s (1 / 2) (1 / 2 - w / 8))) :
    N' ≤ 3 * Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω ∨
      (1 < v ∧ N' ≤ 3 * Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω + v) := by
  have hN1 : (1 : ℝ) ≤ pullCount IT.action c (g.t ℓ) ω := by exact_mod_cast hN
  have hs2 : 1 ≤ Real.log s ^ 2 := one_le_pow₀ hs
  have hcap : NAP.planCap g ℓ (IT.hist (g.t ℓ) ω) c s =
      Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω := by
    rw [NAP.planCap, count_hist, max_eq_left hs, mul_comm]
  have hN2 : (pullCount IT.action c (g.t ℓ) ω : ℝ) ≤
      Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω := le_mul_of_one_le_left (by linarith) hs2
  have hT : NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω) c s ≤
      max v (Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω) := by
    rw [← hcap, hv]
    exact max_le
      (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((plan_le_planCap e g ℓ _ c _ _ _).trans (le_max_right _ _)))
      (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((plan_le_planCap e g ℓ _ c _ _ _).trans (le_max_right _ _)))
  have h := hN'.trans (add_le_add_left (max_le_max_left _ hT) 1)
  rcases le_or_gt v 1 with hv1 | hv1
  · left
    have h1 : max (pullCount IT.action c (g.t ℓ) ω : ℝ)
        (max v (Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω)) ≤
          Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω :=
      max_le hN2 (max_le (by linarith) le_rfl)
    linarith
  · right
    have h1 : max (pullCount IT.action c (g.t ℓ) ω : ℝ)
        (max v (Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω)) ≤
          Real.log s ^ 2 * pullCount IT.action c (g.t ℓ) ω + v :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    exact ⟨hv1, by linarith⟩

/-- [INC-P015, Lemma `lem:onestep`] The count of a sub-optimal arm over one batch. -/
theorem one_batch {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (ℓ + 1)) ^ 2 * pullCount IT.action c (g.t ℓ) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * b) *
              Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
                (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
        ((1 + w) * x ^ 2 / (x - 1 / 2) ≤ b →
          ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (ℓ + 1)) ω' ≤
            3 * Real.log (2 * g.t (ℓ + 1)) ^ 2 *
                (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t ℓ) ω') +
              Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
                (g.t ℓ : ℝ) ^ (x - 1 / 2 + w' / 8 + (w' - w) / 4 + δ ℓ)) := by
  obtain ⟨ℓ₁, hserved⟩ := targets_served hK hx g hg b w b' w'
  obtain ⟨δ₂, hδ₂, ℓ₂, hleader⟩ := suboptimal_leader hK hx g hg b w b' w'
  obtain ⟨δ₃, hδ₃, ℓ₃, hnet⟩ := suboptimal_net hK hx g hg b w b' w'
  obtain ⟨ℓ₄, hℓ₄⟩ := eventually_atTop.1 (g.tendsto_logEnd_atTop.eventually_ge_atTop 1)
  have hS := tendsto_log_mul_t_succ_div_log_t hg one_pos
  simp only [one_mul] at hS
  have hδ : Tendsto (fun ℓ ↦ |δ₂ ℓ| + |δ₃ ℓ| + |Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) - x|)
      atTop (𝓝 0) := by
    simpa using (hδ₂.abs.add hδ₃.abs).add (hS.sub_const x).abs
  refine ⟨_, hδ, max 2 (max ℓ₁ (max ℓ₂ (max ℓ₃ ℓ₄))),
    fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ c hc ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ0, hℓ1, hℓ2, hℓ3, hℓ4⟩ := hℓ
  have hℓ' : 1 ≤ ℓ := by omega
  have hww : w ≤ w' := hw ▸ hw' ▸ hs.margin_anti (ℓ - 1) ℓ (by omega) (Nat.sub_le ℓ 1)
  have hw'0 : 0 < w' := hw' ▸ hs.margin_pos (ℓ - 1) (by omega)
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ'
  have ht : (0 : ℝ) < g.t ℓ := g.t_pos hℓ'
  have hT : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
  have hΔ : 0 < (⨆ i, μ i) - μ c := sub_pos.2 hc
  have hlogS : 1 ≤ Real.log (2 * g.t (ℓ + 1)) := by
    have h1 : (1 : ℝ) ≤ Real.log (g.t (ℓ + 1)) := hℓ₄ (ℓ + 1) (by omega)
    exact h1.trans (Real.log_le_log hT (by linarith))
  have hsplit := abs_sub_mul_log_t (g := g) hℓ' (Real.log (g.t (ℓ + 1))) x
  have hLT := le_abs_self (Real.log (g.t (ℓ + 1)) - x * Real.log (g.t ℓ))
  have hLT0 := abs_nonneg (Real.log (g.t (ℓ + 1)) - x * Real.log (g.t ℓ))
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self (δ₂ ℓ)) hL.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (δ₃ ℓ)) hL.le
  have h20 := mul_nonneg (abs_nonneg (δ₂ ℓ)) hL.le
  have h30 := mul_nonneg (abs_nonneg (δ₃ ℓ)) hL.le
  have hwL := mul_pos hw'0 hL
  have hwwL := mul_nonneg (sub_nonneg.2 hww) hL.le
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
      (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic,
    hserved ℓ hℓ1 e β ω hs hb hw hb' hw' μ hμ,
    hleader ℓ hℓ2 e β ω hs hb hw hb' hw' μ hμ c hc,
    hnet ℓ hℓ3 e β ω hs hb hw hb' hw' μ hμ c hc] with ω' hrun hserved hleader hnet
  have hN0 : (0 : ℝ) ≤ 3 * Real.log (2 * g.t (ℓ + 1)) ^ 2 * pullCount IT.action c (g.t ℓ) ω' := by
    positivity
  have hE : ∀ y : ℝ, Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)
      (NAP.ceiling g w ℓ)) * (g.t ℓ : ℝ) ^ y = Real.exp (min (NAP.information g ℓ
        (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ) + y * Real.log (g.t ℓ)) := fun y ↦ by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add, mul_comm y]
  rw [hE, mul_left_comm (3 * _)]
  rcases eq_or_ne c (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) with h | h
  · -- the arm `c` leads
    obtain ⟨hl1, hl2⟩ := hleader h.symm
    have hcount : (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤ g.t (ℓ + 1) := by
      exact_mod_cast pullCount_le c _ ω'
    refine ⟨by linarith, fun _ ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left hcount hΔ.le).trans
      (le_add_of_nonneg_of_le (mul_nonneg hΔ.le hN0) ?_)
    rw [← Real.log_le_iff_le_exp (mul_pos hΔ hT), Real.log_mul hΔ.ne' hT.ne']
    linarith
  · -- another arm leads
    rcases count_le_or_net_open e g ℓ ω' c hlogS (one_le_pullCount hrun hℓ' c)
      (hserved.1 c h).2 rfl with h1 | ⟨hv, h1⟩
    · exact ⟨h1.trans (le_add_of_nonneg_right (by positivity)), fun _ ↦
        (mul_le_mul_of_nonneg_left h1 hΔ.le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
    obtain ⟨hn1, hn2⟩ := hnet _ rfl hv
    refine ⟨h1.trans (by linarith), fun hb2 ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left h1 hΔ.le).trans ?_
    rw [mul_add]
    refine add_le_add_right ?_ _
    rw [← Real.log_le_iff_le_exp (mul_pos hΔ (by linarith))]
    refine (hn2 hb2).trans ?_
    linarith

end Incognita.P015
