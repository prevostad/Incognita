/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Alternatives

/-! # P015, `lem:leader`: a sub-optimal leader

Proof of the frozen statement `Incognita.Statements.P015.suboptimal_leader` [INC-P015, Lemma
`lem:leader`], in the three steps of the paper.

* `rpow_mul_exp_mul_rpow_eq`, `log_eq_neg_half_log`: the bounds of the lemmas `lem:leader`,
  `lem:net` and `lem:onestep` as exponentials, with `D = log Δ^{-2}`.
* `exists_poor_of_leader`: when a sub-optimal arm leads and the noise is below the ceiling, this arm
  or an optimal one is poorly sampled (Step 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section Lemmas

/-- `Δ^{-2b} e^m t^{-γ} = exp(b log Δ^{-2} + m - γ log t)`. -/
lemma rpow_mul_exp_mul_rpow_eq {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 < t) (b m γ : ℝ) :
    Δ ^ (-2 * b) * Real.exp m * t ^ (-γ) =
      Real.exp (b * Real.log (1 / Δ ^ 2) + m - γ * Real.log t) := by
  rw [Real.rpow_def_of_pos hΔ, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add, one_div,
    Real.log_inv, Real.log_pow]
  congr 1
  push_cast
  ring

/-- `log Δ = -½ log Δ^{-2}`. -/
lemma log_eq_neg_half_log (Δ : ℝ) : Real.log Δ = -(1 / 2 * Real.log (1 / Δ ^ 2)) := by
  rw [one_div (Δ ^ 2), Real.log_inv, Real.log_pow]
  push_cast
  ring

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]

/-- [INC-P015, proof of Lemma `lem:leader`, Step 2] If a sub-optimal arm `c` leads at `t_ℓ` and the
noise is below `A / 16`, then `c` or an optimal arm `a` has fewer than `A / Δ²` pulls, and the
evidence against it at the previous rank is at most the noise. -/
lemma exists_poor_of_leader (e : Fin K ≃ α) {g : Grid K} {k : ℕ} (hk : 1 ≤ k)
    {ω : ℕ → Round Unit α ℝ} {μ : α → ℝ} {a c : α} (hμa : ∀ i, μ i ≤ μ a) (hc : μ c < μ a) {A : ℝ}
    (hA : 0 < A) (hlead : NAP.leader e g (k + 1) (IT.hist (g.t (k + 1)) ω) = c)
    (hZ : NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ < A / 16) :
    ∃ i, (pullCount IT.action i (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2 ∧
      NAP.evidence g k (IT.hist (g.t k) ω) i ≤
        NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ := by
  by_cases hpa : (pullCount IT.action a (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2
  · exact ⟨a, hpa, (evidence_le_information g _ hk hμa).trans
      (information_mono (O := IT.obs) (A := IT.action) (Y := IT.feedback) k.le_succ μ)⟩
  by_cases hpc : (pullCount IT.action c (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2
  · refine ⟨c, hpc, ?_⟩
    rw [← hlead]
    exact (evidence_leader_le_dispersion (O := IT.obs) (A := IT.action) (Y := IT.feedback) e hk
      k.le_succ).trans (dispersion_le_information g _ (by omega) μ)
  rw [not_lt, ← count_hist] at hpa hpc
  have h1 := pseudoMean_le_leader e g (k + 1) (IT.hist (g.t (k + 1)) ω) a
  rw [hlead] at h1
  have h2 := le_information_of_well_sampled g _ (by omega) hc hA hpa hpc
    (by linarith [sub_pos.2 hc])
  linarith

end Lemmas

/-- [INC-P015, Lemma `lem:leader`] A sub-optimal leader requires noise or a small gap. -/
theorem suboptimal_leader {α : Type*} [Fintype α] [DecidableEq α]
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
        NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') = c →
          (g.t (ℓ + 1) : ℝ) ≤ ((⨆ i, μ i) - μ c) ^ (-2 * b) *
            Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
              (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
          Real.log ((⨆ i, μ i) - μ c) ≤
            min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ) -
              (1 / 2 - w' / 8) * Real.log (g.t ℓ) + δ ℓ * Real.log (g.t ℓ) := by
  obtain ⟨δ₁, hδ₁, ℓ₁, hpoor⟩ := poorly_sampled hK hx g hg b w b' w'
  obtain ⟨ℓ₂, hℓ₂⟩ := eventually_atTop.1 (eventually_rank_alternatives hg w)
  -- "`ℓ` large", for the pairs that a schedule can have
  obtain ⟨ℓ₃, hℓ₃⟩ := eventually_atTop.1 (eventually_imp_distrib_left.2
    fun hbw : w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b ↦ by
      obtain ⟨h1, -, -, -, -, -, ℓ₄, h2⟩ := rank_constants hK hx g hg hbw.1 hbw.2
      have h3 : x + |0| < (1 + w / 4) * x - NAP.driftRate x b w := by
        rw [abs_zero]
        linarith [mul_pos hbw.1.1 (by linarith : 0 < x)]
      have h4 := tendsto_log_mul_t_succ_div_log_t hg one_pos
      simp only [one_mul] at h4
      exact ((h4.add hδ₁.abs).eventually_le_const h3).and (eventually_atTop.2 ⟨ℓ₄, h2⟩))
  refine ⟨fun ℓ ↦ |δ₁ ℓ|, by simpa using hδ₁.abs, max 2 (max ℓ₁ (max ℓ₂ ℓ₃)),
    fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ c hc ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ0, hℓ1, hℓ2, hℓ3⟩ := hℓ
  obtain ⟨hR, -, -⟩ := hℓ₂ ℓ hℓ2
  have hpoor := hpoor ℓ hℓ1 e β ω hs hb hw hb' hw' μ hμ c hc
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hw01 : w ∈ Set.Ioc 0 1 :=
    ⟨hw ▸ hs.margin_pos (k + 1) (by omega), hw ▸ hs.margin_le_one (k + 1) (by omega)⟩
  have hw'0 : 0 < w' := hw' ▸ hs.margin_pos k hk
  have hbx : (1 + w) * x ≤ b := hb ▸ hw ▸ hs.mul_le (by linarith) (by omega)
  have hb0 : 0 < b := by nlinarith [hw01.1]
  obtain ⟨hq, hR1⟩ := hℓ₃ _ hℓ3 ⟨hw01, hbx⟩
  obtain ⟨a, -, ha⟩ := exists_ne_eq_iSup hc
  have hμa : ∀ i, μ i ≤ μ a := fun i ↦ ha ▸ le_ciSup (Set.finite_range μ).bddAbove i
  rw [← ha] at hc
  simp only [← ha] at hpoor ⊢
  have hL : 0 < Real.log (g.t (k + 1)) := g.logEnd_pos (by omega)
  have hLL : Real.log (g.t (k + 1)) ≤ Real.log (g.t (k + 1 + 1)) :=
    g.logEnd_monotone (k + 1).le_succ
  have hΔ : 0 < μ a - μ c := sub_pos.2 hc
  have hD : 0 ≤ Real.log (1 / (μ a - μ c) ^ 2) := Real.log_nonneg (one_le_one_div (by positivity)
    (pow_le_one₀ hΔ.le (by linarith [(hμ a).2, (hμ c).1])))
  have hbD := mul_nonneg hb0.le hD
  have hγ : 0 ≤ NAP.driftRate x b w * Real.log (g.t (k + 1)) := by
    have := hw01.1
    rw [NAP.driftRate]
    positivity
  have hq' := mul_le_mul_of_nonneg_right hq hL.le
  rw [add_mul, div_mul_cancel₀ _ hL.ne'] at hq'
  have hδ := mul_le_mul_of_nonneg_right (le_abs_self (δ₁ (k + 1))) hL.le
  have hδ0 := mul_nonneg (abs_nonneg (δ₁ (k + 1))) hL.le
  filter_upwards [hpoor] with ω' hpoor hlead
  rw [rpow_mul_exp_mul_rpow_eq hΔ (g.t_pos (by omega)), log_eq_neg_half_log (μ a - μ c),
    ← Real.log_le_iff_le_exp (g.t_pos (by omega))]
  rcases le_or_gt (NAP.ceiling g w (k + 1))
    (NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω') μ) with hZ | hZ
  · -- Step 1: the noise is above the ceiling
    rw [min_eq_right hZ]
    exact ⟨by linarith, by nlinarith⟩
  · -- Steps 2 and 3: one of the two arms is poorly sampled
    rw [min_eq_left hZ.le]
    obtain ⟨i, hi, hI⟩ := exists_poor_of_leader e hk hμa hc (by positivity) hlead
      (hZ.trans_le hR)
    obtain ⟨-, h1, h2⟩ := hpoor i hi
    rw [Nat.add_sub_cancel] at h1 h2
    exact ⟨by linarith, by linarith⟩

end Incognita.P015
