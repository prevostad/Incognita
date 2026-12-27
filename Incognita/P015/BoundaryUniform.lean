/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.UpperLimit

/-! # P015, `thm:boundary`: (i), the constant of uniform learners is attained

Proof of the frozen statement `Incognita.Statements.P015.boundary_uniform` [INC-P015, Theorem
`thm:boundary`(i); Theorem `thm:main`(iii)]. The degree is `β` in all the phases, and the margin of
the phase `k` is `ω₁ / (k + 1)`. The limit is `exists_phase_limit`.

* `exists_integral_count_le` (Step 3): the finite-time bound for a sequence of pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:boundary`, Step 3] The finite-time bound at every rank `ℓ ≥ 1`,
when the first claim of Lemma `lem:onestep` holds from the rank `ℓ₀` on. The degree is that of the
pair used at `t_{ℓ-1}`, and the constant does not depend on the pairs. -/
lemma exists_integral_count_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x))
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      (∀ i, 0 ≤ β i) → ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ i, μ i →
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) →
      ∀ ℓ, 1 ≤ ℓ → ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        ((⨆ i, μ i) - μ c) ^ (-2 * β (ℓ - 1)) *
          Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) := by
  obtain ⟨C, hC⟩ := unroll_batches hK hx g hg hℓ₀
  refine ⟨max C (g.t ℓ₀), fun e β ω hs hβ μ hμ c hc hone ℓ hℓ ↦ ?_⟩
  have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
  have hu := one_le_log_log g hℓ
  set u := Real.log (Real.log (16 * g.t ℓ))
  rcases lt_or_ge ℓ₀ ℓ with h | h
  · refine (hC e β ω hs μ hμ c hc hone ℓ h).2.2.1.trans ?_
    gcongr
    exact le_max_left _ _
  · have hΔ1 : (⨆ b, μ b) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
    calc _ ≤ (g.t ℓ : ℝ) := by
          simpa using P014.integral_pullCount_le_add (nap e g β ω)
            (meanBandit (gaussianReal 0 1) μ) c (Nat.zero_le (g.t ℓ))
      _ ≤ g.t ℓ₀ := g.t_le_t h
      _ ≤ max C (g.t ℓ₀) * u ^ 2 := (le_max_right C _).trans (le_mul_of_one_le_right
          ((Nat.cast_nonneg _).trans (le_max_right C _)) (one_le_pow₀ hu))
      _ ≤ Real.exp (max C (g.t ℓ₀) * u ^ 2) := by
          linarith [Real.add_one_le_exp (max C (g.t ℓ₀) * u ^ 2)]
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΔ hΔ1 (by linarith [hβ (ℓ - 1)]))

/-- [INC-P015, Theorem `thm:boundary`(i)] The constant of uniform learners is attained. -/
theorem boundary_uniform {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : x < β) :
    ∃ b w : ℕ → ℝ, (∀ ℓ, 1 ≤ ℓ → 1 < b ℓ ∧ w ℓ ∈ Set.Ioc 0 1) ∧
      ∀ e : Fin (Fintype.card α) ≃ α, IsBatched (nap e g b w) g ∧
        IsGapUniform (nap e g b w) g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β ∧
        ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ b, μ b →
          Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (nap e g b w)
              (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
            (nhds (2 / ((⨆ b, μ b) - μ c) ^ 2 * x ^ 2 * ((x + β) / (1 + β)))) := by
  have hx0 : 0 < x := by linarith
  have hβ0 : 0 < β := by linarith
  have hzs := recPoint_ofReal x hβ0 0
  -- the margins
  obtain ⟨ω₁, hω₁0, hω₁1, hω₁⟩ : ∃ ω₁ : ℝ, 0 < ω₁ ∧ ω₁ ≤ 1 ∧ (1 + ω₁) * x ≤ β := by
    refine ⟨min 1 (β / x - 1), lt_min one_pos (by rw [sub_pos, one_lt_div hx0]; exact hβ),
      min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ hx0]
    linarith [min_le_right 1 (β / x - 1)]
  have hk : ∀ k : ℕ, (1 : ℝ) ≤ k + 1 := fun k ↦ by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hω : ∀ k : ℕ, ω₁ / ((k : ℝ) + 1) ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦
    ⟨div_pos hω₁0 (by linarith [hk k]), (div_le_self hω₁0.le (hk k)).trans hω₁1⟩
  have hτ : Tendsto (fun k : ℕ ↦ (1 + β) / (β * x ^ 2) * (ω₁ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((1 + β) / (β * x ^ 2) * ω₁)
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by ring
  obtain ⟨φ, -, -, -, -, hs, ℓ₀, hℓ₀, h⟩ := exists_phase_limit hK hx g hg (bβ := fun _ ↦ β)
    (bω := fun k ↦ ω₁ / ((k : ℝ) + 1)) monotone_const
    (fun i j hij ↦ div_le_div_of_nonneg_left hω₁0.le (by linarith [hk i]) (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith)) hω (by simpa using hω₁)
    ((ENNReal.ofReal_lt_ofReal_iff hβ0).2 hβ) ⟨le_rfl, zero_le_one⟩
    (ENNReal.ofReal_le_ofReal (by linarith)) (by rw [hzs]; positivity) hτ
    (fun k z _ ↦ by
      have h1 := hω k
      simp only [NAP.recMap, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ0.le]
      set v := ω₁ / ((k : ℝ) + 1)
      have hv := h1.1
      have h2 : 1 / β * ((1 + β) / ((1 + v) * x ^ 2) - x * z) -
          1 / β * ((1 + β) / ((1 + 0) * x ^ 2) - x * z) =
          -((1 + β) / (β * x ^ 2) * (v / (1 + v))) := by
        field_simp
        ring
      rw [h2, abs_neg, abs_of_nonneg (by positivity)]
      gcongr
      exact div_le_self hv.le (by linarith)) fun _ ↦ 0
  refine ⟨fun _ ↦ β, fun ℓ ↦ ω₁ / ((φ ℓ : ℝ) + 1), fun ℓ _ ↦ ⟨by linarith, hω _⟩, fun e ↦
    ⟨isBatched_nap e g _ _, fun p hp ↦ ?_, fun μ hμ c hc ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := exists_integral_count_le hK hx g hg hℓ₀
    obtain ⟨D, hD⟩ := exists_exp_log_log_sq_le_rpow g C hp
    refine ⟨D, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩ _ c hc ℓ hℓ
    rw [gap_meanBandit fun c ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero (μ c)]
      at hc ⊢
    refine (hC e _ _ hs (fun _ ↦ hβ0.le) μ hμ c (sub_pos.1 hc)
      (h e μ hμ c (sub_pos.1 hc)).1 ℓ hℓ).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hD ℓ hℓ) (Real.rpow_nonneg hc.le _)
  · have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
    convert (h e μ hμ c hc).2 using 2
    rw [hzs]
    field_simp
    ring

end Incognita.P015
