/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.P014.Groups
public import Incognita.P015.OneBatch
public import Incognita.P015.Unroll

/-! # P015, `thm:upper`: (i), the finite-time bound of NAP

Proof of the frozen statement `Incognita.Statements.P015.upper_finite_time` [INC-P015, Theorem
`thm:upper`(i)]. The pair `(β, ω)` is constant, so Lemma `lem:onestep` holds from a rank `ℓ₀` that
depends on the grid, `K`, `β` and `ω` only, and Lemma `lem:unroll`(iii) applies from `ℓ₀`.

* `exists_exp_log_log_sq_le_rpow`: `exp(C (log log(16 t_ℓ))²)` is at most a constant times
  `t_ℓ^p`, for every `p > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:upper`(i)] The exponential of the bounds is smaller than every
power of `t_ℓ`, up to a constant. -/
lemma exists_exp_log_log_sq_le_rpow {K : ℕ} (g : Grid K) (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, ∀ ℓ, 1 ≤ ℓ →
      Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ≤ D * (g.t ℓ : ℝ) ^ p := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < p / (|C| + 1) by positivity)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 h
  set M := |C| * Real.log (max L₀ 1) ^ 2
  refine ⟨Real.exp (M + p * Real.log 16), fun ℓ hℓ ↦ ?_⟩
  have ht := g.t_pos hℓ
  have hL := (Real.one_le_exp zero_le_one).trans (exp_one_le_log g hℓ)
  have hlog : Real.log (16 * g.t ℓ) = Real.log 16 + Real.log (g.t ℓ) :=
    Real.log_mul (by norm_num) ht.ne'
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, Real.exp_le_exp]
  suffices h : |C| * Real.log (Real.log (16 * g.t ℓ)) ^ 2 ≤ M + p * Real.log (16 * g.t ℓ) by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg (Real.log (Real.log (16 * g.t ℓ))))
    rw [hlog] at h h1 ⊢
    linarith
  set L := Real.log (16 * g.t ℓ)
  have hM : 0 ≤ M := by positivity
  rcases le_total L₀ L with h1 | h1
  · have h2 := hL₀ L h1
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
    nlinarith [sq_nonneg (Real.log L)]
  · have h2 : Real.log L ^ 2 ≤ Real.log (max L₀ 1) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hL)
        (Real.log_le_log (by linarith) (h1.trans (le_max_left _ _))) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    have h4 : 0 ≤ p * L := mul_nonneg hp.le (by linarith)
    linarith

/-- [INC-P015, Theorem `thm:upper`(i)] The finite-time bound of NAP. -/
theorem upper_finite_time {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x)) :
    (∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ), (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ b, μ b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          ((⨆ b, μ b) - μ c) ^ (-2 * β) *
            Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2)) ∧
    ∀ e : Fin (Fintype.card α) ≃ α, IsGapUniform (nap e g (fun _ ↦ β) (fun _ ↦ ω)) g
      (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β := by
  have hs : NAP.IsSchedule x (fun _ ↦ β) (fun _ ↦ ω) := NAP.isSchedule_const hω.1 hω.2 hωβ
  have h1 : ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ),
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ b, μ b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          ((⨆ b, μ b) - μ c) ^ (-2 * β) *
            Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) := by
    obtain ⟨δ, -, ℓ₁, hone⟩ := one_batch hK hx g hg β ω β ω
    obtain ⟨C, hC⟩ := unroll_batches hK hx g hg (le_max_right ℓ₁ 1)
    refine ⟨max C (g.t (max ℓ₁ 1)), fun e μ hμ c hc ℓ hℓ ↦ ?_⟩
    have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
    have hu := one_le_log_log g hℓ
    set u := Real.log (Real.log (16 * g.t ℓ))
    rcases lt_or_ge (max ℓ₁ 1) ℓ with h | h
    · refine (hC e _ _ hs μ hμ c hc (fun i hi ↦ ?_) ℓ h).2.2.1.trans ?_
      · filter_upwards [hone i (le_of_max_le_left hi) e _ _ hs rfl rfl rfl rfl μ hμ c hc] with ω' h2
        exact h2.1
      · gcongr
        exact le_max_left _ _
    · have hΔ1 : (⨆ b, μ b) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
      have h2 : (g.t (max ℓ₁ 1) : ℝ) ≤ max C (g.t (max ℓ₁ 1)) * u ^ 2 :=
        (le_max_right C _).trans (le_mul_of_one_le_right
          ((Nat.cast_nonneg _).trans (le_max_right C _)) (one_le_pow₀ hu))
      calc _ ≤ (g.t ℓ : ℝ) := by
            simpa using P014.integral_pullCount_le_add (nap e g (fun _ ↦ β) (fun _ ↦ ω))
              (meanBandit (gaussianReal 0 1) μ) c (Nat.zero_le (g.t ℓ))
        _ ≤ g.t (max ℓ₁ 1) := g.t_le_t h
        _ ≤ Real.exp (max C (g.t (max ℓ₁ 1)) * u ^ 2) := by
            linarith [Real.add_one_le_exp (max C (g.t (max ℓ₁ 1)) * u ^ 2)]
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΔ hΔ1 (by linarith))
  refine ⟨h1, fun e p hp ↦ ?_⟩
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := exists_exp_log_log_sq_le_rpow g C hp
  refine ⟨D, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩ _ c hc ℓ hℓ
  rw [gap_meanBandit fun c ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero (μ c)] at hc ⊢
  refine (hC e μ hμ c (sub_pos.1 hc) ℓ hℓ).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hD ℓ hℓ) (Real.rpow_nonneg hc.le _)

end Incognita.P015
