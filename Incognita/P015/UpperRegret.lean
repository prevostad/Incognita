/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.UpperBound

/-! # P015, `thm:upper`: (iii), the worst-case regret of NAP

Proof of the frozen statement `Incognita.Statements.P015.upper_regret` [INC-P015, Theorem
`thm:upper`(iii)]. The unrolled bound of Lemma `lem:unroll`(iv) on `Δ_c N_c(t_ℓ)` does not depend on
the gap. Its coefficients are at most `t_ℓ^s'`, where `s'` is smaller than the exponent of the
theorem (`exists_rpow_le_rpow_succ`), so that the factor `exp(C (log log(16 t_ℓ))²)` is absorbed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:upper`(iii)] A power of `t_i` of exponent `a + o(1)` is at most
the power of `t_{i+1}` of exponent `s`, when `a < s x`. -/
lemma exists_rpow_le_rpow_succ {K : ℕ} {g : Grid K} {x : ℝ} (hg : Tendsto g.ratio atTop (𝓝 x))
    {a s : ℝ} (has : a < s * x) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ m : ℕ, ∀ i, m ≤ i → (g.t i : ℝ) ^ (a + δ i) ≤ (g.t (i + 1) : ℝ) ^ s := by
  have h1 : Tendsto (fun i ↦ a + δ i) atTop (𝓝 a) := by simpa using hδ.const_add a
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h1.eventually_lt
    (((tendsto_add_atTop_iff_nat 1).2 hg).const_mul s) has)
  refine ⟨max m 1, fun i hi ↦ ?_⟩
  have hi1 : 1 ≤ i := le_of_max_le_right hi
  rw [Real.rpow_def_of_pos (g.t_pos hi1), Real.rpow_def_of_pos (g.t_pos (by omega)),
    Real.exp_le_exp]
  have h2 := g.logEnd_succ_eq hi1
  have h3 := mul_le_mul_of_nonneg_left (hm i (le_of_max_le_left hi)).le (g.logEnd_nonneg i)
  calc Real.log (g.t i) * (a + δ i) ≤ g.logEnd i * (s * g.ratio (i + 1)) := h3
    _ = g.logEnd (i + 1) * s := by rw [h2]; ring

/-- [INC-P015, Theorem `thm:upper`(iii)] The worst-case regret of NAP. -/
theorem upper_regret {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (_hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (hβ' : (1 + ω) * x ^ 2 / (x - 1 / 2) ≤ β) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ), (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          C * (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + ω / 8) := by
  have hs : NAP.IsSchedule x (fun _ ↦ β) (fun _ ↦ ω) := NAP.isSchedule_const hω.1 hω.2 hωβ
  have hx0 : 0 < x := by linarith
  have hω0 := hω.1
  -- the exponent `s'`
  have hgap : (x - 1 / 2 + ω / 8) / x < 1 - 1 / (2 * x) + ω / 8 := by
    rw [div_lt_iff₀ hx0]
    have h1 : 1 / (2 * x) * x = 1 / 2 := by field_simp
    nlinarith [mul_pos hω0 (sub_pos.2 hx)]
  obtain ⟨s', hs1, hs2⟩ := exists_between hgap
  have hs0 : 0 < s' := lt_of_le_of_lt (div_nonneg (by linarith) hx0.le) hs1
  set s := 1 - 1 / (2 * x) + ω / 8
  obtain ⟨δ, hδ, ℓ₁, hone⟩ := one_batch hK hx g hg β ω β ω
  obtain ⟨m, hm⟩ := exists_rpow_le_rpow_succ hg ((div_lt_iff₀ hx0).1 hs1) hδ
  set ℓ₀ := max (max ℓ₁ m) 1
  have hℓ₀ : 1 ≤ ℓ₀ := le_max_right _ _
  obtain ⟨_, hunroll⟩ := unroll_batches hK hx g hg hℓ₀
  obtain ⟨C, hC⟩ := exists_integral_unrolled_le hK hx g hg hℓ₀
  obtain ⟨D, hD⟩ := exists_exp_log_log_sq_le_rpow g C (sub_pos.2 hs2)
  refine ⟨Fintype.card α * max D (g.t ℓ₀), fun e μ hμ ℓ hℓ ↦ ?_⟩
  have ht : (1 : ℝ) ≤ g.t ℓ := by exact_mod_cast (g.two_le_t hℓ).trans' one_le_two
  have hmax : 0 ≤ max D (g.t ℓ₀) := (Nat.cast_nonneg _).trans (le_max_right _ _)
  suffices h : ∀ c, ((⨆ b, μ b) - μ c) * ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
      ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
      max D (g.t ℓ₀) * (g.t ℓ : ℝ) ^ s by
    refine (Finset.sum_le_sum fun c _ ↦ h c).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  intro c
  rcases (le_ciSup (Set.finite_range μ).bddAbove c).eq_or_lt with hc | hc
  · rw [← hc, sub_self, zero_mul]
    positivity
  have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
  have hΔ1 : (⨆ b, μ b) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
  rcases lt_or_ge ℓ₀ ℓ with h | h
  · have hae : ∀ i, ℓ₀ ≤ i → _ := fun i hi ↦
      hone i (by simp only [ℓ₀, max_le_iff] at hi; exact hi.1.1) e _ _ hs rfl rfl rfl rfl μ hμ c hc
    have h4 := (hunroll e _ _ hs μ hμ c hc (fun i hi ↦ (hae i hi).mono fun _ h ↦ h.1) ℓ h).2.2.2 δ
      fun i hi ↦ (hae i hi).mono fun _ h ↦ h.2 hβ'
    rw [← integral_const_mul]
    refine ((hC ℓ h).2 e _ _ hs μ hμ _
      (fun i ↦ (g.t i : ℝ) ^ (x - 1 / 2 + ω / 8 + (ω - ω) / 4 + δ i)) ((g.t ℓ : ℝ) ^ s')
      (fun ω' ↦ mul_nonneg hΔ.le (Nat.cast_nonneg _))
      (Real.one_le_rpow ht hs0.le) (fun i hi ↦ ⟨by positivity, ?_⟩) h4).trans ?_
    · have hi' := Finset.mem_Ico.1 hi
      rw [sub_self, zero_div, add_zero]
      refine (hm i (by have := hi'.1; simp only [ℓ₀, max_le_iff] at this; exact this.1.2)).trans ?_
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (g.t_le_t hi'.2) hs0.le
    · calc _ ≤ (g.t ℓ : ℝ) ^ s' * (D * (g.t ℓ : ℝ) ^ (s - s')) := by
            gcongr
            exact hD ℓ hℓ
        _ = D * (g.t ℓ : ℝ) ^ s := by
            rw [mul_left_comm, ← Real.rpow_add (by linarith), add_sub_cancel]
        _ ≤ _ := by
            gcongr
            exact le_max_left _ _
  · calc _ ≤ 1 * (g.t ℓ : ℝ) := by
          refine mul_le_mul hΔ1 ?_ (integral_nonneg fun _ ↦ Nat.cast_nonneg _) zero_le_one
          simpa using P014.integral_pullCount_le_add (nap e g (fun _ ↦ β) (fun _ ↦ ω))
            (meanBandit (gaussianReal 0 1) μ) c (Nat.zero_le (g.t ℓ))
      _ ≤ max D (g.t ℓ₀) * 1 := by
          rw [one_mul, mul_one]
          exact (g.t_le_t h).trans (le_max_right _ _)
      _ ≤ _ := by
          gcongr
          exact Real.one_le_rpow ht (hs0.trans hs2).le

end Incognita.P015
