/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.UpperLimit
public import Incognita.P015.UpperRegret

/-! # P015, `cor:minimax`: the constant `x²` and the minimax exponent, up to any margin

Proof of the frozen statement `Incognita.Statements.P015.minimax_constant` [INC-P015, Corollary
`cor:minimax`]. The learner is `NAP(β, ω)` with `ω = ε / 3` and `β = 4 x² + 3 x / ε`: Theorem
`thm:upper`(ii) gives the limit and Theorem `thm:upper`(iii) the regret.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P015

/-- [INC-P015, Corollary `cor:minimax`] One learner of `𝓜_0` for all the grids, with the constant
`(1 + ε) 2 x² / Δ_c²` and the worst-case exponent `1 - 1/(2x) + ε`. -/
theorem minimax_constant {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel 0 π ∧
      ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ b, μ b →
          ∃ L ≤ (1 + ε) * (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2),
            Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
                Real.log (g.t ℓ)) atTop (nhds L)) ∧
        ∃ C : ℝ, ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ ℓ : ℕ, 1 ≤ ℓ →
          ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
            C * (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + ε) := by
  obtain ⟨hε0, hε1⟩ := hε
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hx0 : 0 < x := by linarith
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  -- the parameters
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ε / 3 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 4 * x ^ 2 + 3 * x / ε := ⟨_, rfl⟩
  have hq : 0 < 3 * x / ε := by positivity
  have hω' : ω ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hxx : x < x ^ 2 := by nlinarith
  have h1 : (1 + ω) * x ≤ β := by nlinarith [hω'.2]
  have h2 : x < β := by nlinarith
  have h3 : (1 + ω) * x ^ 2 / (x - 1 / 2) ≤ β := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : (1 + ω) * x ^ 2 ≤ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hω'.2]) (sq_nonneg x)
    have h5 : 4 * x ^ 2 * (1 / 2) ≤ β * (x - 1 / 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hratio : (x + β) / (1 + β) ≤ 1 + ε / 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : ε / 3 * (3 * x / ε) = x := by field_simp
    have h5 : 0 ≤ ε / 3 * (1 + 4 * x ^ 2) := by positivity
    rw [hβ]
    linarith
  refine ⟨fun g ↦ nap e g (fun _ ↦ β) (fun _ ↦ ω), infoModel_nap e _ _,
    fun g hg ↦ ⟨fun μ hμ c hc ↦ ⟨_, ?_, upper_limit hK hx h2 hω' h1 g hg e hμ hc⟩, ?_⟩⟩
  · have hB : 0 ≤ 2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2 := by positivity
    calc (1 + ω) * (2 / ((⨆ b, μ b) - μ c) ^ 2) * x ^ 2 * ((x + β) / (1 + β))
        = (1 + ω) * ((x + β) / (1 + β)) * (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2) := by ring
      _ ≤ (1 + ε / 3) * (1 + ε / 3) * (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2) := by
          rw [hω]
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hB
  · obtain ⟨C, hC⟩ := upper_regret hK hx h2 hω' h1 g hg h3
    refine ⟨max C 0, fun μ hμ ℓ hℓ ↦ (hC e μ hμ ℓ hℓ).trans ?_⟩
    have ht : (1 : ℝ) ≤ g.t ℓ := by exact_mod_cast (g.two_le_t hℓ).trans' one_le_two
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)

end Incognita.P015
