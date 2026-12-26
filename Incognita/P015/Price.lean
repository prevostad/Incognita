/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.CheapPath
public import Incognita.P015.GaussianMin
public import Incognita.P015.LowerLimsup

/-! # P015, `thm:price`: the price of the constant `x²` at one instance

Proof of the frozen statement `Incognita.Statements.P015.price_of_optimality` [INC-P015, Theorem
`thm:price`]. With the constant `x²` the cheapest path of Lemma `lem:gaussmin` costs less than
`log t_{ℓ+3}` by a fixed fraction (`eventually_cost_le`), and Proposition `prop:key`
turns this fraction into a power of the round.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:price`] If the upper limit of `N_ℓ / log t_ℓ` is at most `L`
and `0 ≤ B ≤ A`, then `A N_ℓ + B (N_{ℓ+1} - N_ℓ)` is at most `q log t_{ℓ+3}` for `ℓ` large, for
every `q > L (A + (x - 1) B) / x³`. -/
lemma eventually_cost_le {K : ℕ} {g : Grid K} {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {N : ℕ → ℝ} {A B L q : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A)
    (hN : ∀ b > L, ∀ᶠ ℓ in atTop, N ℓ / Real.log (g.t ℓ) < b)
    (hq : L * (A + (x - 1) * B) / x ^ 3 < q) :
    ∀ᶠ ℓ in atTop, A * N ℓ + B * (N (ℓ + 1) - N ℓ) ≤ q * Real.log (g.t (ℓ + 3)) := by
  have hx3 : 0 < x ^ 3 := by positivity
  -- a constant `b > L` that still satisfies `hq`
  obtain ⟨b, hbq, hbL⟩ : ∃ b, b * (A + (x - 1) * B) / x ^ 3 < q ∧ L < b := by
    have hcont : Tendsto (fun b ↦ b * (A + (x - 1) * B) / x ^ 3) (𝓝[>] L)
        (𝓝 (L * (A + (x - 1) * B) / x ^ 3)) :=
      ((tendsto_id.mul_const _).div_const _).mono_left nhdsWithin_le_nhds
    exact ((hcont.eventually_lt_const hq).and self_mem_nhdsWithin).exists
  have hR := Incognita.P011.tendsto_log_t_succ_div g hg
  have hlim := (((hR.const_mul B).const_add (A - B)).const_mul b).div
    (tendsto_log_t_add_three_div_log_t hg) hx3.ne'
  rw [show b * (A - B + B * x) = b * (A + (x - 1) * B) by ring] at hlim
  filter_upwards [hN b hbL, (tendsto_add_atTop_nat 1).eventually (hN b hbL),
    hlim.eventually_lt_const hbq, eventually_ge_atTop 1] with ℓ h0 h1 h2 hℓ
  have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have hL1 : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (by omega)
  have hL3 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  rw [div_lt_iff₀ hL0] at h0
  rw [div_lt_iff₀ hL1] at h1
  simp only [Pi.div_apply] at h2
  rw [div_lt_iff₀ (div_pos hL3 hL0)] at h2
  have h3 := mul_lt_mul_of_pos_right h2 hL0
  rw [mul_assoc q, div_mul_cancel₀ _ hL0.ne', mul_assoc b, add_mul, mul_assoc B,
    div_mul_cancel₀ _ hL0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 hAB), mul_le_mul_of_nonneg_left h1.le hB]

/-- **Markov's inequality**, for a nonnegative variable `X` whose mean is below `s` by a fraction:
`E[X] ≤ (u - p) S` with `u ≤ 1` gives `P(X ≤ u S) ≥ p`. -/
lemma le_measureReal_le_of_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (hint : Integrable X P) {u p S : ℝ}
    (hS : 0 < S) (hu : u ≤ 1) (h : ∫ ω, X ω ∂P ≤ (u - p) * S) :
    p ≤ P.real {ω | X ω ≤ u * S} := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hX) hint (u * S)
  have h2 : 1 ≤ P.real {ω | X ω ≤ u * S} + P.real {ω | u * S ≤ X ω} := by
    rw [← probReal_univ (μ := P)]
    exact (measureReal_mono (fun ω _ ↦ le_total (X ω) (u * S)) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
  have h3 : u * P.real {ω | u * S ≤ X ω} ≤ u - p := by
    refine le_of_mul_le_mul_right ?_ hS
    linarith
  have h4 : P.real {ω | u * S ≤ X ω} ≤ 1 := measureReal_le_one
  nlinarith

/-- [INC-P015, Theorem `thm:price`] The price of the constant `x²` at one instance. -/
theorem price_of_optimality {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)))
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c)
    (hopt : ∀ b > 2 * x ^ 2 / ((⨆ c, μ c) - μ a) ^ 2, ∀ᶠ ℓ in atTop,
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
          Real.log (g.t ℓ) < b)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∃ σ ∈ Set.Ioc 0 (1 - ⨆ c, μ c), σ ≤ ⨆ c, μ c ∧
        σ ^ (-2 * β) * (g.t ℓ : ℝ) ^ ((x - 1) / (x + β) - η) ≤
          max (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
              (meanBandit (gaussianReal 0 1) (Function.update μ a ((⨆ c, μ c) - σ))))))
            (∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit
                (meanBandit (gaussianReal 0 1) (Function.update μ a ((⨆ c, μ c) + σ)))))) := by
  have hΔ : 0 < (⨆ c, μ c) - μ a := sub_pos.2 ha
  -- the cheapest path
  obtain ⟨⟨r, ξ⟩, ⟨hr, hξ⟩, -, hval, hAB, hB, -⟩ := gaussian_min hK hβ one_pos hx hμ ha
  simp only [one_mul, mul_one] at hval hAB hB hr hξ
  -- the exponent `θ`, and the margin `η₁`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (x - 1) / (x + β) := ⟨_, rfl⟩
  have hxβ : 0 < x + β := by linarith
  have hθ0 : 0 < θ := hθ ▸ div_pos (by linarith) hxβ
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hxβ]; linarith
  obtain ⟨η₁, hη₁, hη₁η, hη₁θ⟩ : ∃ η₁ > 0, 2 * η₁ ≤ η ∧ 2 * η₁ ≤ θ :=
    ⟨min η θ / 2, half_pos (lt_min hη hθ0), by linarith [min_le_left η θ],
      by linarith [min_le_right η θ]⟩
  have hq : 2 * x ^ 2 / ((⨆ c, μ c) - μ a) ^ 2 *
      (tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) ξ +
        (x - 1) * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) r ξ) / x ^ 3 <
          1 - (θ - η₁) - η₁ / 2 := by
    have h : 2 * x ^ 2 / ((⨆ c, μ c) - μ a) ^ 2 *
        (tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) ξ +
          (x - 1) * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) r ξ) / x ^ 3 = 1 - θ := by
      rw [hval, hθ]
      field_simp
      ring
    linarith
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.1 (eventually_cost_le hx hg hB.le hAB.le hopt hq)
  obtain ⟨ℓ₂, hℓ₂⟩ := cheap_path hK (gaussianReal 0 1) zero_lt_one
    (fun m _ ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero m) hx g hg alg hb hc hμ hM
    ha hβ hr hξ (p := η₁ / 2) (η := η₁) ⟨by linarith, by linarith⟩ ⟨hη₁, by linarith⟩
  refine ⟨max ℓ₁ ℓ₂ + 3, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
  have hk : max ℓ₁ ℓ₂ ≤ k := by omega
  have hpos (ω : ℕ → Round Unit α ℝ) :
      0 ≤ pathCost (gaussianReal 0 1) β g μ IT.action a r ξ k ω := by
    have h : (0 : ℝ) ≤ (pullCount IT.action a (g.t (k + 1)) ω : ℝ) -
        pullCount IT.action a (g.t k) ω :=
      sub_nonneg.2 (Nat.cast_le.2 (pullCount_mono a (g.strictMono.monotone k.le_succ) ω))
    exact add_nonneg (mul_nonneg (hB.trans hAB).le (Nat.cast_nonneg _)) (mul_nonneg hB.le h)
  -- the path is cheap with a positive probability
  obtain ⟨σ, hσ, hm, hp, _, _, hle⟩ := hℓ₂ (θ - η₁) ⟨by linarith, by linarith⟩ k
    (le_of_max_le_right hk) (le_measureReal_le_of_integral_le hpos
      (integrable_pathCost _ _ _ _ _ _ _ _ _) (g.logEnd_pos (by omega)) (by linarith) (by
        rw [integral_pathCost]
        exact hℓ₁ k (le_of_max_le_left hk)))
  refine ⟨σ, ⟨hσ.1, by linarith [hp.2]⟩, by linarith [hm.1], le_trans ?_ hle⟩
  have ht : (1 : ℝ) ≤ g.t (k + 3) := by exact_mod_cast (g.two_le_t (by omega)).trans' one_le_two
  rw [← hθ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
    (Real.rpow_nonneg hσ.1.le _)

end Incognita.P015
