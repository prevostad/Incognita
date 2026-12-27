/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.BoundaryUniform
public import Incognita.P015.UpperRegret

/-! # P015, `thm:boundary`: (ii), the constant `x²` with a superpolynomial remainder

Proof of the frozen statement `Incognita.Statements.P015.boundary_superpolynomial` [INC-P015,
Theorem `thm:boundary`(ii)]. In the phase `k` the degree is `2 (k + 1) x² / (x - 1/2)` and the
margin is `1 / (k + 1)`. The limit is `exists_phase_limit`, for the limit pair `(∞, 0)`.

* `exists_rpow_le_of_one_lt`: the rank from which a power of `u` is below `Ψ(u)` (Step 1).
* `exists_regret_le`: the worst-case regret for a sequence of pairs, for every exponent larger than
  the limit one (Step 4).
* `exists_tendsto_exponent`: bounds with every exponent `s > s₀` give one bound with the exponent
  `s₀ + o(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:boundary`, Step 1] If `log Ψ(u) / log u → ∞`, every power of
`u` is at most `Ψ(u)` for `u` large. -/
lemma exists_rpow_le_of_one_lt {Ψ : ℝ → ℝ} (hΨ1 : ∀ u, 1 ≤ u → 1 ≤ Ψ u)
    (hΨ : Tendsto (fun u ↦ Real.log (Ψ u) / Real.log u) atTop atTop) (p : ℝ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u, u₀ ≤ u → u ^ p ≤ Ψ u := by
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (hΨ.eventually_ge_atTop p)
  refine ⟨max u₁ 2, by linarith [le_max_right u₁ 2], fun u hu ↦ ?_⟩
  have hu2 : 2 ≤ u := le_of_max_le_right hu
  have h1 := hu₁ u (le_of_max_le_left hu)
  rw [le_div_iff₀ (Real.log_pos (by linarith))] at h1
  rw [Real.rpow_def_of_pos (by linarith), mul_comm,
    ← Real.le_log_iff_exp_le (by linarith [hΨ1 u (by linarith)])]
  exact h1

/-- Bounds with every exponent `s > s₀`, uniform over an index `i`, give one bound with an exponent
`s₀ + δ_ℓ`, where `δ_ℓ → 0`. -/
lemma exists_tendsto_exponent {K : ℕ} (g : Grid K) {ι : Type*} {F : ℕ → ι → ℝ} {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (h : ∀ s, s₀ < s → ∃ C : ℝ, ∀ ℓ, 1 ≤ ℓ → ∀ i, F ℓ i ≤ C * (g.t ℓ : ℝ) ^ s) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ ℓ, 1 ≤ ℓ → ∀ i, F ℓ i ≤ (g.t ℓ : ℝ) ^ (s₀ + δ ℓ) := by
  set M : ℕ → ℝ := fun ℓ ↦ max 1 (⨆ i, F ℓ i)
  have hM1 : ∀ ℓ, 1 ≤ M ℓ := fun ℓ ↦ le_max_left _ _
  have hFM : ∀ ℓ, 1 ≤ ℓ → ∀ i, F ℓ i ≤ M ℓ := fun ℓ hℓ i ↦ by
    obtain ⟨C, hC⟩ := h (s₀ + 1) (by linarith)
    exact (le_ciSup (f := F ℓ) ⟨_, by rintro _ ⟨j, rfl⟩; exact hC ℓ hℓ j⟩ i).trans
      (le_max_right _ _)
  refine ⟨fun ℓ ↦ max 0 (Real.log (M ℓ) / Real.log (g.t ℓ) - s₀), ?_, fun ℓ hℓ i ↦ ?_⟩
  · refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨C, hC⟩ := h (s₀ + ε / 4) (by linarith)
    obtain ⟨m, hm⟩ := eventually_atTop.1
      (g.tendsto_logEnd_atTop.eventually_ge_atTop (Real.log (max C 1) / (ε / 4)))
    refine ⟨max m 1, fun ℓ hℓ ↦ ?_⟩
    have hℓ1 : 1 ≤ ℓ := le_of_max_le_right hℓ
    have ht : (0 : ℝ) < g.t ℓ := g.t_pos hℓ1
    have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ1
    have h1 : Real.log (max C 1) ≤ ε / 4 * Real.log (g.t ℓ) :=
      (div_le_iff₀' (by positivity)).1 (hm ℓ (le_of_max_le_left hℓ))
    have hB : 1 ≤ max C 1 * (g.t ℓ : ℝ) ^ (s₀ + ε / 4) :=
      one_le_mul_of_one_le_of_one_le (le_max_right _ _)
        (Real.one_le_rpow (by exact_mod_cast (g.two_le_t hℓ1).trans' one_le_two) (by positivity))
    have h2 : M ℓ ≤ max C 1 * (g.t ℓ : ℝ) ^ (s₀ + ε / 4) :=
      max_le hB (Real.iSup_le (fun i ↦ (hC ℓ hℓ1 i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by linarith))
    have h3 : Real.log (M ℓ) ≤ (s₀ + ε / 2) * Real.log (g.t ℓ) := by
      refine (Real.log_le_log (by linarith [hM1 ℓ]) h2).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ht]
      linarith
    have h4 : Real.log (M ℓ) / Real.log (g.t ℓ) ≤ s₀ + ε / 2 := (div_le_iff₀ hL).2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hε (by linarith)
  · have ht : (0 : ℝ) < g.t ℓ := g.t_pos hℓ
    have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
    refine (hFM ℓ hℓ i).trans ?_
    rw [Real.rpow_def_of_pos ht, ← Real.log_le_iff_le_exp (by linarith [hM1 ℓ])]
    have h1 := le_max_right 0 (Real.log (M ℓ) / Real.log (g.t ℓ) - s₀)
    calc Real.log (M ℓ) = Real.log (g.t ℓ) * (Real.log (M ℓ) / Real.log (g.t ℓ)) := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- [INC-P015, proof of Theorem `thm:boundary`, Step 4] The worst-case regret for a sequence of
pairs: if the two claims of Lemma `lem:onestep` hold from the rank `ℓ₁` on, the second one with
the exponent `a + δ_i`, `δ_i → 0`, then the regret is at most a constant times `t_ℓ ^ s`, for
every `s > a / x`. -/
lemma exists_regret_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x))
    {β ω : ℕ → ℝ} (hs : NAP.IsSchedule x β ω) {ℓ₁ : ℕ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hone : ∀ i, ℓ₁ ≤ i → ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ),
      (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ i, μ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
      (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i)) ∧
        ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (i + 1)) ω' ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 *
              (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t i) ω') +
            Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
              (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                (ω (max (i - 1) 1) - ω i) / 4 + δ i))
    (hω : Tendsto ω atTop (𝓝 0)) {s : ℝ} (hs' : 1 - 1 / (2 * x) < s) :
    ∃ C : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ),
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
        ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          C * (g.t ℓ : ℝ) ^ s := by
  have hx0 : 0 < x := by linarith
  have ha : (x - 1 / 2) / x = 1 - 1 / (2 * x) := by field_simp
  obtain ⟨s', hs1, hs2⟩ := exists_between hs'
  rw [← ha] at hs1
  have hs0 : 0 < s' := lt_of_le_of_lt (div_nonneg (by linarith) hx0.le) hs1
  -- the exponent of `t_i`
  have hω1 : Tendsto (fun i ↦ ω (max (i - 1) 1)) atTop (𝓝 0) :=
    hω.comp (tendsto_atTop_mono (fun i ↦ le_max_left (i - 1) 1) (tendsto_sub_atTop_nat 1))
  have hδ' : Tendsto (fun i ↦ ω (max (i - 1) 1) / 8 + (ω (max (i - 1) 1) - ω i) / 4 + δ i) atTop
      (𝓝 0) := by
    simpa using ((hω1.div_const 8).add ((hω1.sub hω).div_const 4)).add hδ
  obtain ⟨m, hm⟩ := exists_rpow_le_rpow_succ hg ((div_lt_iff₀ hx0).1 hs1) hδ'
  set ℓ₀ := max (max ℓ₁ m) 1
  have hℓ₀ : 1 ≤ ℓ₀ := le_max_right _ _
  obtain ⟨_, hunroll⟩ := unroll_batches hK hx g hg hℓ₀
  obtain ⟨C, hC⟩ := exists_integral_unrolled_le hK hx g hg hℓ₀
  obtain ⟨D, hD⟩ := exists_exp_log_log_sq_le_rpow g C (sub_pos.2 hs2)
  refine ⟨Fintype.card α * max D (g.t ℓ₀), fun ℓ hℓ e μ hμ ↦ ?_⟩
  have ht : (1 : ℝ) ≤ g.t ℓ := by exact_mod_cast (g.two_le_t hℓ).trans' one_le_two
  have hmax : 0 ≤ max D (g.t ℓ₀) := (Nat.cast_nonneg _).trans (le_max_right _ _)
  suffices h : ∀ c, ((⨆ b, μ b) - μ c) * ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
      ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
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
      hone i (by simp only [ℓ₀, max_le_iff] at hi; exact hi.1.1) e μ hμ c hc
    have h4 := (hunroll e _ _ hs μ hμ c hc (fun i hi ↦ (hae i hi).mono fun _ h ↦ h.1) ℓ h).2.2.2 δ
      fun i hi ↦ (hae i hi).mono fun _ h ↦ h.2
    rw [← integral_const_mul]
    refine ((hC ℓ h).2 e _ _ hs μ hμ _ (fun i ↦ (g.t i : ℝ) ^ (x - 1 / 2 +
        ω (max (i - 1) 1) / 8 + (ω (max (i - 1) 1) - ω i) / 4 + δ i)) ((g.t ℓ : ℝ) ^ s')
      (fun ω' ↦ mul_nonneg hΔ.le (Nat.cast_nonneg _))
      (Real.one_le_rpow ht hs0.le) (fun i hi ↦ ⟨by positivity, ?_⟩) h4).trans ?_
    · have hi' := Finset.mem_Ico.1 hi
      have h5 := hm i (by have := hi'.1; simp only [ℓ₀, max_le_iff] at this; exact this.1.2)
      rw [← add_assoc, ← add_assoc] at h5
      exact h5.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (g.t_le_t hi'.2) hs0.le)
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
          simpa using P014.integral_pullCount_le_add (nap e g β ω)
            (meanBandit (gaussianReal 0 1) μ) c (Nat.zero_le (g.t ℓ))
      _ ≤ max D (g.t ℓ₀) * 1 := by
          rw [one_mul, mul_one]
          exact (g.t_le_t h).trans (le_max_right _ _)
      _ ≤ _ := by
          gcongr
          exact Real.one_le_rpow ht (hs0.trans hs2).le

/-- [INC-P015, Theorem `thm:boundary`(ii)] The constant `x²` with a superpolynomial remainder. -/
theorem boundary_superpolynomial {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {Ψ : ℝ → ℝ} (hΨ1 : ∀ u, 1 ≤ u → 1 ≤ Ψ u)
    (hΨ : Tendsto (fun u ↦ Real.log (Ψ u) / Real.log u) atTop atTop) :
    ∃ b w : ℕ → ℝ, (∀ ℓ, 1 ≤ ℓ → 1 < b ℓ ∧ w ℓ ∈ Set.Ioc 0 1) ∧
      ∃ (C : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (nhds 0) ∧
        ∀ e : Fin (Fintype.card α) ≃ α, IsBatched (nap e g b w) g ∧
          ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) →
            (∀ c, μ c < ⨆ b, μ b →
              Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
                ∂(trajMeasure (nap e g b w) (Environment.bandit
                  (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
                (nhds (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2)) ∧
              ∀ ℓ : ℕ, 1 ≤ ℓ →
                ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (nap e g b w)
                  (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
                  Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) *
                    Ψ (1 / ((⨆ b, μ b) - μ c))) ∧
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
                ∂(trajMeasure (nap e g b w)
                  (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
                (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + δ ℓ) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 1 / 2 := by linarith
  -- the pairs
  set B := 2 * x ^ 2 / (x - 1 / 2) with hB
  have hBx : 2 * x ≤ B := by
    rw [hB, le_div_iff₀ hx2]
    nlinarith
  have hB0 : 0 < B := by linarith
  have hk : ∀ k : ℕ, (1 : ℝ) ≤ k + 1 := fun k ↦ by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set bβ : ℕ → ℝ := fun k ↦ B * (k + 1) with hbβ
  set bω : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hbω
  have hβB : ∀ k, B ≤ bβ k := fun k ↦ le_mul_of_one_le_right hB0.le (hk k)
  have hω : ∀ k : ℕ, bω k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦
    ⟨Nat.one_div_pos_of_nat, div_le_self zero_le_one (hk k)⟩
  have hsecond : ∀ k, (1 + bω k) * x ^ 2 / (x - 1 / 2) ≤ bβ k := fun k ↦ by
    refine le_trans ?_ (hβB k)
    rw [hB]
    gcongr
    linarith [(hω k).2]
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- the ranks
  choose u hu1 hu using fun k ↦ exists_rpow_le_of_one_lt hΨ1 hΨ (2 * bβ k)
  choose δ₁ hδ₁ M hM using fun k k' ↦ one_batch hK hx g hg (bβ k) (bω k) (bβ k') (bω k')
  choose R hR using fun k k' ↦ eventually_atTop.1
    ((tendsto_zero_iff_abs_tendsto_zero _).1 (hδ₁ k k') |>.eventually_le_const
      (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
  choose U hU using fun k ↦ eventually_atTop.1
    (g.tendsto_logEnd_atTop.eventually_ge_atTop (u k ^ (2 * bβ k)))
  have hrec : NAP.recPoint x ⊤ 0 = 1 / x ^ 2 := by simp [NAP.recPoint]
  have hτ : Tendsto (fun k : ℕ ↦ ((1 + x) / (B * x ^ 2) + 1 / x ^ 2) * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h1 := hlim.const_mul ((1 + x) / (B * x ^ 2) + 1 / x ^ 2)
    rwa [mul_zero] at h1
  obtain ⟨φ, hφm, hφ1, hφt, hφr, hs, ℓ₀, hℓ₀, h⟩ := exists_phase_limit hK hx g hg (bβ := bβ)
    (bω := bω) (fun i j hij ↦ by simp only [hbβ]; gcongr)
    (fun i j hij ↦ by simp only [hbω]; gcongr) hω
    (by simp only [hbβ, hbω]; norm_num; linarith) (b := ⊤) ENNReal.ofReal_lt_top
    (w := 0) ⟨le_rfl, zero_le_one⟩ le_top (by rw [hrec]; positivity) hτ
    (fun k z hz ↦ by
      have hβ0 : 0 < bβ k := hB0.trans_le (hβB k)
      have hv := (hω k).1
      simp only [NAP.recMap, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ0.le,
        ↓reduceIte]
      have h1 : 1 / bβ k * ((1 + bβ k) / ((1 + bω k) * x ^ 2) - x * z) - 1 / ((1 + 0) * x ^ 2) =
          1 / (bβ k * x ^ 2) * (1 / (1 + bω k)) - x * z / bβ k - bω k / (1 + bω k) / x ^ 2 := by
        field_simp
        ring
      have h2 : 1 / (bβ k * x ^ 2) * (1 / (1 + bω k)) ≤ 1 / (bβ k * x ^ 2) :=
        mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by linarith)]; linarith)
      have h3 : x * z / bβ k ≤ x * (1 / x ^ 2) / bβ k := by gcongr; exact hz.2
      have h4 : bω k / (1 + bω k) / x ^ 2 ≤ bω k / x ^ 2 := by
        gcongr
        exact div_le_self hv.le (by linarith)
      have h5 : ((1 + x) / (B * x ^ 2) + 1 / x ^ 2) * (1 / ((k : ℝ) + 1)) =
          1 / (bβ k * x ^ 2) + x * (1 / x ^ 2) / bβ k + bω k / x ^ 2 := by
        simp only [hbβ, hbω]
        field_simp
      have h6 : 0 ≤ 1 / (bβ k * x ^ 2) * (1 / (1 + bω k)) := by positivity
      have h7 : 0 ≤ x * z / bβ k := div_nonneg (mul_nonneg hx0.le hz.1) hβ0.le
      have h8 : 0 ≤ bω k / (1 + bω k) / x ^ 2 := by positivity
      have h9 : 0 ≤ 1 / (bβ k * x ^ 2) := by positivity
      rw [h1, h5, abs_le]
      constructor <;> linarith)
    fun k ↦ max (U k) (max (max (M k (k - 1)) (M k k)) (max (R k (k - 1)) (R k k)))
  simp only [max_le_iff] at hφr
  -- the index of the previous pair
  have hprev : ∀ i, φ (i - 1) = φ i - 1 ∨ φ (i - 1) = φ i := fun i ↦ by
    have h1 := hφm (Nat.sub_le i 1)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inr rfl
    · have h2 := hφ1 (i - 1)
      rw [Nat.sub_add_cancel hi] at h2
      omega
  have hMR : ∀ i, φ i ≠ 0 → M (φ i) (φ (i - 1)) ≤ i ∧ R (φ i) (φ (i - 1)) ≤ i := fun i hi ↦ by
    obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := hφr i hi
    rcases hprev i with h | h <;> rw [h]
    exacts [⟨h1, h3⟩, ⟨h2, h4⟩]
  -- the error of the second claim of Lemma `lem:onestep`
  have hδ : Tendsto (fun i ↦ δ₁ (φ i) (φ (i - 1)) i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlim.comp hφt)
    filter_upwards [hφt.eventually_ge_atTop 1] with i hi
    exact hR _ _ i (hMR i (by omega)).2
  have hωt : Tendsto (fun ℓ ↦ bω (φ ℓ)) atTop (𝓝 0) := hlim.comp hφt
  have hregret := fun s ↦ exists_regret_le (s := s) hK hx g hg hs (ℓ₁ := max (M 0 0) 2) hδ
    (fun i hi e μ hμ c hc ↦ by
      have hi1 : M (φ i) (φ (i - 1)) ≤ i := by
        by_cases h0 : φ i = 0
        · have h2 : φ (i - 1) = 0 := by have := hφm (Nat.sub_le i 1); omega
          rw [h0, h2]
          exact le_of_max_le_left hi
        · exact (hMR i h0).1
      have hi2 : max (i - 1) 1 = i - 1 := max_eq_left (by have := le_of_max_le_right hi; omega)
      rw [hi2]
      exact (hM _ _ i hi1 e _ _ hs rfl rfl rfl rfl μ hμ c hc).mono fun _ h ↦
        ⟨h.1, h.2 (hsecond _)⟩) hωt
  have hs₀ : 0 ≤ 1 - 1 / (2 * x) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  obtain ⟨δ, hδ0, hδ'⟩ := exists_tendsto_exponent g
    (ι := (Fin (Fintype.card α) ≃ α) × {μ : α → ℝ // ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1})
    (F := fun ℓ p ↦ ∑ c, ((⨆ b, p.2.val b) - p.2.val c) *
      ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (nap p.1 g _ _)
        (Environment.bandit (meanBandit (gaussianReal 0 1) p.2.val)))) hs₀ fun s hs' ↦ by
      obtain ⟨C, hC⟩ := hregret s hs'
      exact ⟨C, fun ℓ hℓ p ↦ hC ℓ hℓ p.1 p.2.val p.2.property⟩
  obtain ⟨C, hC⟩ := exists_integral_count_le hK hx g hg hℓ₀
  set D := u 0 ^ (2 * bβ 0)
  have hD : 0 ≤ D := Real.rpow_nonneg (by linarith [hu1 0]) _
  refine ⟨_, _, fun ℓ _ ↦ ⟨by linarith [hβB (φ ℓ)], hω (φ ℓ)⟩, C + (D + 1), δ, hδ0, fun e ↦
    ⟨isBatched_nap e g _ _, fun μ hμ ↦ ⟨fun c hc ↦ ⟨?_, fun ℓ hℓ ↦ ?_⟩, fun ℓ hℓ ↦
      hδ' ℓ hℓ (e, ⟨μ, hμ⟩)⟩⟩⟩
  · have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
    convert (h e μ hμ c hc).2 using 2
    rw [hrec]
    field_simp
  · have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
    have hΔ1 : (⨆ b, μ b) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
    refine (hC e _ _ hs (fun i ↦ hB0.le.trans (hβB _)) μ hμ c hc (h e μ hμ c hc).1 ℓ hℓ).trans ?_
    set Δ := (⨆ b, μ b) - μ c
    set k := φ (ℓ - 1) with hkdef
    have hU1 : 1 ≤ 1 / Δ := (one_le_div hΔ).2 hΔ1
    have hv := one_le_log_log g hℓ
    set v := Real.log (Real.log (16 * g.t ℓ)) with hvdef
    have hv2 : v ≤ v ^ 2 := by nlinarith
    have hLpos : 0 < Real.log (16 * g.t ℓ) := (Real.exp_pos 1).trans_le (exp_one_le_log g hℓ)
    have hΔu : Δ ^ (-2 * bβ k) = (1 / Δ) ^ (2 * bβ k) := by
      rw [one_div, Real.inv_rpow hΔ.le, ← Real.rpow_neg hΔ.le, neg_mul]
    have key : Δ ^ (-2 * bβ k) ≤ Real.exp ((D + 1) * v ^ 2) * Ψ (1 / Δ) := by
      have hE : 1 ≤ Real.exp ((D + 1) * v ^ 2) := Real.one_le_exp (by positivity)
      rw [hΔu]
      rcases le_total (u k) (1 / Δ) with h1 | h1
      · exact (hu k _ h1).trans
          (le_mul_of_one_le_left (zero_le_one.trans (hΨ1 _ hU1)) hE)
      · refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (hΨ1 _ hU1))
        have h2 : (1 / Δ) ^ (2 * bβ k) ≤ u k ^ (2 * bβ k) :=
          Real.rpow_le_rpow (by linarith) h1 (by linarith [hβB k])
        refine h2.trans ?_
        by_cases h0 : k = 0
        · rw [h0]
          have h3 := Real.add_one_le_exp ((D + 1) * v ^ 2)
          nlinarith
        · have h3 : u k ^ (2 * bβ k) ≤ Real.log (g.t (ℓ - 1)) :=
            hU k (ℓ - 1) (hφr (ℓ - 1) h0).1
          have h4 : Real.log (g.t (ℓ - 1)) ≤ Real.log (g.t ℓ) :=
            g.logEnd_monotone (Nat.sub_le ℓ 1)
          have h5 : Real.log (g.t ℓ) ≤ Real.log (16 * g.t ℓ) :=
            Real.log_le_log (g.t_pos hℓ) (by linarith [g.t_pos hℓ])
          refine (h3.trans (h4.trans h5)).trans ?_
          rw [← Real.log_le_iff_le_exp hLpos]
          nlinarith
    calc Δ ^ (-2 * bβ k) * Real.exp (C * v ^ 2)
        ≤ Real.exp ((D + 1) * v ^ 2) * Ψ (1 / Δ) * Real.exp (C * v ^ 2) := by gcongr
      _ = Real.exp ((C + (D + 1)) * v ^ 2) * Ψ (1 / Δ) := by
          rw [add_mul C, Real.exp_add]
          ring

end Incognita.P015
