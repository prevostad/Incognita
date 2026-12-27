/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.NoiseCeiling
public import Mathlib.Analysis.ODE.DiscreteGronwall

/-! # P015, `lem:unroll`: unrolling the batches

Proof of the frozen statement `Incognita.Statements.P015.unroll_batches` [INC-P015, Lemma
`lem:unroll`].

* `le_prod_mul_add_sum`: the recursion `a_{i+1} ≤ f_i a_i + r_i` with factors `f_i ≥ 1`, unrolled.
* `exists_integral_unrolled_le`: the product of the factors is at most
  `exp(C (log log(16 t_ℓ))²)`, and so is the expectation of an unrolled bound, up to the largest
  coefficient: this is the proof of Lemma `lem:unroll`(ii) and (iii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- A recursion `a_{i+1} ≤ f_i a_i + r_i` with `f_i ≥ 1` and `r_i ≥ 0`, unrolled from `n₀`. -/
lemma le_prod_mul_add_sum {a f r : ℕ → ℝ} {n₀ : ℕ} {T : ℝ} (hf : ∀ i, n₀ ≤ i → 1 ≤ f i)
    (hr : ∀ i, n₀ ≤ i → 0 ≤ r i) (h : ∀ i, n₀ ≤ i → a (i + 1) ≤ f i * a i + r i) (h0 : a n₀ ≤ T)
    {n : ℕ} (hn : n₀ ≤ n) :
    a n ≤ (∏ i ∈ Finset.Ico n₀ n, f i) * (T + ∑ i ∈ Finset.Ico n₀ n, r i) := by
  have hf0 : ∀ i, n₀ ≤ i → 0 ≤ f i := fun i hi ↦ zero_le_one.trans (hf i hi)
  refine (discrete_gronwall_prod_general h hf0 hn).trans ?_
  rw [mul_add, mul_comm _ T, Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right h0 (Finset.prod_nonneg fun i hi ↦
    hf0 i (Finset.mem_Ico.1 hi).1)) (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk' := Finset.mem_Ico.1 hk
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hr k hk'.1)
  exact Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.Ico_subset_Ico_left (hk'.1.trans (Nat.le_succ k)))
    (fun i hi ↦ hf0 i (by have := Finset.mem_Ico.1 hi; omega))
    fun i hi _ ↦ hf i (Finset.mem_Ico.1 hi).1

section Factor

variable {K : ℕ} (g : Grid K)

lemma one_le_factor (i : ℕ) : 1 ≤ 3 * Real.log (2 * g.t (i + 1)) ^ 2 := by
  have h2 : (2 : ℝ) ≤ g.t (i + 1) := by exact_mod_cast g.two_le_t (by omega)
  have h1 : Real.log (2 ^ 2) ≤ Real.log (2 * g.t (i + 1)) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  nlinarith [Real.log_two_gt_d9]

/-- A factor of the product is at most `(log(16 t_ℓ))⁴ = exp(4 log log(16 t_ℓ))`. -/
lemma factor_le_exp {i ℓ : ℕ} (hi : i < ℓ) :
    3 * Real.log (2 * g.t (i + 1)) ^ 2 ≤ Real.exp (4 * Real.log (Real.log (16 * g.t ℓ))) := by
  have hℓ : 1 ≤ ℓ := by omega
  have hL := exp_one_le_log g hℓ
  have hL0 := (Real.exp_pos 1).trans_le hL
  have h2 : (2 : ℝ) ≤ g.t (i + 1) := by exact_mod_cast g.two_le_t (by omega)
  have h1 : Real.log (2 * g.t (i + 1)) ≤ Real.log (16 * g.t ℓ) :=
    Real.log_le_log (by linarith) (by linarith [g.t_le_t (show i + 1 ≤ ℓ by omega)])
  have h3 : 0 ≤ Real.log (2 * g.t (i + 1)) := Real.log_nonneg (by linarith)
  have h4 : Real.exp (4 * Real.log (Real.log (16 * g.t ℓ))) = Real.log (16 * g.t ℓ) ^ 4 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hL0]
    norm_cast
  rw [h4]
  have h5 : 3 ≤ Real.log (16 * g.t ℓ) ^ 2 := by
    nlinarith [Real.exp_one_gt_d9]
  calc 3 * Real.log (2 * g.t (i + 1)) ^ 2
      ≤ Real.log (16 * g.t ℓ) ^ 2 * Real.log (16 * g.t ℓ) ^ 2 := by gcongr
    _ = _ := by ring

end Factor

/-- [INC-P015, Lemma `lem:unroll`(ii) and the proof of (iii)] The product of the factors, and the
expectation of an unrolled bound whose coefficients `c_i` are at most `D`. -/
lemma exists_integral_unrolled_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x)) {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) :
    ∃ C : ℝ, ∀ ℓ, ℓ₀ < ℓ →
      (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) ≤
        Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (F : (ℕ → Round Unit α ℝ) → ℝ) (c : ℕ → ℝ) (D : ℝ), 0 ≤ F → 1 ≤ D →
      (∀ i ∈ Finset.Ico ℓ₀ ℓ, 0 ≤ c i ∧ c i ≤ D) →
      (∀ᵐ ω' ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        F ω' ≤ (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
          (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ, Real.exp (min (NAP.information g i
            (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) * c i)) →
      ∫ ω', F ω' ∂(trajMeasure (nap e g β ω)
          (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        D * Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := exists_rank_le_log_log hx hg
  obtain ⟨C, hC⟩ := noise_ceiling_moment hK hx g hg
  have hT0 : (0 : ℝ) ≤ g.t ℓ₀ := Nat.cast_nonneg _
  refine ⟨4 * B + (g.t ℓ₀ + B + max C 0), fun ℓ hℓ ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hu := one_le_log_log g hℓ1
  have hBℓ := hB ℓ hℓ1
  have hmono : ∀ i ∈ Finset.Ico ℓ₀ ℓ,
      Real.log (Real.log (16 * g.t i)) ≤ Real.log (Real.log (16 * g.t ℓ)) ∧
        1 ≤ Real.log (Real.log (16 * g.t i)) := fun i hi ↦ by
    have hi' := Finset.mem_Ico.1 hi
    exact ⟨log_log_le_log_log g (by omega) hi'.2.le, one_le_log_log g (by omega)⟩
  set Q := ∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i _ ↦ by positivity
  set u := Real.log (Real.log (16 * g.t ℓ))
  have hQ : Q ≤ Real.exp (4 * B * u ^ 2) := by
    calc Q ≤ ∏ i ∈ Finset.Ico ℓ₀ ℓ, Real.exp (4 * u) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦
            factor_le_exp g (Finset.mem_Ico.1 hi).2
      _ = Real.exp ((ℓ - ℓ₀ : ℕ) * (4 * u)) := by
          rw [Finset.prod_const, Nat.card_Ico, Real.exp_natCast_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h1 : ((ℓ - ℓ₀ : ℕ) : ℝ) ≤ B * u :=
            (Nat.cast_le.2 (Nat.sub_le ℓ ℓ₀)).trans hBℓ
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * u)
          linarith
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  refine ⟨hQ.trans (Real.exp_le_exp.2 ?_), fun e β ω hs μ hμ F c D hF hD hc hFle ↦ ?_⟩
  · have : 0 ≤ (g.t ℓ₀ + B + max C 0) * u ^ 2 := by positivity
    linarith
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  let E : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun i ω' ↦
    Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i))
  have hEi : ∀ i, Integrable (E i) P := fun i ↦ by
    refine Integrable.of_bound (C := Real.exp (NAP.ceiling g (ω i) i))
      ((measurable_information_hist g i μ).min measurable_const).exp.aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (min_le_right _ _)
  have hsum : Integrable (fun ω' ↦ ∑ i ∈ Finset.Ico ℓ₀ ℓ, E i ω' * c i) P :=
    integrable_finsetSum _ fun i _ ↦ (hEi i).mul_const _
  -- the expectation of one term
  have hterm : ∀ i ∈ Finset.Ico ℓ₀ ℓ, (∫ ω', E i ω' ∂P) * c i ≤
      Real.exp (max C 0 * u ^ 2) * D := fun i hi ↦ by
    have h1 := (Finset.mem_Ico.1 hi).1
    refine mul_le_mul ((hC e β ω hs μ hμ i (by omega)).trans (Real.exp_le_exp.2 ?_)) (hc i hi).2
      (hc i hi).1 (Real.exp_pos _).le
    have h2 := hmono i hi
    have h3 : 0 ≤ Real.log (Real.log (16 * g.t i)) := by linarith
    gcongr
    · exact le_max_left _ _
    · exact h2.1
  have hexp1 : 1 ≤ Real.exp (max C 0 * u ^ 2) := Real.one_le_exp (by positivity)
  calc ∫ ω', F ω' ∂P
      ≤ ∫ ω', Q * (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ, E i ω' * c i) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ hF)
          (((integrable_const _).add hsum).const_mul _) hFle
    _ = Q * (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ, (∫ ω', E i ω' ∂P) * c i) := by
        rw [integral_const_mul, integral_add (integrable_const _) hsum,
          integral_finsetSum _ fun i _ ↦ (hEi i).mul_const _]
        simp [integral_mul_const]
    _ ≤ Q * (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ, Real.exp (max C 0 * u ^ 2) * D) := by
        exact mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum hterm) _) hQ0
    _ ≤ Q * (D * (Real.exp (max C 0 * u ^ 2) * ((g.t ℓ₀ + B) * u ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ0
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h1 : ((ℓ - ℓ₀ : ℕ) : ℝ) ≤ B * u ^ 2 :=
          ((Nat.cast_le.2 (Nat.sub_le ℓ ℓ₀)).trans hBℓ).trans (by nlinarith)
        have h2 : (1 : ℝ) ≤ Real.exp (max C 0 * u ^ 2) * D :=
          one_le_mul_of_one_le_of_one_le hexp1 hD
        have h3 : (g.t ℓ₀ : ℝ) ≤ g.t ℓ₀ * u ^ 2 := le_mul_of_one_le_right hT0 hu2
        have h4 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans h2)
        have h5 := mul_le_mul h3 h2 zero_le_one (by positivity)
        linarith
    _ ≤ Real.exp (4 * B * u ^ 2) * (D * (Real.exp (max C 0 * u ^ 2) *
          Real.exp ((g.t ℓ₀ + B) * u ^ 2))) := by
        gcongr
        linarith [Real.add_one_le_exp ((g.t ℓ₀ + B) * u ^ 2)]
    _ = D * Real.exp ((4 * B + (g.t ℓ₀ + B + max C 0)) * u ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- [INC-P015, Lemma `lem:unroll`] Unrolling the batches. -/
theorem unroll_batches {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ i, μ i →
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) →
      ∀ ℓ, ℓ₀ < ℓ →
        (∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
          (pullCount IT.action c (g.t ℓ) ω' : ℝ) ≤
            (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
              (g.t ℓ₀ + ((⨆ i, μ i) - μ c) ^ (-2 * β (ℓ - 1)) * ∑ i ∈ Finset.Ico ℓ₀ ℓ,
                Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                    (NAP.ceiling g (ω i) i)) *
                  (g.t i : ℝ) ^ (-NAP.driftRate x (β (ℓ - 1)) (ω (ℓ - 1))))) ∧
        (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) ≤
          Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ∧
        ∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
          ((⨆ i, μ i) - μ c) ^ (-2 * β (ℓ - 1)) *
            Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) ∧
        ∀ δ : ℕ → ℝ,
          (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
            ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (i + 1)) ω' ≤
              3 * Real.log (2 * g.t (i + 1)) ^ 2 *
                  (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t i) ω') +
                Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                    (NAP.ceiling g (ω i) i)) *
                  (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                  (ω (max (i - 1) 1) - ω i) / 4 + δ i)) →
          ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
            ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t ℓ) ω' ≤
              (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
                (g.t ℓ₀ + ∑ i ∈ Finset.Ico ℓ₀ ℓ,
                  Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                      (NAP.ceiling g (ω i) i)) *
                    (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                  (ω (max (i - 1) 1) - ω i) / 4 + δ i)) := by
  obtain ⟨C, hC⟩ := exists_integral_unrolled_le hK hx g hg hℓ₀
  refine ⟨C, fun e β ω hs μ hμ c hc h1 ℓ hℓ ↦ ?_⟩
  obtain ⟨hprod, hint⟩ := hC ℓ hℓ
  have hΔ : 0 < (⨆ i, μ i) - μ c := sub_pos.2 hc
  have hΔ1 : (⨆ i, μ i) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
  set Δ := (⨆ i, μ i) - μ c
  have hβ0 : ∀ i, 1 ≤ i → 0 < β i := fun i hi ↦ by
    have h2 := hs.mul_le (by linarith) hi
    have h3 := hs.margin_pos i hi
    exact lt_of_lt_of_le (by positivity) h2
  have hcount : ∀ ω' : ℕ → Round Unit α ℝ, (pullCount IT.action c (g.t ℓ₀) ω' : ℝ) ≤ g.t ℓ₀ :=
    fun ω' ↦ by exact_mod_cast pullCount_le c _ ω'
  have ht : ∀ i ∈ Finset.Ico ℓ₀ ℓ, (1 : ℝ) ≤ g.t i := fun i hi ↦ by
    have h2 := g.two_le_t (hℓ₀.trans (Finset.mem_Ico.1 hi).1)
    exact_mod_cast (by omega : 1 ≤ g.t i)
  have hγ : 0 ≤ NAP.driftRate x (β (ℓ - 1)) (ω (ℓ - 1)) := by
    have h2 := hβ0 (ℓ - 1) (by omega)
    have h3 := hs.margin_pos (ℓ - 1) (by omega)
    rw [NAP.driftRate]
    positivity
  have hi : ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
      (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
      (pullCount IT.action c (g.t ℓ) ω' : ℝ) ≤
        (∏ i ∈ Finset.Ico ℓ₀ ℓ, 3 * Real.log (2 * g.t (i + 1)) ^ 2) *
          (g.t ℓ₀ + Δ ^ (-2 * β (ℓ - 1)) * ∑ i ∈ Finset.Ico ℓ₀ ℓ,
            Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
              (g.t i : ℝ) ^ (-NAP.driftRate x (β (ℓ - 1)) (ω (ℓ - 1)))) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h1 i)] with ω' h
    refine (le_prod_mul_add_sum (a := fun i ↦ (pullCount IT.action c (g.t i) ω' : ℝ))
      (fun i _ ↦ one_le_factor g i) (fun i _ ↦ by positivity) h (hcount ω') hℓ.le).trans ?_
    rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _)
      (Finset.prod_nonneg fun i _ ↦ by positivity)
    have hi' := Finset.mem_Ico.1 hi
    have hb := hs.degree_mono i (ℓ - 1) (by omega) (by omega)
    have hw := hs.margin_anti i (ℓ - 1) (by omega) (by omega)
    have hbi := hβ0 i (by omega)
    have hwi := (hs.margin_pos i (by omega)).le
    rw [mul_assoc]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (ht i hi) (neg_le_neg ?_))
        (Real.exp_pos _).le) (by positivity) (by positivity)
    rw [NAP.driftRate, NAP.driftRate]
    gcongr
  refine ⟨hi, hprod, ?_, fun δ h2 ↦ ?_⟩
  · refine hint e β ω hs μ hμ (fun ω' ↦ (pullCount IT.action c (g.t ℓ) ω' : ℝ))
      (fun i ↦ Δ ^ (-2 * β (ℓ - 1)) * (g.t i : ℝ) ^ (-NAP.driftRate x (β (ℓ - 1)) (ω (ℓ - 1)))) _
      (fun ω' ↦ Nat.cast_nonneg _)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΔ hΔ1
        (by linarith [hβ0 (ℓ - 1) (by omega)]))
      (fun i hi ↦ ⟨by positivity, mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (ht i hi) (by linarith))⟩) ?_
    filter_upwards [hi] with ω' h
    refine h.trans_eq ?_
    rw [Finset.mul_sum]
    simp only [mul_left_comm]
  · filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h2 i)] with ω' h
    exact le_prod_mul_add_sum (a := fun i ↦ Δ * (pullCount IT.action c (g.t i) ω' : ℝ))
      (fun i _ ↦ one_le_factor g i) (fun i _ ↦ by positivity) h
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) hΔ1).trans (hcount ω')) hℓ.le

end Incognita.P015
