/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferAlloc
public import Incognita.P001.TransferExpFamily
public import Incognita.P001.TransferLikelihood
public import Incognita.P001.TransferStack
public import Incognita.P001.SimulatedPolicy
public import Incognita.P001.RiskContinuous
public import Incognita.P001.TransferContinuous

/-! # P001, `thm:lowEF`: the coupling, and the proof of the theorem

The assembly of the proof of the frozen statement `Incognita.Statements.P001.transfer_expFamily`
[INC-P001, Theorem `thm:lowEF`]: Step 7 on a strong model, from the embedded stack of Step 1
(`exists_embedded_stack`), the simulated policy of Step 2 (`simulated_isLimitPolicy`), the regret
formula of Step 3 (`integral_regret_eq_sum_gap_mul_lintegral_stack`), the allocations of Step 5
(`sum_abs_simAlloc_one_sub_le`) and the likelihood ratios of Step 6.

## Main statements

* `expFamily_standardized`: the law `ν̄` of `(X - μ₀)/σ`, `X ∼ ν_{θ₀}`, has mean `0`, variance
  `1` and a finite fourth moment, and `μ₀ + σ Y ∼ ν_{θ₀}` for `Y ∼ ν̄`.
* `lintegral_sq_exp_gaussian_eq`: `E_0[M_h²] = e^{|h|²}` on a strong model.
* `abs_sum_lintegral_sub_risk_le`: Step 7 on a strong model, `|𝓔_h| ≤ ε_T`.
* `ae_prod_rnDeriv_stack_eq`, `lintegral_sq_exp_stack_le`: the likelihood ratio `L_h` on the
  embedded stack and `E[L_h²] ≤ e^{2KH²}`.
* `transfer_expFamily`: the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Standardized

variable {ρ : Measure ℝ} {θ₀ μ₀ σ : ℝ}

/-- **The standardized law** (Step 1 of the proof of [INC-P001, Theorem `thm:lowEF`]): for
`θ₀ ∈ int Θ`, `μ₀ = ψ'(θ₀)` and `σ = ψ''(θ₀)^{1/2} > 0`, the law `ν̄` of `(X - μ₀)/σ` for
`X ∼ ν_{θ₀}` is a probability with mean `0`, variance `1` and a finite fourth moment, and the law
of `μ₀ + σ Y` for `Y ∼ ν̄` is `ν_{θ₀}`. -/
lemma expFamily_standardized [NeZero ρ] (hθ₀ : θ₀ ∈ interior (integrableExpSet id ρ))
    (hμ₀ : μ₀ = deriv (cgf id ρ) θ₀) (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) :
    IsProbabilityMeasure ((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ) ∧
      ∫ y, y ∂((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ) = 0 ∧
      ∫ y, y ^ 2 ∂((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ) = 1 ∧
      Integrable (fun y ↦ y ^ 4) ((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ) ∧
      ((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ).map (fun y ↦ μ₀ + σ * y) =
        ρ.expFamily id θ₀ := by
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) :=
    Measure.isProbabilityMeasure_expFamily (interior_subset hθ₀)
  have hf : Measurable fun x : ℝ ↦ (x - μ₀) / σ := by fun_prop
  have hint : Integrable id (ρ.expFamily id θ₀) := Measure.integrable_expFamily hθ₀
  have hmean : ∫ x, x ∂(ρ.expFamily id θ₀) = μ₀ := by
    rw [hμ₀, ← Measure.integral_expFamily hθ₀]
    rfl
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 this, ?_, ?_, ?_, ?_⟩
  · rw [integral_map hf.aemeasurable (by fun_prop), integral_div,
      integral_sub (f := fun x ↦ x) hint (integrable_const μ₀), hmean, integral_const]
    simp
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    have hvar := Measure.variance_expFamily (T := id) hθ₀
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id] at hvar
    rw [hmean] at hvar
    simp_rw [div_pow]
    rw [integral_div, hvar, ← hσ2, div_self (pow_pos hσ 2).ne']
  · rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
    have h4 : MemLp (fun x : ℝ ↦ σ⁻¹ * (x - μ₀)) ((4 : ℕ) : ℝ≥0∞) (ρ.expFamily id θ₀) := by
      have := MemLp.const_mul (MemLp.sub (Measure.memLp_expFamily hθ₀ 4) (memLp_const μ₀)) σ⁻¹
      exact_mod_cast this
    refine (h4.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x ↦ ?_)
    change ‖σ⁻¹ * (x - μ₀)‖ ^ 4 = ((x - μ₀) / σ) ^ 4
    rw [Real.norm_eq_abs, Even.pow_abs (by decide), div_eq_inv_mul]
  · rw [Measure.map_map (by fun_prop) hf]
    convert Measure.map_id
    funext x
    simp only [Function.comp_apply, id]
    field_simp
    ring

end Standardized

section Gaussian

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **The second moment of the Cameron–Martin density** (Step 6 of the proof of
[INC-P001, Theorem `thm:lowEF`]): on a strong model, `M_h = ∏_k exp(h_k Y_k(1) - h_k²/2)` has
`E_0[M_h²] = e^{|h|²}`. -/
lemma lintegral_sq_exp_gaussian_eq (hM : IsStrongModel α P U Y) (h : α → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P =
      ENNReal.ofReal (Real.exp (∑ k, h k ^ 2)) := by
  have h1 := lintegral_exp_cell_eq_one hM (fun k ↦ 2 * h k) fun _ ↦ 1
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, h k ^ 2)) * ENNReal.ofReal (Real.exp
          (∑ k, 2 * h k * Y ω k ((fun _ ↦ 1 : α → ℝ≥0) k) -
            (∑ k, (2 * h k) ^ 2 * (((fun _ ↦ 1 : α → ℝ≥0) k : ℝ≥0) : ℝ)) / 2)) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_natCast_mul]
        congr 2
        simp only [NNReal.coe_one, mul_one, Finset.mul_sum, Finset.sum_div,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ENNReal.ofReal (Real.exp (∑ k, h k ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]

end Gaussian

section Stack

variable {α : Type*} {Ω : Type*} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)} {ϱ : α → ℕ → Ω → WithTop ℝ≥0}

/-- The simulated rewards of Definition `def:lowsim` are measurable when the marks are. -/
lemma measurable_simReward [MeasurableSpace Ω] (hU : Measurable U) (hY : Measurable Y)
    (hϱ : ∀ k j, Measurable (ϱ k j)) {z : ℝ × ℝ → ℝ} (hz : Measurable z)
    {u' : α → ℕ → ℝ → ℝ} (hu' : ∀ k j, Measurable (u' k j)) (T j : ℕ) (k : α) :
    Measurable fun ω ↦ simReward T U Y ϱ z u' ω j k := by
  have hYk : ∀ i, Measurable fun ω ↦ Y ω k (WithTop.untopD 0 (ϱ k i ω)) := fun i ↦
    continuous_eval.measurable.comp
      (((measurable_pi_apply k).comp hY).prodMk ((hϱ k i).untopD 0))
  unfold simReward
  exact Measurable.ite ((hϱ k (j + 1)) (measurableSet_singleton ⊤).compl)
    (hz.comp ((((hYk (j + 1)).sub (hYk j)).const_mul _).prodMk ((hu' k j).comp hU)))
    measurable_const

/-- **Telescoping** `(eq:low-sum)` (Step 1 of the proof of [INC-P001, Theorem `thm:lowEF`]): with
the reward map `z(y, u) = μ₀ + σ y`, when the marks `ϱ^k_j`, `j ≤ T`, are finite and `ϱ^k_0 = 0`,
`∑_{j < T} Z_{j,k} = T μ₀ + σ √T (Y_k(ϱ^k_T) - Y_k(0))`. -/
lemma sum_simReward_eq {T : ℕ} {μ₀ σ : ℝ} {ω : Ω} {k : α} (hϱ0 : ϱ k 0 ω = 0)
    (hF : ∀ j, j ≤ T → ϱ k j ω ≠ ⊤) :
    ∑ j : Fin T, simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j k =
      T * μ₀ + σ * Real.sqrt T * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 0) := by
  set f : ℕ → ℝ := fun i ↦ Y ω k (WithTop.untopD 0 (ϱ k i ω)) with hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j k)]
  have hj : ∀ j ∈ Finset.range T,
      simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j k =
        μ₀ + σ * Real.sqrt T * (f (j + 1) - f j) := fun j hj ↦ by
    simp only [simReward, ne_eq, hF (j + 1) (Finset.mem_range.1 hj), not_false_eq_true,
      ite_true, hf]
    ring
  rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp [hf, hϱ0]

end Stack

section Core

/-- `|∑_k c_k x_k - ∑_k c_k y_k| ≤ H ‖x - y‖₁` when `0 ≤ c_k ≤ 2H` and `∑ x = ∑ y` (the facts
`(eq:low-L)` on `φ_h`, used in Step 7 of the proof of [INC-P001, Theorem `thm:lowEF`]). -/
lemma abs_sum_mul_sub_sum_mul_le {ι : Type*} [Fintype ι] {c x y : ι → ℝ} {H : ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hcH : ∀ k, c k ≤ 2 * H) (hxy : ∑ k, x k = ∑ k, y k) :
    |∑ k, c k * x k - ∑ k, c k * y k| ≤ H * ∑ k, |x k - y k| := by
  have e : ∑ k, c k * x k - ∑ k, c k * y k = ∑ k, (c k - H) * (x k - y k) := by
    have h0 : ∑ k, H * (x k - y k) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxy, sub_self, mul_zero]
    have e' : ∑ k, (c k - H) * (x k - y k) =
        ∑ k, c k * (x k - y k) - ∑ k, H * (x k - y k) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [sub_mul]
    rw [e', h0, sub_zero, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hc0 k], by linarith [hcH k]⟩)
    (abs_nonneg _)

/-- The proportions `N_k(T)/T` of the pulls sum to `1`. -/
lemma sum_pullCount_div_eq_one {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [Nonempty α] [StandardBorelSpace α] (alg : Learning.Algorithm Unit α ℝ) {T : ℕ} (hT : 1 ≤ T)
    (x : Bandits.ArrayModel.ProbSpace α ℝ) :
    ∑ k, (Learning.pullCount (Bandits.ArrayModel.action alg) k T x : ℝ) / T = 1 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, div_eq_one_iff_eq hT0]
  exact_mod_cast Learning.sum_pullCount (A := Bandits.ArrayModel.action alg) (t := T) (ω := x)

/-- `ofReal (m x) = ofReal (m max(x, 0))` for `m ≥ 0`. -/
lemma ofReal_mul_max_zero {m x : ℝ} (hm : 0 ≤ m) :
    ENNReal.ofReal (m * x) = ENNReal.ofReal (m * max x 0) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
  · rw [max_eq_right hx, mul_zero, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm hx)]


/-- **The allocations are close** (Step 5 of the proof of [INC-P001, Theorem `thm:lowEF`], read on
`φ_h`): on the event that the marks are finite and the simulated allocation is an allocation, with
`|h_k| ≤ H`, `|φ_h(N(T)/T) - φ_h(τ(1))| ≤ 2H ∑_k max_{n ≤ T} |ϱ^k_n - n/T|` (with `φ_h(τ(1))`
truncated at `0`, which changes nothing on the allocations). -/
lemma abs_sum_pullCount_sub_loss_le {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [StandardBorelSpace α] {Ω : Type*} {T : ℕ} (hT : 1 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) (k₀ : α) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → unitInterval)
    (u' : α → ℕ → ℝ → ℝ) (ω : Ω) (hϱ0 : ∀ k, ϱ k 0 ω = 0)
    (hmono : ∀ k j, ϱ k j ω ≤ ϱ k (j + 1) ω) (hF : ∀ k j, ϱ k j ω ≠ ⊤)
    (hτ : (simRun T alg k₀ U Y ϱ z u₀ u' ω).2 ∈ allocations α) {h : α → ℝ} {H : ℝ}
    (hh : ∀ k, |h k| ≤ H) :
    |∑ k, ((⨆ i, h i) - h k) * ((Learning.pullCount (Bandits.ArrayModel.action alg) k T
        (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T) -
      max (loss α h (simRun T alg k₀ U Y ϱ z u₀ u' ω)) 0| ≤
      2 * H * ∑ k, ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T| := by
  have : Nonempty α := ⟨k₀⟩
  have hMH : ∀ k, (⨆ i, h i) - h k ≤ 2 * H := fun k ↦ by
    have h1 := abs_le.1 (abs_iSup_le hh)
    have h2 := abs_le.1 (hh k)
    linarith
  have hal := sum_abs_simAlloc_one_sub_le hT alg k₀ U Y ϱ z u₀ u' ω hϱ0
    (fun k j _ ↦ hmono k j) (fun k j _ ↦ hF k j)
  have hs1 : ∑ k, (simAlloc T alg k₀ U Y ϱ z u₀ u' ω) 1 k = 1 := by
    have := hτ.2.2 1
    exact this
  have hφ0 : 0 ≤ ∑ k, ((⨆ i, h i) - h k) * ((Learning.pullCount (Bandits.ArrayModel.action alg)
      k T (u₀ (U ω), simReward T U Y ϱ z u' ω) : ℝ) / T) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_iSup_nonneg h k) (by positivity)
  have hH : 0 ≤ H := (abs_nonneg _).trans (hh k₀)
  have e : loss α h (simRun T alg k₀ U Y ϱ z u₀ u' ω) =
      ∑ k, ((⨆ i, h i) - h k) * (simAlloc T alg k₀ U Y ϱ z u₀ u' ω) 1 k := rfl
  rw [← max_eq_left hφ0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [e]
  refine (abs_sum_mul_sub_sum_mul_le (fun k ↦ sub_iSup_nonneg h k) hMH
    (by rw [hs1, sum_pullCount_div_eq_one alg hT])).trans ?_
  rw [mul_comm 2 H, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦
    abs_sub_comm _ _) hal) hH

/-- **The log-likelihood ratios** (Step 6 of the proof of [INC-P001, Theorem `thm:lowEF`]): on the
event that the marks are finite and `Y_k(0) = 0`, with `δ_k σ √T = h_k`,
`log L_h - log M_h = ∑_k [h_k (Y_k(ϱ^k_T) - Y_k(1)) - (T (g_k - δ_k μ₀) - h_k²/2)]`, where
`log L_h = ∑_k ∑_{j < T} (δ_k Z_{j,k} - g_k)` and `log M_h = ∑_k (h_k Y_k(1) - h_k²/2)`. -/
lemma sum_log_likelihood_sub_eq {α : Type*} [Fintype α] {Ω : Type*} {T : ℕ} (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) {μ₀ σ : ℝ} {h δ g : α → ℝ}
    (hδ : ∀ k, δ k * (σ * Real.sqrt T) = h k) (ω : Ω) (hϱ0 : ∀ k, ϱ k 0 ω = 0)
    (hF : ∀ k j, ϱ k j ω ≠ ⊤) (hY0 : ∀ k, Y ω k 0 = 0) :
    ∑ l, ∑ j : Fin T, (δ l * simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j l -
        g l) - ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2) =
      ∑ k, (h k * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) -
        (T * (g k - δ k * μ₀) - h k ^ 2 / 2)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_simReward_eq (hϱ0 k) (fun j _ ↦ hF k j), hY0 k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (Y ω k (WithTop.untopD 0 (ϱ k T ω))) * hδ k

/-- **The weights of the regret formula** (Step 3 of the proof of [INC-P001, Theorem `thm:lowEF`]):
with `L = e^a`, `E[L] < ∞` and pull counts `N_k ≤ T`,
`∑_k c_k E[L N_k]/T = E[L ∑_k c_k N_k/T]` for `c_k ≥ 0`. -/
lemma sum_toReal_lintegral_div_eq {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : Ω → ℝ} (ha : Measurable a)
    (hEa : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) ∂P ≠ ⊤) {T : ℕ} {N : α → Ω → ℕ}
    (hN : ∀ k, Measurable (N k)) (hNT : ∀ k ω, N k ω ≤ T) {c : α → ℝ} (hc : ∀ k, 0 ≤ c k) :
    (∑ k, c k * (∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) * (N k ω : ℝ≥0∞) ∂P).toReal) / T =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * ∑ k, c k * ((N k ω : ℝ) / T)) ∂P).toReal := by
  have hLN : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) * (N k ω : ℝ≥0∞) ∂P ≠ ⊤ := fun k ↦ by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hEa (ENNReal.natCast_ne_top T)) ?_
    rw [← lintegral_mul_const' _ _ (ENNReal.natCast_ne_top T)]
    refine lintegral_mono fun ω ↦ ?_
    gcongr
    exact_mod_cast hNT k ω
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (a ω) * ∑ k, c k * ((N k ω : ℝ) / T)) =
      ∑ k, ENNReal.ofReal (c k / T) * (ENNReal.ofReal (Real.exp (a ω)) * (N k ω : ℝ≥0∞)) :=
    fun ω ↦ by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
        have := hc k
        positivity]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have := hc k
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  simp_rw [hpt]
  have hm : ∀ k, Measurable fun ω ↦
      ENNReal.ofReal (c k / T) * (ENNReal.ofReal (Real.exp (a ω)) * (N k ω : ℝ≥0∞)) := fun k ↦
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ha)).mul
      (measurable_from_top.comp (hN k))).const_mul _
  rw [lintegral_finsetSum _ fun k _ ↦ hm k]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hLN k),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := hc k
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **Step 7 of the proof of [INC-P001, Theorem `thm:lowEF`] on a strong model.** Let `ϱ^k_j` be
marks as in `exists_embedded_stack` (nondecreasing `𝒢^k`-stopping times, finite almost surely,
`ϱ^k_0 = 0`), `Z` the simulated rewards with the reward map `z(y, u) = μ₀ + σ y`, `Q̃` the simulated
limit policy and `N_k(T)` the pull counts of the learner run on the seeds `u₀(U)` and on `Z`. Let
`L = exp(a)` with `a = ∑_k ∑_{j < T} (δ_k Z_{j,k} - g_k)`, where `δ_k σ √T = h_k`, `|h_k| ≤ H`,
`|T (g_k - δ_k μ₀) - h_k²/2| ≤ c₀` (Taylor's formula, Step 6) and `E[L²] ≤ C`, `C ≥ e^{K H²}`; and
let the `L²` bounds of Steps 5 and 6 hold: `E[(max_{n ≤ T} |ϱ^k_n - n/T|)²] ≤ r'²` and
`E[(Y_k(ϱ^k_T) - Y_k(1))²] ≤ r²`. Then
`|∑_k (max_i h_i - h_k) E[L N_k(T)]/T - r(Q̃, h)| ≤ 2H (2 √C λ) + 2H e^{K H²/2} K r'`
with `λ = K (H r + c₀)`: the paper's bound `|𝓔_h| ≤ ε_T`. -/
lemma abs_sum_lintegral_sub_risk_le (hM : IsStrongModel α P U Y) {T : ℕ} (hT : 1 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (hϱ0 : ∀ k ω, ϱ k 0 ω = 0) (hϱ_mono : ∀ k j ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j,
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (u₀ : ℝ → ℕ → unitInterval) (hu₀ : Measurable u₀) {μ₀ σ : ℝ}
    {h δ g : α → ℝ} {H c₀ r r' C : ℝ} (hH : 0 ≤ H) (hh : ∀ k, |h k| ≤ H)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hc₀ : 0 ≤ c₀)
    (hδ : ∀ k, δ k * (σ * Real.sqrt T) = h k)
    (hc : ∀ k, |T * (g k - δ k * μ₀) - h k ^ 2 / 2| ≤ c₀)
    (hD : ∀ k, ∫⁻ ω, ENNReal.ofReal
          ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
        ENNReal.ofReal (r' ^ 2))
    (hX : ∀ k, ∫⁻ ω, ENNReal.ofReal ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P ≤
        ENNReal.ofReal (r ^ 2))
    (a : Ω → ℝ) (ha : ∀ ω, a ω = ∑ l, ∑ j : Fin T, (δ l *
          simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j l - g l))
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hCH : Real.exp (Fintype.card α * H ^ 2) ≤ C) :
    |(∑ k, ((⨆ i, h i) - h k) * (∫⁻ ω, ENNReal.ofReal (Real.exp (a ω)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T
          (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) : ℝ≥0∞)
          ∂P).toReal) / T -
      (risk α (simLaw P T alg k₀ U Y ϱ (fun p ↦ μ₀ + σ * p.1) u₀ (fun _ _ _ ↦ 0)) h).toReal| ≤
      2 * H * (2 * Real.sqrt C * (Fintype.card α * (H * r + c₀))) +
        2 * H * (Real.sqrt (Real.exp (Fintype.card α * H ^ 2)) * (Fintype.card α * r')) := by
  have hPr := hM.isProbabilityMeasure
  have : Nonempty α := ⟨k₀⟩
  have hz : Measurable fun p : ℝ × ℝ ↦ μ₀ + σ * p.1 := by fun_prop
  have hu' : ∀ (k : α) (j : ℕ), Measurable fun _ : ℝ ↦ (0 : ℝ) := fun _ _ ↦ measurable_const
  obtain ⟨hQ, hrisk⟩ := simulated_isLimitPolicy P U Y hM T hT alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hϱ_mono k j ω) (fun k j _ ↦ hϱ_stop k j) (fun k j _ ↦ hϱ_fin k j) _ hz u₀ hu₀
    _ hu'
  obtain ⟨π, hπ⟩ := exists_discrete_tendsto_simRun P U Y hM T hT alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hϱ_mono k j ω) (fun k j _ ↦ hϱ_stop k j) (fun k j _ ↦ hϱ_fin k j) _ hz u₀ hu₀
    _ hu'
  have hsimm := aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun m ↦
    ((π m).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)).aemeasurable) hπ
  have hτ := ae_of_ae_map hsimm (hQ.ae_mem.mono fun _ h ↦ h.2)
  have hF : ∀ᵐ ω ∂P, ∀ k j, ϱ k j ω ≠ ⊤ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hϱ_fin k j
  have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 :=
    ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero
  -- measurability
  have hϱm : ∀ k j, Measurable (ϱ k j) := fun k j ↦ (hϱ_stop k j).measurable'
  have hZm := measurable_simReward hM.measurable_U hM.measurable_Y hϱm hz hu' T
  have hNm : ∀ k, Measurable fun ω ↦ Learning.pullCount (Bandits.ArrayModel.action alg) k T
      (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) := fun k ↦
    (Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action alg) k T).comp
      ((hu₀.comp hM.measurable_U).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ hZm j k))
  have hYm : ∀ k (t : Ω → ℝ≥0), Measurable t → Measurable fun ω ↦ Y ω k (t ω) := fun k t ht ↦
    continuous_eval.measurable.comp (((measurable_pi_apply k).comp hM.measurable_Y).prodMk ht)
  have ham : Measurable a := by
    rw [show a = _ from funext ha]
    exact Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _
      fun j _ ↦ ((hZm j l).const_mul _).sub_const _
  have hDkm : ∀ k, Measurable fun ω ↦
      ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T| := fun k ↦
    Measurable.iSup fun n ↦ ((((hϱm k n).untopD 0).coe_nnreal_real.sub_const _).abs)
  -- the bounds of Steps 5 and 6
  have hab : ∫⁻ ω, ENNReal.ofReal ((a ω - ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card α * (H * r + c₀)) ^ 2) := by
    have heq : ∀ᵐ ω ∂P, ENNReal.ofReal ((a ω - ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) =
        ENNReal.ofReal ((∑ k, (h k * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) -
          (T * (g k - δ k * μ₀) - h k ^ 2 / 2))) ^ 2) := by
      filter_upwards [hF, hY0] with ω h1 h2
      rw [ha ω, sum_log_likelihood_sub_eq U Y ϱ hδ ω (fun k ↦ hϱ0 k ω) h1 h2]
    rw [lintegral_congr_ae heq]
    exact lintegral_sq_sum_mul_sub_le (fun k ↦ ((hYm k _ ((hϱm k T).untopD 0)).sub
      (hYm k _ measurable_const)).aemeasurable) hH hr hh hc hX
  have hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (Fintype.card α * H ^ 2)) := by
    rw [lintegral_sq_exp_gaussian_eq hM h]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    calc ∑ k, h k ^ 2 ≤ ∑ _k : α, H ^ 2 := Finset.sum_le_sum fun k _ ↦
          sq_le_sq' (abs_le.1 (hh k)).1 (abs_le.1 (hh k)).2
      _ = Fintype.card α * H ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDd : ∫⁻ ω, ENNReal.ofReal ((∑ k, ⨆ n : Fin (T + 1),
      |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
      ENNReal.ofReal ((Fintype.card α * r') ^ 2) := by
    have := lintegral_sq_sum_mul_sub_le (P := P) (fun k ↦ (hDkm k).aemeasurable)
      zero_le_one hr' (h := fun _ ↦ 1) (fun _ ↦ by simp) (c := fun _ ↦ 0) (c₀ := 0)
      (fun _ ↦ by simp) hD
    simpa only [one_mul, sub_zero, add_zero] using this
  have hMH : ∀ k, (⨆ i, h i) - h k ≤ 2 * H := fun k ↦ by
    have h1 := abs_le.1 (abs_iSup_le hh)
    have h2 := abs_le.1 (hh k)
    linarith
  have hsum1 : ∀ ω, ∑ k, (Learning.pullCount (Bandits.ArrayModel.action alg) k T
      (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) : ℝ) / T = 1 :=
    fun ω ↦ sum_pullCount_div_eq_one alg hT _
  have key := abs_toReal_lintegral_sub_le (P := P) (a := a)
    (b := fun ω ↦ ∑ k, (h k * Y ω k 1 - h k ^ 2 / 2))
    (φ := fun ω ↦ ∑ k, ((⨆ i, h i) - h k) * ((Learning.pullCount
      (Bandits.ArrayModel.action alg) k T
      (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) : ℝ) / T))
    (ψ := fun ω ↦ max (loss α h
      (simRun T alg k₀ U Y ϱ (fun p ↦ μ₀ + σ * p.1) u₀ (fun _ _ _ ↦ 0) ω)) 0)
    (D := fun ω ↦ ∑ k, ⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|)
    (lam := Fintype.card α * (H * r + c₀)) (C' := Real.exp (Fintype.card α * H ^ 2))
    (d := Fintype.card α * r') ham.aemeasurable
    (Finset.measurable_sum _ fun k _ ↦
      ((hYm k _ measurable_const).const_mul _).sub_const _).aemeasurable
    (Finset.measurable_sum _ fun k _ ↦
      ((measurable_from_top.comp (hNm k)).div_const _).const_mul _).aemeasurable
    (((measurable_loss h).comp_aemeasurable hsimm).max aemeasurable_const)
    (Finset.measurable_sum _ fun k _ ↦ hDkm k).aemeasurable hH (by positivity)
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_iSup_nonneg h k) (by positivity))
    (fun ω ↦ (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hMH k)
      (by positivity)).trans_eq (by rw [← Finset.mul_sum, hsum1 ω, mul_one]))
    (fun ω ↦ le_max_right _ 0)
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦
      le_ciSup_of_le (Finite.bddAbove_range _) 0 (abs_nonneg _))
    ((hF.and hτ).mono fun ω hω ↦ abs_sum_pullCount_sub_loss_le hT alg k₀ U Y ϱ _ u₀ _ ω
      (fun k ↦ hϱ0 k ω) (fun k j ↦ hϱ_mono k j ω) hω.1 hω.2 hh)
    hab hA (hB.trans (ENNReal.ofReal_le_ofReal hCH)) hB hDd
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card α * r')] at key
  have hright : risk α (simLaw P T alg k₀ U Y ϱ (fun p ↦ μ₀ + σ * p.1) u₀ (fun _ _ _ ↦ 0)) h =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, (h k * Y ω k 1 - h k ^ 2 / 2)) *
        max (loss α h (simRun T alg k₀ U Y ϱ (fun p ↦ μ₀ + σ * p.1) u₀ (fun _ _ _ ↦ 0) ω))
          0) ∂P := by
    rw [hrisk h]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.exp_sum]
    exact ofReal_mul_max_zero (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
  rw [sum_toReal_lintegral_div_eq ham (lintegral_ofReal_exp_ne_top hA) hNm
    (fun k ω ↦ Learning.pullCount_le _ _ _) fun k ↦ sub_iSup_nonneg h k, hright]
  exact key

end Core

section Likelihood

variable {α : Type*} [Fintype α] [MeasurableSpace α] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ρ : Measure ℝ} {θ₀ : ℝ} {T : ℕ}

omit [MeasurableSpace α] in
/-- A property that holds `ν₀`-almost everywhere holds at every entry of a reward stack whose
law is `U^{⊗ℕ} ⊗ ⨂_k ν₀^{⊗T}` (`(eq:low-law)`). -/
lemma ae_forall_stack (U : Ω → ℝ) (u₀ : ℝ → ℕ → unitInterval) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) (ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₀]
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂ν₀, p x) : ∀ᵐ ω ∂P, ∀ a (j : Fin T), p (Z ω j a) := by
  refine ae_of_ae_map (p := fun x ↦ ∀ a (j : Fin T), p (x.2 a j)) hm.aemeasurable ?_
  rw [hlaw, ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro j
  have hmp := ((measurePreserving_eval (fun _ : Fin T ↦ ν₀) j).comp
    (measurePreserving_eval (fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀) a)).comp
    (measurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
      (ν := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀))
  exact hmp.quasiMeasurePreserving.ae hp

omit [MeasurableSpace α] in
/-- **The likelihood ratio on the stack** (Step 3 of the proof of [INC-P001, Theorem `thm:lowEF`]):
if the rows of `Z` have the law `(eq:low-law)` of the stack of `(ν_{θ₀}, …, ν_{θ₀})`, then almost
surely `∏_k ∏_{j < T} (dν_{θ₀+δ_k}/dν_{θ₀})(Z_{j,k})` is
`exp(∑_k ∑_{j < T} (δ_k Z_{j,k} - (ψ(θ₀ + δ_k) - ψ(θ₀))))` (`ae_rnDeriv_expFamily_eq`). -/
lemma ae_prod_rnDeriv_stack_eq [NeZero ρ] (h0 : θ₀ ∈ integrableExpSet id ρ) {δ : α → ℝ}
    (hδ : ∀ a, θ₀ + δ a ∈ integrableExpSet id ρ) (U : Ω → ℝ) (u₀ : ℝ → ℕ → unitInterval)
    (Z : Ω → ℕ → α → ℝ) (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ρ.expFamily id θ₀)) :
    ∀ᵐ ω ∂P, ∏ a, ∏ j : Fin T, (ρ.expFamily id (θ₀ + δ a)).rnDeriv (ρ.expFamily id θ₀)
        (Z ω j a) =
      ENNReal.ofReal (Real.exp (∑ a, ∑ j : Fin T,
        (δ a * Z ω j a - (cgf id ρ (θ₀ + δ a) - cgf id ρ θ₀)))) := by
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) := Measure.isProbabilityMeasure_expFamily h0
  have hae : ∀ᵐ x ∂(ρ.expFamily id θ₀), ∀ a, (ρ.expFamily id (θ₀ + δ a)).rnDeriv
      (ρ.expFamily id θ₀) x = ENNReal.ofReal (Real.exp (δ a * x - (cgf id ρ (θ₀ + δ a) -
        cgf id ρ θ₀))) := by
    refine ae_all_iff.2 fun a ↦ (ae_rnDeriv_expFamily_eq h0 (hδ a)).mono fun x hx ↦ ?_
    rw [hx, add_sub_cancel_left]
  filter_upwards [ae_forall_stack U u₀ Z hm _ hlaw hae] with ω hω
  simp_rw [hω, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg fun a _ ↦ Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le]
  exact Finset.prod_congr rfl fun a _ ↦ (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    (Real.exp_pos _).le).symm

/-- **The second moment of the likelihood ratio on the stack** (Step 6 of the proof of
[INC-P001, Theorem `thm:lowEF`]): `E_P[L_h²] ≤ e^{2 K H²}` when the rows of `Z` have the law
`(eq:low-law)` (`integral_sq_likelihood_arrayMeasure_le`, read on the stack through
`lintegral_stack_eq_arrayMeasure`). -/
lemma lintegral_sq_exp_stack_le [NeZero ρ] {β C₃ σ H : ℝ}
    (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) (hβ : 0 < β)
    (hT : 0 < (T : ℝ)) (hη : C₃ * H / (σ ^ 3 * Real.sqrt T) ≤ 1 / 2) {h : α → ℝ}
    (hh : ∀ a, |h a| ≤ H) (hwin : ∀ a, |h a / (σ * Real.sqrt T)| ≤ β / 2)
    (U : Ω → ℝ) (u₀ : ℝ → ℕ → unitInterval) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ρ.expFamily id θ₀)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ a, ∑ j : Fin T, (h a / (σ * Real.sqrt T) * Z ω j a -
        (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀))) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * Fintype.card α * H ^ 2)) := by
  have h0 : θ₀ ∈ integrableExpSet id ρ := interior_subset (hJ ⟨by linarith, by linarith⟩)
  have h2 : ∀ a, θ₀ + 2 * (h a / (σ * Real.sqrt T)) ∈ integrableExpSet id ρ := fun a ↦
    interior_subset (hJ (add_mem_Icc_of_abs_le_half (hwin a)).2)
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) := Measure.isProbabilityMeasure_expFamily h0
  set e : α → ℝ → ℝ := fun a x ↦ Real.exp (h a / (σ * Real.sqrt T) * x -
    (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀)) with he
  have hem : ∀ a, Measurable (e a) := fun a ↦ by fun_prop
  set G : (ℕ → unitInterval) × (α → Fin T → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((∏ a, ∏ j : Fin T, e a (x.2 a j)) ^ 2) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _
    fun a _ ↦ Finset.measurable_prod _ fun j _ ↦ (hem a).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_snd))).pow_const 2)
  have hsq : ∀ ω : Bandits.ArrayModel.ProbSpace α ℝ, (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2 =
      ∏ a, ∏ j : Fin T, e a (ω.2 j a) ^ 2 := fun ω ↦ by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ ↦ (Finset.prod_pow _ _ _).symm
  have hint : Integrable (fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦
      (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2)
      (Bandits.ArrayModel.arrayMeasure (Kernel.const α (ρ.expFamily id θ₀))) := by
    refine Integrable.of_integral_ne_zero ?_
    simp_rw [hsq]
    rw [integral_prod_rows_arrayMeasure _ T (g := fun a x ↦ e a x ^ 2)
      fun a ↦ (hem a).pow_const 2]
    refine Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ ?_
    simp only [Kernel.const_apply, he]
    rw [integral_exp_sq_expFamily h0 (h2 a)]
    exact (Real.exp_pos _).ne'
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ a, ∑ j : Fin T, (h a / (σ * Real.sqrt T) * Z ω j a -
        (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀))) ^ 2) ∂P
      = ∫⁻ ω, G (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [hG, he, Real.exp_sum]
    _ = ∫⁻ ω, G (ω.1, fun a (j : Fin T) ↦ ω.2 j a)
          ∂(Bandits.ArrayModel.arrayMeasure (Kernel.const α (ρ.expFamily id θ₀))) :=
        lintegral_stack_eq_arrayMeasure _ T U u₀ Z hm (by simpa using hlaw) hGm
    _ = ENNReal.ofReal (∫ ω, (∏ a, ∏ j : Fin T, e a (ω.2 j a)) ^ 2
          ∂(Bandits.ArrayModel.arrayMeasure (Kernel.const α (ρ.expFamily id θ₀)))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (integral_sq_likelihood_arrayMeasure_le hJ hC hσ hσ2 hβ hT hη hh hwin)

end Likelihood

/-- [INC-P001, Theorem `thm:lowEF`, (i), (ii) and (iii)] **Transfer for an exponential family.**
For a non-degenerate family `ν_θ`, `θ₀ ∈ int Θ`, `J = [θ₀ - β, θ₀ + β] ⊆ int Θ`, a compact
`S ⊆ ℝ^K` with `H = max_{h ∈ S} |h|_∞ > 0` and every integer `T ≥ T₁`, the instances
`ν^{T,h} = (ν_{θ₀ + h_k/(σ √T)})_k`, `h ∈ S`, are defined, and every `T`-round policy `π` has a
limit policy `Q̃` with `|R_T(π, ν^{T,h})/(σ √T) - r(Q̃, h)| ≤ 2 H η_T + (3/2) ε_T` and
`R_T(π, ν^{T,h}) ≥ σ √T (1 - η_T)(r(Q̃, h) - ε_T)` for `h ∈ S`; hence the bounds (ii) on the minimax
regret and (iii) on the Bayes regret.

Proof: `transfer_expFamily_of_coupling` reduces it to the coupling of Steps 1–3, 5 and 6, built
here on a strong model (`exists_isStrongModel`): the embedded stack of Step 1
(`exists_embedded_stack`, with the standardized law `ν̄` of `expFamily_standardized` and the reward
map `y ↦ μ₀ + σ y`), the simulated policy `Q̃` of Step 2 (`simulated_isLimitPolicy`), the regret
formula `(eq:low-regret)` of Step 3 (`integral_regret_eq_sum_gap_mul_lintegral_stack`, with the
likelihood ratio in explicit form, `ae_prod_rnDeriv_stack_eq`) and Step 7
(`abs_sum_lintegral_sub_risk_le`, with `E[L_h²] ≤ e^{2KH²}`, `lintegral_sq_exp_stack_le`, and
Taylor's formula `mul_abs_cgf_taylor_le`). The instance `[SigmaFinite ρ]` of the frozen statement
is not used. -/
@[nolint unusedArguments]
theorem transfer_expFamily
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ρ : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite ρ]
    (hρ : ∀ c : ℝ, ¬ ∀ᵐ x ∂ρ, x = c)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet id ρ))
    (μ₀ σ : ℝ) (hμ₀ : μ₀ = deriv (ProbabilityTheory.cgf id ρ) θ₀)
    (hσ : σ = Real.sqrt (iteratedDeriv 2 (ProbabilityTheory.cgf id ρ) θ₀))
    (β : ℝ) (hβ : 0 < β)
    (hJ : Set.Icc (θ₀ - β) (θ₀ + β) ⊆ interior (ProbabilityTheory.integrableExpSet id ρ))
    (C₃ : ℝ) (hC₃ : C₃ = sSup ((fun θ ↦ |iteratedDeriv 3 (ProbabilityTheory.cgf id ρ) θ|) ''
      Set.Icc (θ₀ - β) (θ₀ + β)))
    (m₄ vbar : ℝ)
    (hm₄ : m₄ = ∫ y, y ^ 4 ∂((ρ.expFamily id θ₀).map fun x ↦ (x - μ₀) / σ))
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (T₁ : ℝ) (hT₁ : T₁ = max ((2 * H / (σ * β)) ^ 2) ((2 * C₃ * H / σ ^ 3) ^ 2))
    (η ε : ℕ → ℝ) (hη : ∀ T : ℕ, η T = C₃ * H / (σ ^ 3 * Real.sqrt T))
    (hε : ∀ T : ℕ, ε T =
      4 * Fintype.card α * H ^ 2 * Real.exp (Fintype.card α * H ^ 2) * (vbar / T) ^ (1 / 4 : ℝ) +
      2 / 3 * (Fintype.card α * C₃ * H ^ 4 * Real.exp (Fintype.card α * H ^ 2)) /
        (σ ^ 3 * Real.sqrt T) +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T))
    (ν : ℕ → (α → ℝ) → ProbabilityTheory.Kernel α ℝ)
    (hν : ∀ (T : ℕ) (h : α → ℝ), ν T h = ProbabilityTheory.Kernel.ofFunOfCountable
      fun k ↦ ρ.expFamily id (θ₀ + h k / (σ * Real.sqrt T))) :
    ∀ T : ℕ, T₁ ≤ T →
      (∀ h ∈ S, ∀ k : α,
        θ₀ + h k / (σ * Real.sqrt T) ∈ interior (ProbabilityTheory.integrableExpSet id ρ)) ∧
      (∀ alg : Learning.Algorithm Unit α ℝ,
        ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
          Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
          ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ≤
              Incognita.StochasticBandits.LimitGame.risk α Q h +
                ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            Incognita.StochasticBandits.LimitGame.risk α Q h ≤
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) + ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
                (Incognita.StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal (ε T)) ≤
              ENNReal.ofReal (∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h))))) ∧
      ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
          (Incognita.StochasticBandits.LimitGame.valueOn α S - ENNReal.ofReal (ε T)) ≤
        Incognita.StochasticBandits.minimaxRegret (ν T '' S) T ∧
      ∀ prior : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure prior →
        prior Sᶜ = 0 →
        ENNReal.ofReal (1 - η T) *
            (Incognita.StochasticBandits.LimitGame.bayesValue α prior - ENNReal.ofReal (ε T)) ≤
          ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
            ⨆ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ∂prior := by
  obtain ⟨hσ0, hσ2, hC0, hC, hset⟩ := transfer_expFamily_setting ρ hρ θ₀ hθ₀ σ hσ β hβ hJ C₃ hC₃ S
    hS H hH hH0 T₁ hT₁ η hη
  have : NeZero ρ := ⟨fun h0 ↦ hρ 0 (by simp [h0])⟩
  have h0 : θ₀ ∈ integrableExpSet id ρ := interior_subset hθ₀
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) := Measure.isProbabilityMeasure_expFamily h0
  obtain ⟨hnub, hmean, hvar, h4, hmap⟩ := expFamily_standardized hθ₀ hμ₀ hσ0 hσ2
  have hvbar0 : 0 ≤ vbar := by
    rw [hvbar, hm₄]
    exact mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity)
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
  obtain ⟨k₀⟩ := (inferInstance : Nonempty α)
  refine transfer_expFamily_of_coupling ρ hρ θ₀ hθ₀ σ hσ β hβ hJ C₃ hC₃ S hS H hH hH0 T₁ hT₁ η ε
    hη ν hν fun T hT alg ↦ ?_
  obtain ⟨hT0, -, hη1, hwin⟩ := hset T hT
  have hT1 : 1 ≤ T := by
    have : 0 < T := by exact_mod_cast hT0
    omega
  obtain ⟨u₀, ϱ, hu₀, hϱ0, hϱmono, hϱst, hϱfin, hlaw, h5, h6⟩ :=
    exists_embedded_stack hM _ hmean hvar h4 vbar (by rw [hvbar, hm₄]) T hT1
      (z₀ := fun y ↦ μ₀ + σ * y) (by fun_prop)
  rw [hmap] at hlaw
  obtain ⟨hQ, -⟩ := simulated_isLimitPolicy P U Y hM T hT1 alg k₀ ϱ hϱ0
    (fun k j _ ω ↦ hϱmono k j ω) (fun k j _ ↦ hϱst k j) (fun k j _ ↦ hϱfin k j)
    (fun p ↦ μ₀ + σ * p.1) (by fun_prop) u₀ hu₀ (fun _ _ _ ↦ 0) fun _ _ ↦ measurable_const
  refine ⟨_, hQ, fun h hh hk ↦ ?_⟩
  have hHk : ∀ k, |h k| ≤ H := fun k ↦ (hwin h hh k).1
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ0 (Real.sqrt_pos.2 hT0)
  have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hmem : ∀ k, θ₀ + h k / (σ * Real.sqrt T) ∈ integrableExpSet id ρ := fun k ↦
    interior_subset (hJ (add_mem_Icc_of_abs_le_half (hwin h hh k).2.2.1).1)
  have hνk : ∀ k, ν T h k = ρ.expFamily id (θ₀ + h k / (σ * Real.sqrt T)) := fun k ↦ by
    rw [hν]
    rfl
  have hϱm : ∀ k j, Measurable (ϱ k j) := fun k j ↦ (hϱst k j).measurable'
  have hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦
      simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j a) :=
    (hu₀.comp hM.measurable_U).prodMk (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun j ↦
      measurable_simReward hM.measurable_U hM.measurable_Y hϱm (by fun_prop)
        (fun _ _ ↦ measurable_const) T j a)
  have hreg := integral_regret_eq_sum_gap_mul_lintegral_stack alg (ν T h)
    (Kernel.const α (ρ.expFamily id θ₀)) (fun k ↦ by
      rw [Kernel.const_apply, hνk]
      exact Measure.expFamily_absolutelyContinuous_expFamily _ h0) T U u₀
    (fun ω j a ↦ simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j a) hm
    (by simpa using hlaw)
  refine ⟨_, fun k ↦ ENNReal.toReal_nonneg, hreg, ?_, ?_⟩
  · -- Step 7
    have hae := ae_prod_rnDeriv_stack_eq h0 hmem U u₀ _ hm hlaw
    have hN : ∀ k, ∫⁻ ω, (∏ a, ∏ j : Fin T, (ν T h a).rnDeriv
          ((Kernel.const α (ρ.expFamily id θ₀)) a)
          (simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j a)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T
          (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ a, ∑ j : Fin T, (h a / (σ * Real.sqrt T) *
          simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω j a -
            (cgf id ρ (θ₀ + h a / (σ * Real.sqrt T)) - cgf id ρ θ₀)))) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T
          (u₀ (U ω), simReward T U Y ϱ (fun p ↦ μ₀ + σ * p.1) (fun _ _ _ ↦ 0) ω) : ℝ≥0∞) ∂P :=
      fun k ↦ lintegral_congr_ae (hae.mono fun ω hω ↦ by simp only [Kernel.const_apply, hνk, hω])
    simp_rw [hN]
    have hc : ∀ k, |T * ((cgf id ρ (θ₀ + h k / (σ * Real.sqrt T)) - cgf id ρ θ₀) -
        h k / (σ * Real.sqrt T) * μ₀) - h k ^ 2 / 2| ≤ C₃ * H ^ 3 / (6 * σ ^ 3 * Real.sqrt T) := by
      intro k
      have ht := mul_abs_cgf_taylor_le hJ hC hσ0 hσ2 hβ hT0 (hHk k) (hwin h hh k).2.2.1
      have e : (T : ℝ) * (σ ^ 2 / 2 * (h k / (σ * Real.sqrt T)) ^ 2) = h k ^ 2 / 2 := by
        field_simp
        rw [hsT]
        ring
      rw [← hμ₀, ← abs_of_pos hT0, ← abs_mul, abs_of_pos hT0] at ht
      refine le_of_eq_of_le (congrArg abs ?_) ht
      rw [← e]
      ring
    have hCH : Real.exp (Fintype.card α * H ^ 2) ≤ Real.exp (2 * Fintype.card α * H ^ 2) := by
      have : 0 ≤ (Fintype.card α : ℝ) * H ^ 2 := by positivity
      exact Real.exp_le_exp.2 (by linarith)
    refine (abs_sum_lintegral_sub_risk_le hM hT1 alg k₀ ϱ hϱ0 hϱmono hϱst hϱfin u₀ hu₀
      (δ := fun k ↦ h k / (σ * Real.sqrt T))
      (g := fun k ↦ cgf id ρ (θ₀ + h k / (σ * Real.sqrt T)) - cgf id ρ θ₀)
      (r := (vbar / T) ^ (1 / 4 : ℝ)) (r' := 2 * Real.sqrt (vbar / T)) hH0.le hHk
      (by positivity) (by positivity)
      (div_nonneg (mul_nonneg hC0 (pow_nonneg hH0.le 3)) (by positivity))
      (fun k ↦ div_mul_cancel₀ _ hs.ne') hc
      (fun k ↦ (h5 k).trans_eq ?_) (fun k ↦ (h6 k).trans_eq ?_) _ (fun _ ↦ rfl)
      (lintegral_sq_exp_stack_le hJ hC hσ0 hσ2 hβ hT0 (by rw [← hη T]; exact hη1) hHk
        (fun k ↦ (hwin h hh k).2.2.1) U u₀ _ hm hlaw) hCH).trans_eq ?_
    · rw [mul_pow, Real.sq_sqrt (div_nonneg hvbar0 hT0.le)]
      ring_nf
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvbar0 hT0.le),
        Real.sqrt_eq_rpow]
      norm_num
    · rw [← Real.exp_half, ← Real.exp_half, hε T,
        show 2 * (Fintype.card α : ℝ) * H ^ 2 / 2 = Fintype.card α * H ^ 2 by ring]
      ring
  · -- `r(Q̃, h) ≤ 2H`
    refine (risk_le_spread hQ h).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := abs_le.1 (abs_iSup_le hHk)
    have h2 : -H ≤ ⨅ k, h k := le_ciInf fun k ↦ neg_le_of_abs_le (hHk k)
    linarith

end Incognita.P001
