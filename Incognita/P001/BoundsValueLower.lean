/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsGaussian
public import Incognita.P001.Girsanov
public import Incognita.P001.RiskContinuous

/-! # P001, `thm:bounds`: the lower bound `κ λ_K √(K - 1) ≤ V_K`

The lower half of the two-sided bound of [INC-P001, Theorem `thm:bounds`]. The paper proves a bound
for Gaussian rewards at every horizon (Steps 1–5, `bounds_gaussian`) and passes to the limit game
through the upper bound of `thm:main` (Step 6). Here Steps 1–5 are run in the limit game itself, on
any limit policy `Q`, so that `thm:main`(ii) is not needed: one good arm `J`, uniform on the arms,
has height `a`, the others `0`, and the likelihood on `𝓕_t` of the instance `a e_j` is
`e^{a X_j(t) - a² τ_j(t) / 2}`.

## Main statements

* `search_le_limitPolicy`: if `(Z_j)_j` is a `𝓕_t`-measurable probability vector, then its mean
  weight on the good arm satisfies `1 - (1/K) ∑_j E_{a e_j}[Z_j] ≥ λ_K e^{-a² t / (2 (K - 1))}`
  (Steps 1–3 of the paper).
* `le_iSup_risk`: `κ λ_K √(K - 1) ≤ sup_h r(Q, h)` for every limit policy `Q` (Steps 4–5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real
open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

open scoped ENNReal unitInterval

namespace Incognita.P001

section LowerValue

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The likelihood on `𝓕_t` of the instance `a e_j`: its exponent is `a X_j(t) - a² τ_j(t) / 2`. -/
lemma exponent_single (a : ℝ) (j : α) (t : I) (ω : Omega α) :
    ∑ i, (Pi.single j a : α → ℝ) i * ω.1 t i -
        (∑ i, (Pi.single j a : α → ℝ) i ^ 2 * ω.2 t i) / 2 =
      a * ω.1 t j - a ^ 2 * ω.2 t j / 2 := by
  simp [Pi.single_apply, ite_pow, Finset.sum_ite_eq']

/-- Under a limit policy, `X_j(t)` is centred. -/
lemma integral_coord_eq_zero {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (j : α) (t : I) :
    ∫ ω, ω.1 t j ∂Q = 0 := by
  have := hQ.isProbabilityMeasure
  have h := (hQ.martingale j).setIntegral_eq (unitInterval.nonneg' (t := t)) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [← h]
  refine integral_eq_zero_of_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
  simp [hω.1]

/-- Under a limit policy, the coordinates `τ_j(t)` of the allocation are integrable. -/
lemma integrable_alloc {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (j : α) (t : I) :
    Integrable (fun ω : Omega α ↦ ω.2 t j) Q := by
  have := hQ.isProbabilityMeasure
  refine Integrable.of_bound (C := 1)
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (hQ.ae_mem.mono fun ω hω ↦ ?_)
  have h := mem_Icc_of_mem_allocations α hω.2 t j
  rw [Real.norm_of_nonneg h.1]
  exact h.2

variable [Nontrivial α]

/-- **Search for one good arm in the limit game**[INC-P001, proof of `thm:bounds`, Steps 1–3]. Let
`Q` be a limit policy, `t ∈ [0, 1]` and `(Z_j)_j` a probability vector that is `𝓕_t`-measurable.
Then the mean weight that it gives to the good arm `J`, for `J` uniform and the instance `a e_J`,
satisfies `1 - (1/K) ∑_j E_{a e_j}[Z_j] ≥ λ_K e^{-a² t / (2 (K - 1))}`.

With `L_j = e^{Y_j}` the likelihood of `a e_j` on `𝓕_t` and `q = 1/K`, the tangent inequality
`e^y ≥ e^c (1 + y - c)` gives `(1/K) ∑_j E[Z_j Y_j] ≤ -q log q` (at `c = -log q`, as
`E[Z_j L_j] ≤ 1`) and then `(1/K) ∑_j E[(1 - Z_j) L_j] ≥ (1 - q) e^c` at
`c = (q log q + (1/K) ∑_j E[Y_j]) / (1 - q)`:
this is the data processing inequality for `kl` followed by its inversion. The sum of the `E[Y_j]`
is `-a² t / 2`, since `X_j` is centred and `∑_j τ_j(t) = t`. -/
lemma search_le_limitPolicy {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (a : ℝ) (t : I)
    {Z : α → Omega α → ℝ} (hZm : ∀ j, StronglyMeasurable[filtration α t] (Z j))
    (hZ0 : ∀ j, ∀ᵐ ω ∂Q, 0 ≤ Z j ω) (hZ1 : ∀ᵐ ω ∂Q, ∑ j, Z j ω = 1) :
    lambdaK (Fintype.card α) * exp (-(a ^ 2 / 2 * t) / ((Fintype.card α : ℝ) - 1)) ≤
      1 - (∑ j, ∫ ω, Z j ω * exp (a * ω.1 t j - a ^ 2 * ω.2 t j / 2) ∂Q) / Fintype.card α := by
  have := hQ.isProbabilityMeasure
  set K : ℝ := (Fintype.card α : ℝ) with hK
  have hK1 : 1 < K := by rw [hK]; exact_mod_cast Fintype.one_lt_card
  have hK0 : 0 < K := by linarith
  set Y : α → Omega α → ℝ := fun j ω ↦ a * ω.1 t j - a ^ 2 * ω.2 t j / 2 with hY
  have hZle : ∀ j, ∀ᵐ ω ∂Q, Z j ω ≤ 1 := fun j ↦ by
    filter_upwards [ae_all_iff.2 hZ0, hZ1] with ω h0 h1
    exact h1 ▸ Finset.single_le_sum (fun i _ ↦ h0 i) (Finset.mem_univ j)
  have hZae : ∀ j, AEStronglyMeasurable (Z j) Q := fun j ↦
    ((hZm j).mono ((filtration α).le t)).aestronglyMeasurable
  have hZbd : ∀ j, ∀ᵐ ω ∂Q, ‖Z j ω‖ ≤ 1 := fun j ↦ by
    filter_upwards [hZ0 j, hZle j] with ω h0 h1
    rwa [Real.norm_of_nonneg h0]
  have hZi : ∀ j, Integrable (Z j) Q := fun j ↦ Integrable.of_bound (hZae j) 1 (hZbd j)
  -- integrability of the likelihoods and of their exponents
  have hLi : ∀ j, Integrable (fun ω ↦ exp (Y j ω)) Q := fun j ↦ by
    refine ((likelihood_martingale hQ (Pi.single j a)).1.integrable t).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [exponent_single, hY]
  have hL1 : ∀ j, ∫ ω, exp (Y j ω) ∂Q = 1 := fun j ↦ by
    have hM := (likelihood_martingale hQ (Pi.single j a)).1
    have h1 := hM.setIntegral_eq (unitInterval.nonneg' (t := t)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    calc ∫ ω, exp (Y j ω) ∂Q = _ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [hY, ← exponent_single]
      _ = _ := h1.symm
      _ = ∫ _, (1 : ℝ) ∂Q := by
          refine integral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
          simp [hω.1, hω.2.2.1]
      _ = 1 := by simp
  have hXi : ∀ j, Integrable (fun ω : Omega α ↦ ω.1 t j) Q := fun j ↦ (hQ.martingale j).integrable t
  have hYi : ∀ j, Integrable (Y j) Q := fun j ↦
    ((hXi j).const_mul a).sub (((integrable_alloc hQ j t).const_mul (a ^ 2)).div_const 2)
  have hZL : ∀ j, Integrable (fun ω ↦ Z j ω * exp (Y j ω)) Q := fun j ↦
    (hLi j).bdd_mul (hZae j) (hZbd j)
  have hZY : ∀ j, Integrable (fun ω ↦ Z j ω * Y j ω) Q := fun j ↦
    (hYi j).bdd_mul (hZae j) (hZbd j)
  -- the averages over the position of the good arm
  have hq : ∑ j, ∫ ω, Z j ω ∂Q = 1 := by
    rw [← integral_finsetSum _ fun j _ ↦ hZi j, integral_congr_ae hZ1]
    simp
  have hEY : ∑ j, ∫ ω, Y j ω ∂Q = -(a ^ 2 / 2 * t) := by
    have h1 : ∀ j, ∫ ω, Y j ω ∂Q = -(a ^ 2 / 2) * ∫ ω, ω.2 t j ∂Q := fun j ↦ by
      simp only [hY]
      rw [integral_sub ((hXi j).const_mul a)
        (((integrable_alloc hQ j t).const_mul (a ^ 2)).div_const 2), integral_const_mul,
        integral_coord_eq_zero hQ, integral_div, integral_const_mul]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [← integral_finsetSum _ fun j _ ↦ integrable_alloc hQ j t,
      integral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ hω.2.2.2 t)]
    simp
  set p : α → ℝ := fun j ↦ ∫ ω, Z j ω * exp (Y j ω) ∂Q with hp
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ by
    rw [← hL1 j]
    refine integral_mono_ae (hZL j) (hLi j) ?_
    filter_upwards [hZle j] with ω h1
    exact mul_le_of_le_one_left (exp_pos _).le h1
  have htan : ∀ c y : ℝ, exp c * (1 + y - c) ≤ exp y := fun c y ↦ by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (y - c)) (exp_pos c).le
    rw [← exp_add, add_sub_cancel] at this
    linarith
  -- first use of the tangent inequality, at `c = log K`
  have h1 : ∑ j, ∫ ω, Z j ω * Y j ω ∂Q ≤ log K := by
    have hj : ∀ j, K * ((1 - log K) * ∫ ω, Z j ω ∂Q + ∫ ω, Z j ω * Y j ω ∂Q) ≤ p j := fun j ↦ by
      rw [← integral_const_mul, ← integral_add ((hZi j).const_mul _) (hZY j), ← integral_const_mul]
      refine integral_mono_ae ((((hZi j).const_mul _).add (hZY j)).const_mul _) (hZL j) ?_
      filter_upwards [hZ0 j] with ω h0
      have := mul_le_mul_of_nonneg_left (htan (log K) (Y j ω)) h0
      rw [exp_log hK0] at this
      calc _ = Z j ω * (K * (1 + Y j ω - log K)) := by ring
        _ ≤ _ := this
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hj j).trans (hp1 j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hq] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hK] at hs
    have := le_of_mul_le_mul_left (hs.trans_eq (mul_one K).symm) hK0
    linarith
  -- second use, at the optimal `c`
  set c : ℝ := (-(a ^ 2 / 2 * t) - log K) / (K - 1) with hc
  have hcK : c * (K - 1) = -(a ^ 2 / 2 * t) - log K := div_mul_cancel₀ _ (by linarith)
  have h2 : exp c * (K - 1) ≤ K - ∑ j, p j := by
    have hj : ∀ j, exp c * ((1 - c) * (1 - ∫ ω, Z j ω ∂Q) +
        (∫ ω, Y j ω ∂Q - ∫ ω, Z j ω * Y j ω ∂Q)) ≤ 1 - p j := fun j ↦ by
      have hZi' : Integrable (fun ω ↦ (1 - c) * (1 - Z j ω)) Q :=
        ((integrable_const 1).sub (hZi j)).const_mul _
      have hYi' : Integrable (fun ω ↦ Y j ω - Z j ω * Y j ω) Q := (hYi j).sub (hZY j)
      have e1 : (1 - c) * (1 - ∫ ω, Z j ω ∂Q) = ∫ ω, (1 - c) * (1 - Z j ω) ∂Q := by
        rw [integral_const_mul, integral_sub (integrable_const 1) (hZi j)]; simp
      have e2 : 1 - p j = ∫ ω, (exp (Y j ω) - Z j ω * exp (Y j ω)) ∂Q := by
        rw [integral_sub (hLi j) (hZL j), hL1 j]
      rw [e1, e2, ← integral_sub (hYi j) (hZY j), ← integral_add hZi' hYi', ← integral_const_mul]
      refine integral_mono_ae ((hZi'.add hYi').const_mul _) ((hLi j).sub (hZL j)) ?_
      filter_upwards [hZle j] with ω h1
      have := mul_le_mul_of_nonneg_left (htan c (Y j ω)) (sub_nonneg.2 h1)
      calc _ = (1 - Z j ω) * (exp c * (1 + Y j ω - c)) := by ring
        _ ≤ (1 - Z j ω) * exp (Y j ω) := this
        _ = _ := by ring
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hq,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, hEY] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hK] at hs
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos c).le) hs
    linarith
  -- the constant
  have hlam : lambdaK (Fintype.card α) * exp (-(a ^ 2 / 2 * t) / (K - 1)) =
      exp c * (K - 1) / K := by
    have hbin : K * binEntropy (1 / K) = log K - (K - 1) * log ((K - 1) / K) := by
      have e : 1 - K⁻¹ = (K - 1) / K := by field_simp
      rw [one_div, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, e, log_inv]
      field_simp
      ring
    have hpos : 0 < (K - 1) / K := div_pos (by linarith) hK0
    rw [lambdaK, ← hK, hbin, ← exp_add, mul_div_assoc, ← exp_log hpos, ← exp_add, log_exp]
    congr 1
    rw [hc]
    have : K - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hlam, div_le_iff₀ hK0, sub_mul, div_mul_cancel₀ _ hK0.ne', one_mul]
  exact h2

/-- The regret of an allocation in the instance `a e_j`, `a ≥ 0`, is `a (1 - τ_j(1))`. -/
lemma loss_single {ω : Omega α} (hω : ω.2 ∈ allocations α) {a : ℝ} (ha : 0 ≤ a) (j : α) :
    loss α (Pi.single j a) ω = a * (1 - ω.2 1 j) := by
  have hsup : (⨆ i, (Pi.single j a : α → ℝ) i) = a := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Set.finite_range _).bddAbove j (by simp))
    rw [Pi.single_apply]
    split_ifs <;> simp [ha]
  have hsum := hω.2.2 1
  rw [loss, hsup]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp
  ring

/-- The height `a = √(2 u⋆ (K - 1))` of the good arm gives the constant `κ`:
`κ √(K - 1) = a (1 - e^{-u⋆}) / u⋆` [INC-P001, proof of `thm:bounds`, Step 5]. -/
lemma kappa_mul_sqrt_eq (x : ℝ) :
    kappa * √x = √(2 * uStar * x) * ((1 - exp (-uStar)) / uStar) := by
  have hu := uStar_pos
  have hs : √uStar ≠ 0 := (sqrt_pos.2 hu).ne'
  rw [kappa_eq, sqrt_mul (by positivity), sqrt_mul (by norm_num)]
  nth_rewrite 5 [← mul_self_sqrt hu.le]
  field_simp

/-- **The lower bound of [INC-P001, Theorem `thm:bounds`] at each limit policy** (Steps 4–5 of the
paper, in the limit game): `κ λ_K √(K - 1) ≤ sup_h r(Q, h)`.

With `a = √(2u⋆(K - 1))` and the grid `i/n`, `search_le_limitPolicy` is applied on each cell to
`Z_j = n (τ_j((i + 1)/n) - τ_j(i/n))`; summing over the cells, the average over `j` of the risks
`r(Q, a e_j) = a E_{a e_j}[1 - τ_j(1)]` is at least `e^{-u⋆/n} κ λ_K √(K - 1)`, for every `n`. -/
theorem le_iSup_risk {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) :
    ENNReal.ofReal (kappa * lambdaK (Fintype.card α) * √((Fintype.card α : ℝ) - 1)) ≤
      ⨆ h, risk α Q h := by
  have := hQ.isProbabilityMeasure
  set K : ℝ := (Fintype.card α : ℝ) with hK
  have hK1 : 1 < K := by rw [hK]; exact_mod_cast Fintype.one_lt_card
  have hK0 : 0 < K := by linarith
  have hu := uStar_pos
  set a : ℝ := √(2 * uStar * (K - 1)) with ha
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * uStar * (K - 1) := sq_sqrt (by nlinarith)
  set B : ℝ := kappa * lambdaK (Fintype.card α) * √(K - 1) with hB
  have hB' : B = a * lambdaK (Fintype.card α) * ((1 - exp (-uStar)) / uStar) := by
    rw [hB, mul_right_comm, kappa_mul_sqrt_eq, ← ha]; ring
  have hlam := (lambdaK_pos (Fintype.card α)).le
  -- the risk at `a e_j`
  set L : α → Omega α → ℝ := fun j ↦ likelihood α (Pi.single j a) with hL
  have hLi : ∀ j, Integrable (L j) Q := fun j ↦
    (likelihood_martingale hQ (Pi.single j a)).1.integrable 1
  have hτL : ∀ (j : α) (t : I), Integrable (fun ω ↦ ω.2 t j * L j ω) Q := fun j t ↦ by
    refine (hLi j).bdd_mul (c := 1) (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (hQ.ae_mem.mono fun ω hω ↦ ?_)
    have h := mem_Icc_of_mem_allocations α hω.2 t j
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hrisk : ∀ j, risk α Q (Pi.single j a) =
      ENNReal.ofReal (a * (1 - ∫ ω, ω.2 1 j * L j ω ∂Q)) := fun j ↦ by
    rw [risk_eq_ofReal_integral hQ]
    congr 1
    calc ∫ ω, likelihood α (Pi.single j a) ω * loss α (Pi.single j a) ω ∂Q
        = ∫ ω, a * (L j ω - ω.2 1 j * L j ω) ∂Q := by
          refine integral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
          simp only [loss_single hω.2 ha0, hL]
          ring
      _ = _ := by
          rw [integral_const_mul, integral_sub (hLi j) (hτL j 1),
            (likelihood_martingale hQ (Pi.single j a)).2]
  -- the bound for each number of cells
  have hn : ∀ n : ℕ, 0 < n → exp (-(uStar / n)) * B ≤
      a * (1 - (∑ j, ∫ ω, ω.2 1 j * L j ω ∂Q) / K) := fun n hn0 ↦ by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    set s : ℕ → I := fun i ↦ Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) with hs
    have hsv : ∀ i ≤ n, (s i : ℝ) = i / n := fun i hi ↦ by
      simp only [hs]
      rw [Set.projIcc_of_mem zero_le_one
        ⟨by positivity, (div_le_one hnR).2 (by exact_mod_cast hi)⟩]
    have hs0 : s 0 = 0 := by ext; simp [hsv 0 (Nat.zero_le n)]
    have hsn : s n = 1 := by ext; simp [hsv n le_rfl, hnR.ne']
    have hsmono : ∀ i, s i ≤ s (i + 1) := fun i ↦
      Set.monotone_projIcc _ (by gcongr; simp)
    set m : α → ℕ → ℝ := fun j i ↦ ∫ ω, ω.2 (s i) j * L j ω ∂Q with hm
    have hcell : ∀ i < n, lambdaK (Fintype.card α) * exp (-(uStar * (i + 1) / n)) ≤
        1 - (∑ j, n * (m j (i + 1) - m j i)) / K := fun i hi ↦ by
      set Z : α → Omega α → ℝ := fun j ω ↦ n * (ω.2 (s (i + 1)) j - ω.2 (s i) j) with hZ
      have hcoord : ∀ (r : I), r ≤ s (i + 1) → ∀ j,
          StronglyMeasurable[filtration α (s (i + 1))] fun ω : Omega α ↦ ω.2 r j := fun r hr j ↦ by
        have h1 : Measurable[filtration α (s (i + 1))] fun ω : Omega α ↦ (ω.1 r, ω.2 r) :=
          ((Filtration.stronglyAdapted_natural
            fun t ↦ (measurable_coord α t).stronglyMeasurable) r).measurable.mono
              ((filtration α).mono hr) le_rfl
        exact ((measurable_pi_apply j).comp (measurable_snd.comp h1)).stronglyMeasurable
      have h := search_le_limitPolicy hQ a (s (i + 1)) (Z := Z)
        (fun j ↦ ((hcoord _ le_rfl j).sub (hcoord _ (hsmono i) j)).const_mul _)
        (fun j ↦ hQ.ae_mem.mono fun ω hω ↦
          mul_nonneg hnR.le (sub_nonneg.2 (hω.2.1 j (hsmono i))))
        (hQ.ae_mem.mono fun ω hω ↦ by
          simp only [hZ]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hω.2.2.2, hω.2.2.2, hsv _ hi, hsv _ hi.le]
          push_cast
          field_simp
          ring)
      have e1 : -(a ^ 2 / 2 * (s (i + 1) : ℝ)) / (K - 1) = -(uStar * (i + 1) / n) := by
        have : K - 1 ≠ 0 := by linarith
        rw [ha2, hsv _ hi]
        push_cast
        field_simp
      have e2 : ∀ j, ∫ ω, Z j ω * exp (a * ω.1 (s (i + 1)) j -
          a ^ 2 * ω.2 (s (i + 1)) j / 2) ∂Q = n * (m j (i + 1) - m j i) := fun j ↦ by
        have h1 := integral_withDensity_likelihood_eq hQ (Pi.single j a) (s (i + 1))
          (((hcoord _ le_rfl j).sub (hcoord _ (hsmono i) j)).const_mul (n : ℝ))
        have h2 := integral_withDensity_likelihood_eq hQ (Pi.single j a) 1
          ((((hcoord _ le_rfl j).sub (hcoord _ (hsmono i) j)).const_mul (n : ℝ)).mono
            ((filtration α).mono unitInterval.le_one'))
        simp only [exponent_single] at h1
        refine h1.symm.trans (h2.trans ?_)
        simp only [hm]
        rw [← integral_sub (hτL j _) (hτL j _), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [hL, likelihood, Pi.sub_apply]
        ring
      rw [← hK, e1, Finset.sum_congr rfl fun j _ ↦ e2 j] at h
      exact h
    have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range n) ↦
      hcell i (Finset.mem_range.1 hi)
    have hm0 : ∀ j, m j 0 = 0 := fun j ↦ by
      simp only [hm, hs0]
      refine integral_eq_zero_of_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
      simp [hω.2.2.1]
    have hright : ∑ i ∈ Finset.range n, (1 - (∑ j, n * (m j (i + 1) - m j i)) / K) =
        n * (1 - (∑ j, m j n) / K) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Finset.sum_range_sub, hm0, sub_zero]
      simp
      ring
    have hleft : n * (exp (-(uStar / n)) * (lambdaK (Fintype.card α) *
        ((1 - exp (-uStar)) / uStar))) ≤
        ∑ i ∈ Finset.range n, lambdaK (Fintype.card α) * exp (-(uStar * (i + 1) / n)) := by
      have h := one_sub_exp_div_le_sum_exp (c := uStar / n) (by positivity) n
      rw [div_mul_cancel₀ _ hnR.ne'] at h
      calc _ = exp (-(uStar / n)) * lambdaK (Fintype.card α) *
            ((1 - exp (-uStar)) / (uStar / n)) := by field_simp
        _ ≤ exp (-(uStar / n)) * lambdaK (Fintype.card α) *
            ∑ i ∈ Finset.range n, exp (-(uStar / n * i)) := by gcongr
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_right_comm, ← exp_add, mul_comm]
            congr 2
            ring
    have h := (hleft.trans hsum).trans_eq hright
    have h' := le_of_mul_le_mul_left h hnR
    simp only [hm, hsn] at h'
    rw [hB']
    calc _ = a * (exp (-(uStar / n)) * (lambdaK (Fintype.card α) *
          ((1 - exp (-uStar)) / uStar))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' ha0
  -- the limit of fine grids
  have hlim : B ≤ a * (1 - (∑ j, ∫ ω, ω.2 1 j * L j ω ∂Q) / K) := by
    have ht : Tendsto (fun n : ℕ ↦ exp (-(uStar / n)) * B) atTop (𝓝 (exp (-0) * B)) :=
      (((continuous_exp.tendsto _).comp
        (tendsto_const_div_atTop_nhds_zero_nat uStar).neg)).mul_const B
    rw [neg_zero, exp_zero, one_mul] at ht
    exact le_of_tendsto ht ((eventually_gt_atTop 0).mono hn)
  -- some position does as well as the average
  have hbound : ∑ _j : α, B ≤ ∑ j, a * (1 - ∫ ω, ω.2 1 j * L j ω ∂Q) := by
    rw [← Finset.mul_sum (f := fun j ↦ 1 - ∫ ω, ω.2 1 j * L j ω ∂Q), Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hK]
    calc K * B ≤ K * (a * (1 - (∑ j, ∫ ω, ω.2 1 j * L j ω ∂Q) / K)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hbound
  exact le_iSup_of_le (Pi.single j a) (hrisk j ▸ ENNReal.ofReal_le_ofReal hj)

end LowerValue

end Incognita.P001
