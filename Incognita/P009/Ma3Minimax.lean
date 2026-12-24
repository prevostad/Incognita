/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Ma3Fall
public import Incognita.P009.ScEmpty

/-! # P009, `thm:ma3`(i): the minimax bound of `MA-3`

`ma3_minimax` is the frozen statement of [INC-P009, Theorem `thm:ma3`(i)]:
`R_T ≤ ∑_a Δ_a + 51.1 √(K T)`. The proof has the paper's structure, with other constants:

* Step 1 (`ma3_regret_le`): the arms with a gap at most `Δ₀ = 8 √(K / T)` cost `T Δ₀`; another arm
  costs its pulls at the threshold `Δ_a / 3`, unless the index of an optimal arm falls by
  `(2/3) Δ_a`, which costs `(3/2) T E D_+` in all. The paper splits at `Δ_a / 2`;
* Step 2 (`ma3_exit_cost_le`): the pulls at the threshold `Δ_a / 3`, by the third term of
  `lem:ma3-normal`(ii);
* Step 3: `E D_+` is bounded by `lintegral_ma3_fall_le`, analytically;
* Step 4 (`mul_exp_neg_ma3Plateau_le`): the contribution of the plateau `ℓ_T`.

The sum of the constants is `16 + 27.9 + 5.4 = 49.3`, where the paper finds `51.051` by an
evaluation in floating point.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun)

namespace Incognita.P009

/-- [INC-P009, proof of Theorem `thm:ma3`(i), Steps 1 and 3] The regret of `MA-3` with the frozen
values on a Gaussian instance: for `Δ₀ ≥ 0`, with `Λ` its level and `B` the bound of
`lintegral_ma3_fall_le` on `E D_+`, `D` the fall of the index of an optimal arm,
`R_T ≤ T Δ₀ + ∑_a Δ_a + ∑_{Δ_a > Δ₀} Δ_a ∑_{s < T} Φ̄(√s Δ_a / 3 - √(2 Λ s)) + (3/2) T B`. -/
lemma ma3_regret_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] {T : ℕ} (hT : 1 ≤ T) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg
      (gaussianIndex fun _ n ↦ ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card α) T n))
    (θ : α → ℝ) {Δ₀ : ℝ} (hΔ₀ : 0 ≤ Δ₀) :
    let ν := expFamilyBandit (gaussianReal 0 1) θ
    let Λ : ℕ → ℝ := fun n ↦ ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card α) T n
    let B := 3 / 4 * (2 * Real.exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T)) +
      36 * Real.exp (-(3 / 8)) * √(Fintype.card α / T))
    ∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)) ≤
      T * Δ₀ + ∑ a, gap ν a + ∑ a, (if Δ₀ < gap ν a then gap ν a *
        ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (gap ν a / 3) - √(2 * Λ s))) else 0) +
          3 / 2 * T * B := by
  intro ν Λ B
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hgap : ∀ a, gap ν a = θ b - θ a := fun a ↦ by rw [gap_expFamilyBandit_gaussian, hb]
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  set Q := P.prod (streamMeasure ν) with hQ
  let W : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun i ω ↦ rewardByCount IT.action IT.feedback b (i + 1) ω - θ b
  let Z : α → ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ := fun a s ω ↦
    (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) / √(s : ℝ)
  have hWm : ∀ i, Measurable (W i) := fun i ↦
    (measurable_rewardByCount hAm hRm b (i + 1)).sub_const _
  let D : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T,
    (-((∑ i ∈ range k, W i ω) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ))
  have hDm : Measurable D :=
    (measurable_fall (fun k ↦ √(2 * Λ k)) T).comp (Measurable.of_eval hWm)
  -- the mean fall
  have hDB : ∫⁻ ω, ENNReal.ofReal (max (D ω) 0) ∂Q ≤ ENNReal.ofReal B :=
    lintegral_ma3_fall_le hWm (hasLaw_rewardByCount_sub h b) (iIndepFun_rewardByCount_sub h b)
      Fintype.card_pos hT
  have hDpm : Measurable fun ω ↦ max (D ω) 0 := hDm.max measurable_const
  have hDi : Integrable (fun ω ↦ max (D ω) 0) Q :=
    ⟨hDpm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω ↦ le_max_right _ _)).2 (hDB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hDE : ∫ ω, max (D ω) 0 ∂Q ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ max (D ω) 0)
      (ae_of_all _ fun ω ↦ le_max_right _ _) hDpm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hDB
  -- the counts `s` at which the index of `a` is above `θ_a + Δ_a / 3`
  let C : α → ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun a s ↦
    {ω | √(s : ℝ) * (gap ν a / 3) - √(2 * Λ s) ≤ Z a s ω}
  have hZm : ∀ a s, Measurable (Z a s) := fun a s ↦ (Finset.measurable_sum _ fun i _ ↦
    (measurable_rewardByCount hAm hRm a (i + 1)).sub_const _).div_const _
  have hCm : ∀ a s, MeasurableSet (C a s) := fun a s ↦
    measurableSet_le measurable_const (hZm a s)
  have hCP : ∀ a, ∀ s ∈ Ico 1 T, Q.real (C a s) =
      cdf (gaussianReal 0 1) (-(√(s : ℝ) * (gap ν a / 3) - √(2 * Λ s))) := by
    intro a s hs
    have h1 := (hasLaw_sum_rewardByCount_div_sqrt h a (mem_Ico.1 hs).1).measureReal_eq
      (p := fun z ↦ √(s : ℝ) * (gap ν a / 3) - √(2 * Λ s) ≤ z) measurableSet_Ici
    refine h1.trans ?_
    change (gaussianReal 0 1).real (Set.Ici _) = _
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]
    simp
  -- the regret of one arm along the run
  let U : α → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ := fun a ω ↦
    if Δ₀ < gap ν a then gap ν a * ∑ s ∈ Ico 1 T, (C a s).indicator 1 ω else 0
  have hU0 : ∀ a ω, 0 ≤ U a ω := fun a ω ↦ by
    simp only [U]
    split_ifs
    · exact mul_nonneg gap_nonneg (sum_nonneg fun s _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · exact le_rfl
  have harm : ∀ a, ∀ᵐ ω ∂Q, (pullCount IT.action a T ω.1 : ℝ) * gap ν a ≤
      Δ₀ * pullCount IT.action a T ω.1 + gap ν a + U a ω +
        3 / 2 * max (D ω) 0 * pullCount IT.action a T ω.1 := by
    intro a
    filter_upwards [ae_pullCount_le_one_add_sum_indicator Λ T halg θ a b] with ω hω
    have hN : (0 : ℝ) ≤ pullCount IT.action a T ω.1 := Nat.cast_nonneg _
    have hg0 : 0 ≤ gap ν a := gap_nonneg
    have hD0 : 0 ≤ max (D ω) 0 := le_max_right _ _
    have hDN : 0 ≤ 3 / 2 * max (D ω) 0 * pullCount IT.action a T ω.1 := by positivity
    rcases le_or_gt (gap ν a) Δ₀ with h1 | h1
    · have := mul_le_mul_of_nonneg_right h1 hN
      have := hU0 a ω
      linarith
    rcases le_or_gt (D ω) (2 / 3 * gap ν a) with h2 | h2
    · have hle : (pullCount IT.action a T ω.1 : ℝ) ≤
          1 + ∑ s ∈ Ico 1 T, (C a s).indicator 1 ω := by
        refine hω.trans (add_le_add_right (sum_le_sum fun s _ ↦ ?_) 1)
        refine Set.indicator_le_indicator_of_subset (fun ω' hω' ↦ hω') (fun _ ↦ zero_le_one) ω
          |>.trans ?_
        by_cases hs : ω ∈ C a s
        · rw [Set.indicator_of_mem hs]
          exact Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one
        · rw [Set.indicator_of_notMem hs]
          refine (Set.indicator_of_notMem (fun hs' ↦ hs ?_) _).le
          refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) _)
            hs'
          change gap ν a / 3 ≤ (θ b - θ a) - D ω
          rw [← hgap a]
          linarith
      have h3 := mul_le_mul_of_nonneg_right hle hg0
      have h4 : U a ω = gap ν a * ∑ s ∈ Ico 1 T, (C a s).indicator 1 ω := ite_eq_left h1
      have h5 : 0 ≤ Δ₀ * pullCount IT.action a T ω.1 := by positivity
      rw [h4]
      linarith
    · have h3 : gap ν a ≤ 3 / 2 * max (D ω) 0 := by linarith [le_max_left (D ω) 0]
      have h4 := mul_le_mul_of_nonneg_right h3 hN
      have h5 : 0 ≤ Δ₀ * pullCount IT.action a T ω.1 := by positivity
      have := hU0 a ω
      linarith
  -- the sum over the arms: `∑_a N_a(T) = T`
  have hsum : ∀ᵐ ω ∂Q, regret ν IT.action T ω.1 ≤
      T * Δ₀ + ∑ a, gap ν a + ∑ a, U a ω + 3 / 2 * T * max (D ω) 0 := by
    filter_upwards [ae_all_iff.2 harm] with ω hω
    have hT : ∑ a, (pullCount IT.action a T ω.1 : ℝ) = T := by
      exact_mod_cast sum_pullCount (A := IT.action) (t := T) (ω := ω.1)
    rw [regret_eq_sum_pullCount_mul_gap]
    refine (sum_le_sum fun a _ ↦ hω a).trans_eq ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hT]
    ring
  have hindi : ∀ a s, Integrable ((C a s).indicator
      (1 : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ)) Q :=
    fun a s ↦ (integrable_const (1 : ℝ)).indicator (hCm a s)
  have hUi : ∀ a, Integrable (U a) Q := fun a ↦ by
    by_cases h1 : Δ₀ < gap ν a
    · simp only [U, h1, ite_true]
      exact (integrable_finsetSum _ fun s _ ↦ hindi a s).const_mul _
    · simp only [U, h1, ite_false]
      exact integrable_zero _ _ _
  have hUE : ∀ a, ∫ ω, U a ω ∂Q = if Δ₀ < gap ν a then gap ν a *
      ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (gap ν a / 3) - √(2 * Λ s))) else 0 := by
    intro a
    by_cases h1 : Δ₀ < gap ν a
    · simp only [U, h1, ite_true]
      rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ hindi a s]
      congr 1
      exact sum_congr rfl fun s hs ↦ (integral_indicator_one (hCm a s)).trans (hCP a s hs)
    · simp only [U, h1, ite_false, integral_zero]
  have hRi : Integrable (fun ω ↦ regret ν IT.action T ω) P := by
    simp_rw [regret_eq_sum_pullCount_mul_gap]
    exact integrable_finsetSum _ fun a _ ↦ (integrable_pullCount hAm a T).mul_const _
  have e1 := integral_fun_fst (μ := P) (ν := streamMeasure ν) fun ω ↦ regret ν IT.action T ω
  rw [probReal_univ, one_smul] at e1
  have hUsum : Integrable (fun ω ↦ ∑ a, U a ω) Q := integrable_finsetSum _ fun a _ ↦ hUi a
  rw [← e1]
  refine (integral_mono_ae (hRi.comp_fst _) (((integrable_const (T * Δ₀ + ∑ a, gap ν a)).add
    hUsum).add (hDi.const_mul (3 / 2 * T))) hsum).trans ?_
  rw [integral_add' ((integrable_const _).add hUsum) (hDi.const_mul _),
    integral_add' (integrable_const _) hUsum, integral_const_mul,
    integral_finsetSum _ fun a _ ↦ hUi a]
  simp only [integral_const, probReal_univ, one_smul, hUE]
  have := mul_le_mul_of_nonneg_left hDE (by positivity : (0 : ℝ) ≤ 3 / 2 * T)
  linarith

/-- `log (1 + u²) ≤ u` for `u ≥ 0`. -/
lemma log_one_add_sq_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u ^ 2) ≤ u := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  nlinarith [mul_nonneg hu (sq_nonneg (u - 3 / 2))]

/-- [INC-P009, proof of Theorem `thm:ma3`(i), Step 2] For `MA-3` with the frozen values and a gap
`Δ > 8 √(K / T)`, the pulls at the threshold `Δ / 3` cost
`Δ ∑_{s < T} Φ̄(√s Δ / 3 - √(2 Λ_T(s))) ≤ 8 √(T / K)`. -/
lemma ma3_exit_cost_le {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) {Δ : ℝ} (hΔ : 8 * √(K / T) < Δ) :
    Δ * ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 3) -
      √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T s))) ≤ 8 * √(T / K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hΔ0 : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  obtain ⟨hs, hle⟩ := ma3_normal_sum_le (kM := 16) (cM := 1 / 2) (γ := 1) (Y₀ := 3) (y := 0)
    (ϑ := 1) (by norm_num) (by norm_num) zero_le_one (by norm_num) ⟨zero_le_one, le_rfl⟩ hK hT
    (w := Δ / 3) (by positivity)
  have hle' := hle.trans (min_le_right _ _)
  have hsum : ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 3) -
      √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T s))) ≤
        ∑' n : ℕ, cdf (gaussianReal 0 1) (-(Δ / 3 * √((n + 1 : ℕ) : ℝ) -
          √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T (n + 1)))) := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun n _ ↦ ?_))
      (hs.sum_le_tsum (range (T - 1)) fun _ _ ↦ ProbabilityTheory.cdf_nonneg _ _)
    rw [add_comm 1 n, mul_comm (Δ / 3)]
  set S := ∑' n : ℕ, cdf (gaussianReal 0 1) (-(Δ / 3 * √((n + 1 : ℕ) : ℝ) -
    √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T (n + 1))))
  -- the gap in the scale `√(K / T)`
  set r := √((T : ℝ) / K) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = T / K := Real.sq_sqrt (by positivity)
  have hrinv : √((K : ℝ) / T) = r⁻¹ := by rw [hr, ← Real.sqrt_inv, inv_div]
  set u := Δ * r / 12 with hu
  have hu1 : 2 / 3 < u := by
    rw [hrinv, ← div_eq_mul_inv, div_lt_iff₀ hr0] at hΔ
    rw [hu]; linarith
  have harg : T * (Δ / 3) ^ 2 / (16 * K) = u ^ 2 := by
    have : u ^ 2 = Δ ^ 2 * r ^ 2 / 144 := by rw [hu]; ring
    rw [this, hr2]; field_simp; norm_num
  have hlog4 : Real.log (1 + 3) ≤ 1.3863 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hΔu : Δ = 12 * u / r := by rw [hu]; field_simp
  have h1 : (Δ / 3) ^ 2 / 2 * S ≤ 2.8863 + u := by
    refine hle'.trans ?_
    rw [harg]
    have := log_one_add_sq_le (by linarith : 0 ≤ u)
    linarith
  have h2 : Δ * S * (2 * u) ≤ (2.8863 + u) * (3 * r) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * r)
    refine le_trans (le_of_eq ?_) h3
    have h4 : Δ * (2 * u) = Δ ^ 2 * r / 6 := by rw [hu]; ring
    calc Δ * S * (2 * u) = Δ * (2 * u) * S := by ring
      _ = _ := by rw [h4]; ring
  have hu0 : 0 < u := by linarith
  have h5 : (2.8863 + u) * (3 * r) ≤ 8 * r * (2 * u) := by nlinarith
  exact (mul_le_mul_of_nonneg_left hsum hΔ0.le).trans
    (le_of_mul_le_mul_right (h2.trans h5) (by positivity))

/-- [INC-P009, proof of Theorem `thm:ma3`(i), Step 4] The plateau of `MA-3` with the frozen values:
`T e^{-(3/4) ℓ_T} ≤ (10/3) √T` for `T ≥ 3`, since `ℓ_T ≥ (2/3) log T - 8/5`. -/
lemma mul_exp_neg_ma3Plateau_le {T : ℕ} (hT : 3 ≤ T) :
    T * Real.exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T)) ≤ 10 / 3 * √(T : ℝ) := by
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  set L := Real.log T with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt hT0]
    linarith [Real.exp_one_lt_d9]
  have hlog2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log L := Real.log_pos hL1
  -- `log₊ x ≤ x / 2` at `x = log log T`
  have h1 : Real.posLog (Real.log L) ≤ Real.log L / 2 := by
    rw [Real.posLog_def]
    refine max_le (show (0 : ℝ) ≤ _ by positivity) ?_
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log L / 2)
    rw [Real.log_div hl0.ne' two_ne_zero] at h2
    linarith
  -- `log L ≤ L / 6 + log 6 - 1`
  have h3 : Real.log L ≤ L / 6 + 0.8 := by
    have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < L / 6)
    rw [Real.log_div (by linarith) (by norm_num)] at h4
    have h6 : Real.log 6 ≤ 1.8 := by
      have h7 : Real.log (6 ^ 17) ≤ Real.log (2 ^ 44) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h7
      push_cast at h7
      linarith
    linarith
  have hℓ : 2 / 3 * L - 8 / 5 ≤ ma3Plateau (1 / 2) 0 T := by
    refine le_trans ?_ (le_max_right _ _)
    rw [← hL]
    linarith
  have hexp : Real.exp (6 / 5) ≤ 10 / 3 := by
    have h : Real.exp (6 / 5) ^ 5 ≤ (10 / 3) ^ 5 := by
      rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (6 / 5) = (6 : ℕ) * 1 by norm_num,
        Real.exp_natCast_mul]
      calc Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := by
            gcongr; exact Real.exp_one_lt_d9.le
        _ ≤ _ := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hsq : √(T : ℝ) = Real.exp (L / 2) := by
    rw [Real.exp_half, hL, Real.exp_log hT0]
  calc T * Real.exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T))
      = Real.exp (L + -(3 / 4 * ma3Plateau (1 / 2) 0 T)) := by
        rw [Real.exp_add, hL, Real.exp_log hT0]
    _ ≤ Real.exp (6 / 5 + L / 2) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (6 / 5) * √(T : ℝ) := by rw [Real.exp_add, hsq]
    _ ≤ _ := by gcongr

/-- **[INC-P009, Theorem `thm:ma3`(i)]** `MA-3` with the frozen values `k_M = 16`, `c_M = 1/2`,
`γ = 1`, `Y₀ = 3`, `y = 0`, `ϑ = 1` is minimax up to a constant factor: for `K ≥ 2` Gaussian arms,
every horizon `T ≥ 3` and every instance `θ ∈ ℝ^K`, `R_T ≤ ∑_a Δ_a + 51.1 √(K T)`. -/
theorem ma3_minimax {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {T : ℕ} (hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (fun _ N ↦ Incognita.StochasticBandits.ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card α) T N)))
    (θ : α → ℝ) :
    ∫ ω, Bandits.regret (Incognita.StochasticBandits.expFamilyBandit
        (ProbabilityTheory.gaussianReal 0 1) θ) Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) ≤
      ∑ a, Bandits.gap (Incognita.StochasticBandits.expFamilyBandit
          (ProbabilityTheory.gaussianReal 0 1) θ) a +
        51.1 * √(Fintype.card α * T : ℝ) := by
  set K := Fintype.card α with hKdef
  have hK2 : 2 ≤ K := Fintype.one_lt_card
  have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hK0 : (0 : ℝ) < K := by linarith
  refine (ma3_regret_le (by omega) halg θ (Δ₀ := 8 * √(K / T)) (by positivity)).trans ?_
  simp only [← hKdef]
  set B := 3 / 4 * (2 * Real.exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T)) +
    36 * Real.exp (-(3 / 8)) * √(K / T)) with hBdef
  set ν := expFamilyBandit (gaussianReal 0 1) θ
  -- everything in the scale `q = √(K T)`
  set q := √(K * T : ℝ) with hq
  have hKT : K * √((T : ℝ) / K) = q := by
    rw [hq, show (K * T : ℝ) = K ^ 2 * (T / K) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0.le]
  have hTK : T * √((K : ℝ) / T) = q := by
    rw [hq, show (K * T : ℝ) = T ^ 2 * (K / T) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT0.le]
  have hTq : √(T : ℝ) ≤ 5 / 7 * q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hexit : ∑ a, (if 8 * √(K / T) < gap ν a then gap ν a * ∑ s ∈ Ico 1 T,
      cdf (gaussianReal 0 1) (-(√(s : ℝ) * (gap ν a / 3) -
        √(2 * ma3Level 16 (1 / 2) 1 3 0 1 K T s))) else 0) ≤ 8 * q := by
    calc _ ≤ ∑ _a : α, 8 * √((T : ℝ) / K) := by
          refine sum_le_sum fun a _ ↦ ?_
          split_ifs with h
          · exact ma3_exit_cost_le (by omega) (by omega) h
          · positivity
      _ = 8 * q := by rw [sum_const, card_univ, nsmul_eq_mul, ← hKT]; ring
  have he : Real.exp (-(3 / 8)) ≤ 0.6876 := by
    have h : Real.exp (-(3 / 8)) ^ 8 ≤ 0.6876 ^ 8 := by
      rw [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * (-(3 / 8)) = -((3 : ℕ) * 1) by norm_num,
        Real.exp_neg, Real.exp_natCast_mul]
      calc (Real.exp 1 ^ 3)⁻¹ ≤ ((2.7182818283 : ℝ) ^ 3)⁻¹ := by
            gcongr; exact Real.exp_one_gt_d9.le
        _ ≤ _ := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hplat := (mul_exp_neg_ma3Plateau_le hT).trans
    (mul_le_mul_of_nonneg_left hTq (by norm_num))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hB : 3 / 2 * T * B ≤ 33.5 * q := by
    have h1 : 3 / 2 * T * B = 9 / 4 * (T * Real.exp (-(3 / 4 * ma3Plateau (1 / 2) 0 T))) +
        81 / 2 * Real.exp (-(3 / 8)) * (T * √((K : ℝ) / T)) := by rw [hBdef]; ring
    rw [h1, hTK]
    have h2 := mul_le_mul_of_nonneg_right he hq0
    linarith
  have hsmall : T * (8 * √((K : ℝ) / T)) = 8 * q := by rw [← hTK]; ring
  linarith

end Incognita.P009
