/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `lem:K2-step`(a) and `lem:K2-upper`: the step map and a majorant of the recursion

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_step_monotone` and
`Incognita.Statements.P001.twoArm_majorant` (Appendix `sec:K2-scheme`).

* Monotonicity of the step map (`lem:K2-step`(a)), as in the paper: the coefficients
  `Γ_s(u_i - u_j)` are nonnegative (`hatKernel_nonneg`) and sum to at most `1`
  (`sum_hatKernel_le_one`), because the hat functions of the grid sum to at most `1`
  (`sum_hat_le_one`, from the same bound for the tents `max(0, 1 - |t - z|)`, `z ∈ ℤ`:
  `sum_max_zero_one_sub_abs_le`); the minimum and `x ↦ min(0, x)` are nondecreasing.
* The majorant (`lem:K2-upper`): always choosing the same arm is admissible in the recursion, and
  `E[g_l(u + sZ, I + s²)] = g_l(u, I)` (`integral_costRate1_gaussianReal`,
  `integral_costRate2_gaussianReal`, from Mathlib's Gaussian moment generating function); the
  variances `I_{a+1,b} - I_{ab}` and `I_{a,b+1} - I_{ab}` are nonnegative since the information
  clock is nondecreasing in each coordinate (`infoClock_mono_left`). Induction on the number of
  diagonals left (`revealAux_le`).

## Main statements

* `Incognita.P001.twoArm_step_monotone` [INC-P001, Lemma `lem:K2-step`(a)].
* `Incognita.P001.twoArm_majorant` [INC-P001, Lemma `lem:K2-upper`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

/-! ### Hat functions and their Gaussian smoothings -/

/-- The tents `max(0, 1 - |t - z|)` centred at distinct integers `z` sum to at most `1`: only the
two integers `⌊t⌋` and `⌊t⌋ + 1` contribute, and their tents sum to `1`. -/
lemma sum_max_zero_one_sub_abs_le (t : ℝ) (s : Finset ℤ) :
    ∑ z ∈ s, max 0 (1 - |t - z|) ≤ 1 := by
  set k := ⌊t⌋
  have hk : (k : ℝ) ≤ t := Int.floor_le t
  have hk' : t < k + 1 := Int.lt_floor_add_one t
  have hsupp : ∀ z ∈ s, max 0 (1 - |t - z|) ≠ 0 → z ∈ ({k, k + 1} : Finset ℤ) := by
    intro z _ hz
    have h1 : |t - z| < 1 := by
      by_contra hcon
      exact hz (max_eq_left (by linarith [not_lt.mp hcon]))
    rcases abs_lt.mp h1 with ⟨h2, h3⟩
    have h4 : (k : ℝ) - 1 < z := by linarith
    have h5 : (z : ℝ) < k + 2 := by linarith
    have h4' : k - 1 < z := by exact_mod_cast h4
    have h5' : z < k + 2 := by exact_mod_cast h5
    simp only [mem_insert, mem_singleton]
    omega
  have hpair : k ≠ k + 1 := by omega
  calc ∑ z ∈ s, max 0 (1 - |t - z|)
      = ∑ z ∈ s with z ∈ ({k, k + 1} : Finset ℤ), max 0 (1 - |t - z|) :=
        (sum_filter_of_ne hsupp).symm
    _ ≤ ∑ z ∈ ({k, k + 1} : Finset ℤ), max 0 (1 - |t - z|) :=
        sum_le_sum_of_subset_of_nonneg (fun z hz ↦ (mem_filter.mp hz).2)
          (fun _ _ _ ↦ le_max_left _ _)
    _ = 1 := by
        rw [sum_pair hpair]
        push_cast
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring

/-- The hat functions `χ_j(x) = χ(x - u_j)` of a grid of step `h > 0` sum to at most `1`
[INC-P001, Appendix `sec:K2-scheme`, Hat functions]. -/
lemma sum_hat_le_one {h : ℝ} (hh : 0 < h) (umax x : ℝ) (N : ℕ) :
    ∑ j : Fin (N + 1), hat h (x - node umax h j) ≤ 1 := by
  set t := (x + umax) / h
  have key := sum_max_zero_one_sub_abs_le t
    (univ.image fun j : Fin (N + 1) ↦ ((j : ℕ) : ℤ))
  rw [sum_image fun _ _ _ _ hab ↦ Fin.ext (Nat.cast_injective hab)] at key
  simp only [Int.cast_natCast] at key
  refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) key
  simp only [hat, node]
  congr 2
  rw [show x - (-umax + (j : ℕ) * h) = (t - (j : ℕ)) * h by
    simp only [t]; field_simp; ring, abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']

lemma hat_nonneg (h x : ℝ) : 0 ≤ hat h x := le_max_left _ _

lemma continuous_hat (h : ℝ) : Continuous (hat h) := by
  unfold hat
  fun_prop

lemma hatKernel_nonneg (h : ℝ) (v : ℝ≥0) (x : ℝ) : 0 ≤ hatKernel h v x :=
  integral_nonneg fun _ ↦ hat_nonneg _ _

/-- `Γ_s(x - u) = E[χ(x + sZ - u)]`: the smoothing at `x - u` is the Gaussian expectation of the
hat function of the node `u`. -/
lemma hatKernel_sub (h : ℝ) (v : ℝ≥0) (x u : ℝ) :
    hatKernel h v (x - u) = ∫ y, hat h (y - u) ∂gaussianReal x v := by
  rw [hatKernel, ← gaussianReal_map_sub_const u,
    integral_map (measurable_sub_const u).aemeasurable (continuous_hat h).aestronglyMeasurable]

/-- The coefficients of the step map at a node sum to at most `1`:
`∑_j Γ_s(u_i - u_j) = E[∑_j χ_j(u_i + sZ)] ≤ 1` [INC-P001, Appendix `sec:K2-scheme`, Hat
functions]. -/
lemma sum_hatKernel_le_one {h : ℝ} (hh : 0 < h) (v : ℝ≥0) (umax x : ℝ) (N : ℕ) :
    ∑ j : Fin (N + 1), hatKernel h v (x - node umax h j) ≤ 1 := by
  have hint : ∀ j : Fin (N + 1), Integrable (fun y ↦ hat h (y - node umax h j))
      (gaussianReal x v) := fun j ↦
    Integrable.of_bound ((continuous_hat h).comp (continuous_sub_right _)).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hat_nonneg _ _)]
        exact max_le zero_le_one (by
          have : 0 ≤ |y - node umax h j| / h := div_nonneg (abs_nonneg _) hh.le
          linarith))
  simp_rw [hatKernel_sub]
  rw [← integral_finsetSum _ fun j _ ↦ hint j]
  calc ∫ y, ∑ j : Fin (N + 1), hat h (y - node umax h j) ∂gaussianReal x v
      ≤ ∫ _, (1 : ℝ) ∂gaussianReal x v :=
        integral_mono (integrable_finsetSum _ fun j _ ↦ hint j) (integrable_const _)
          fun y ↦ sum_hat_le_one hh umax y N
    _ = 1 := by simp

/-! ### `lem:K2-step`(a) -/

/-- The nodal value `y_i(c', c'')` is nondecreasing in `(c', c'')`. -/
lemma nodeMin_mono (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N a b : ℕ) {c' c'' e' e'' : Fin (N + 1) → ℝ}
    (h' : c' ≤ e') (h'' : c'' ≤ e'') (i : Fin (N + 1)) :
    nodeMin d lam n umax h N a b c' c'' i ≤ nodeMin d lam n umax h N a b e' e'' i := by
  unfold nodeMin
  gcongr with j _ j _
  · exact hatKernel_nonneg _ _ _
  · exact h' j
  · exact hatKernel_nonneg _ _ _
  · exact h'' j

/-- Lowering `c'` and `c''` by `D ≥ 0` lowers the nodal value `y_i(c', c'')` by at most `D`. -/
lemma nodeMin_sub_le (d lam : ℝ) (n : ℕ) (umax : ℝ) {h : ℝ} (hh : 0 < h) (N a b : ℕ)
    (c' c'' : Fin (N + 1) → ℝ) {D : ℝ} (hD : 0 ≤ D) (i : Fin (N + 1)) :
    nodeMin d lam n umax h N a b c' c'' i - D ≤
      nodeMin d lam n umax h N a b (c' - fun _ ↦ D) (c'' - fun _ ↦ D) i := by
  have key : ∀ (v : ℝ≥0) (c : Fin (N + 1) → ℝ),
      ∑ j : Fin (N + 1), c j * hatKernel h v (node umax h i - node umax h j) - D ≤
        ∑ j : Fin (N + 1), (c j - D) * hatKernel h v (node umax h i - node umax h j) := by
    intro v c
    have h1 := sum_hatKernel_le_one hh v umax (node umax h i) N
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    nlinarith
  unfold nodeMin
  simp only [Pi.sub_apply]
  rw [← min_sub_sub_right]
  gcongr ?_ ⊓ ?_
  · linarith [key (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal c']
  · linarith [key (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal c'']

/-- [INC-P001, Lemma `lem:K2-step`(a)] Monotonicity of the step map `𝒮_{ab}` of the minorant
scheme, and `𝒮_{ab}(c' - D𝟙, c'' - D𝟙) ≥ 𝒮_{ab}(c', c'') - D𝟙` for `D ≥ 0`. Only `h > 0` is used
among the hypotheses. -/
theorem twoArm_step_monotone
    (d lam : ℝ) (_hd : 0 < d) (_hlam : 0 < lam) (n : ℕ) (_hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (_humax : 0 < umax) (N : ℕ) (_hN : (N : ℝ) = 2 * umax / h)
    (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hab : a + b ≤ n) :
    (∀ c' c'' e' e'' : Fin (N + 1) → ℝ, c' ≤ e' → c'' ≤ e'' →
      Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b c' c'' ≤
        Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b e' e'') ∧
    ∀ (c' c'' : Fin (N + 1) → ℝ) (D : ℝ), 0 ≤ D →
      Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b c' c'' - (fun _ ↦ D) ≤
        Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b
          (c' - fun _ ↦ D) (c'' - fun _ ↦ D) := by
  refine ⟨fun c' c'' e' e'' h' h'' i ↦ ?_, fun c' c'' D hD i ↦ ?_⟩
  · have := nodeMin_mono d lam n umax h N a b h' h'' i
    simp only [stepMap]
    split_ifs
    · exact min_le_min le_rfl (by linarith)
    · linarith
  · have := nodeMin_sub_le d lam n umax hh N a b c' c'' hD i
    simp only [stepMap, Pi.sub_apply]
    split_ifs
    · rw [← min_sub_sub_right]
      exact min_le_min (by linarith) (by linarith)
    · linarith

/-! ### `lem:K2-upper` -/

/-- The information clock `I^λ(o_1, o_2)` is nondecreasing in `o_1` on `[0, ∞)²`, for `λ > 0`:
the cross difference is `(o_1' - o_1)(o_2 + λ/2)² ≥ 0`. -/
lemma infoClock_mono_left {lam : ℝ} (hlam : 0 < lam) {o₁ o₁' o₂ : ℝ} (h₁ : 0 ≤ o₁)
    (h₂ : 0 ≤ o₂) (h : o₁ ≤ o₁') : infoClock lam o₁ o₂ ≤ infoClock lam o₁' o₂ := by
  unfold infoClock
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (o₂ + lam / 2))]

lemma infoClock_comm (lam o₁ o₂ : ℝ) : infoClock lam o₁ o₂ = infoClock lam o₂ o₁ := by
  unfold infoClock
  ring_nf

lemma latticeClock_le_succ_left {lam : ℝ} (hlam : 0 < lam) (n a b : ℕ) :
    latticeClock lam n a b ≤ latticeClock lam n (a + 1) b := by
  unfold latticeClock
  exact infoClock_mono_left hlam (by positivity) (by positivity)
    (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))

lemma latticeClock_le_succ_right {lam : ℝ} (hlam : 0 < lam) (n a b : ℕ) :
    latticeClock lam n a b ≤ latticeClock lam n a (b + 1) := by
  unfold latticeClock
  rw [infoClock_comm, infoClock_comm lam (a / n)]
  exact infoClock_mono_left hlam (by positivity) (by positivity)
    (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))

/-- The exponential martingale for arm `1`: `E[g_1(u + sZ, I + s²)] = g_1(u, I)` for `I ≤ J`,
`s² = J - I` [INC-P001, proof of Lemma `lem:K2-upper`]. -/
lemma integral_costRate1_gaussianReal (d u : ℝ) {I J : ℝ} (hIJ : I ≤ J) :
    ∫ y, costRate1 d y J ∂gaussianReal u (J - I).toNNReal = costRate1 d u I := by
  have hv : ((J - I).toNNReal : ℝ) = J - I := Real.coe_toNNReal _ (sub_nonneg.mpr hIJ)
  have hm := congrFun (mgf_id_gaussianReal (μ := u) (v := (J - I).toNNReal)) (-2 * d)
  simp only [mgf, id, hv] at hm
  have : ∀ y, costRate1 d y J = d * exp (-2 * d ^ 2 * J) * exp (-2 * d * y) := fun y ↦ by
    rw [costRate1, mul_assoc d (exp _), ← exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, hm, costRate1, mul_assoc, ← exp_add]
  ring_nf

/-- The exponential martingale for arm `2`: `E[g_2(u + sZ, I + s²)] = g_2(u, I)` for `I ≤ J`,
`s² = J - I` [INC-P001, proof of Lemma `lem:K2-upper`]. -/
lemma integral_costRate2_gaussianReal (d u : ℝ) {I J : ℝ} (hIJ : I ≤ J) :
    ∫ y, costRate2 d y J ∂gaussianReal u (J - I).toNNReal = costRate2 d u I := by
  have hv : ((J - I).toNNReal : ℝ) = J - I := Real.coe_toNNReal _ (sub_nonneg.mpr hIJ)
  have hm := congrFun (mgf_id_gaussianReal (μ := u) (v := (J - I).toNNReal)) (2 * d)
  simp only [mgf, id, hv] at hm
  have : ∀ y, costRate2 d y J = d * exp (-2 * d ^ 2 * J) * exp (2 * d * y) := fun y ↦ by
    rw [costRate2, mul_assoc d (exp _), ← exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, hm, costRate2, mul_assoc, ← exp_add]
  ring_nf

lemma costRate1_nonneg {d : ℝ} (hd : 0 ≤ d) (u I : ℝ) : 0 ≤ costRate1 d u I :=
  mul_nonneg hd (exp_pos _).le

lemma costRate2_nonneg {d : ℝ} (hd : 0 ≤ d) (u I : ℝ) : 0 ≤ costRate2 d u I :=
  mul_nonneg hd (exp_pos _).le

lemma revealAux_nonneg {d : ℝ} (hd : 0 ≤ d) (lam : ℝ) (n r a b : ℕ) (u : ℝ) :
    0 ≤ revealAux d lam n r a b u := by
  induction r generalizing a b u with
  | zero => simp [revealAux]
  | succ r ih =>
    simp only [revealAux]
    exact le_min
      (add_nonneg (mul_nonneg (by positivity) (costRate1_nonneg hd _ _))
        (integral_nonneg fun _ ↦ ih _ _ _))
      (add_nonneg (mul_nonneg (by positivity) (costRate2_nonneg hd _ _))
        (integral_nonneg fun _ ↦ ih _ _ _))

/-- Always choosing the same arm: with `r` diagonals left, the recursion is at most
`(r/n) g_l(u, I_{ab})` for each arm `l`. -/
lemma revealAux_le {d : ℝ} (hd : 0 ≤ d) {lam : ℝ} (hlam : 0 < lam) (n r a b : ℕ) (u : ℝ) :
    revealAux d lam n r a b u ≤ r / n * costRate1 d u (latticeClock lam n a b) ∧
      revealAux d lam n r a b u ≤ r / n * costRate2 d u (latticeClock lam n a b) := by
  induction r generalizing a b u with
  | zero => simp [revealAux]
  | succ r ih =>
    simp only [revealAux]
    constructor
    · refine (min_le_left _ _).trans ?_
      have hI := latticeClock_le_succ_left hlam n a b
      have hint : Integrable (fun y ↦ r / n * costRate1 d y (latticeClock lam n (a + 1) b))
          (gaussianReal u (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal) := by
        refine Integrable.const_mul ?_ _
        have := (integrable_exp_mul_gaussianReal (μ := u)
          (v := (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal)
            (-2 * d)).const_mul (d * exp (-2 * d ^ 2 * latticeClock lam n (a + 1) b))
        refine this.congr (ae_of_all _ fun y ↦ ?_)
        simp only [costRate1, mul_assoc, ← exp_add]; ring_nf
      have := integral_mono_of_nonneg (ae_of_all _ fun y ↦ revealAux_nonneg hd lam n r _ _ y) hint
        (ae_of_all _ fun y ↦ (ih (a + 1) b y).1)
      rw [integral_const_mul, integral_costRate1_gaussianReal d u hI] at this
      push_cast
      have h0 : 0 ≤ costRate1 d u (latticeClock lam n a b) := costRate1_nonneg hd _ _
      calc 1 / (n : ℝ) * costRate1 d u (latticeClock lam n a b) +
            ∫ y, revealAux d lam n r (a + 1) b y ∂gaussianReal u
              (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal
          ≤ 1 / n * costRate1 d u (latticeClock lam n a b) +
            r / n * costRate1 d u (latticeClock lam n a b) := by linarith
        _ = (r + 1) / n * costRate1 d u (latticeClock lam n a b) := by ring
    · refine (min_le_right _ _).trans ?_
      have hI := latticeClock_le_succ_right hlam n a b
      have hint : Integrable (fun y ↦ r / n * costRate2 d y (latticeClock lam n a (b + 1)))
          (gaussianReal u (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal) := by
        refine Integrable.const_mul ?_ _
        have := (integrable_exp_mul_gaussianReal (μ := u)
          (v := (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal) (2 * d)).const_mul
            (d * exp (-2 * d ^ 2 * latticeClock lam n a (b + 1)))
        refine this.congr (ae_of_all _ fun y ↦ ?_)
        simp only [costRate2, mul_assoc, ← exp_add]; ring_nf
      have := integral_mono_of_nonneg (ae_of_all _ fun y ↦ revealAux_nonneg hd lam n r _ _ y) hint
        (ae_of_all _ fun y ↦ (ih a (b + 1) y).2)
      rw [integral_const_mul, integral_costRate2_gaussianReal d u hI] at this
      push_cast
      calc 1 / (n : ℝ) * costRate2 d u (latticeClock lam n a b) +
            ∫ y, revealAux d lam n r a (b + 1) y ∂gaussianReal u
              (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal
          ≤ 1 / n * costRate2 d u (latticeClock lam n a b) +
            r / n * costRate2 d u (latticeClock lam n a b) := by linarith
        _ = (r + 1) / n * costRate2 d u (latticeClock lam n a b) := by ring

/-- `min_l g_l(u, I) = d e^{-2d|u| - 2d²I}` for `d ≥ 0`. -/
lemma min_costRate_eq {d : ℝ} (hd : 0 ≤ d) (u I : ℝ) :
    min (costRate1 d u I) (costRate2 d u I) = d * exp (-2 * d * |u| - 2 * d ^ 2 * I) := by
  unfold costRate1 costRate2
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, min_eq_left]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hd
  · rw [abs_of_nonpos hu, min_eq_right]
    · ring_nf
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hd

/-- [INC-P001, Lemma `lem:K2-upper`] For `a + b ≤ n + 1`,
`Ψ_{ab}(u) ≤ T^rem_{ab} min_l g_l(u, I_{ab}) = T^rem_{ab} d e^{-2d|u| - 2d² I_{ab}}`. The
hypotheses `n ≥ 2`, `a, b ≥ 1` are not used, and `d > 0` only as `d ≥ 0`. -/
theorem twoArm_majorant
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (_hn : 2 ≤ n)
    (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hab : a + b ≤ n + 1) (u : ℝ) :
    Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u ≤
        Incognita.StochasticBandits.TwoArm.timeLeft n a b *
          min (Incognita.StochasticBandits.TwoArm.costRate1 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b))
            (Incognita.StochasticBandits.TwoArm.costRate2 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b)) ∧
      Incognita.StochasticBandits.TwoArm.timeLeft n a b *
          min (Incognita.StochasticBandits.TwoArm.costRate1 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b))
            (Incognita.StochasticBandits.TwoArm.costRate2 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b)) =
        Incognita.StochasticBandits.TwoArm.timeLeft n a b * d *
          Real.exp (-2 * d * |u| - 2 * d ^ 2 *
            Incognita.StochasticBandits.TwoArm.latticeClock lam n a b) := by
  have hT : ((n + 1 - (a + b) : ℕ) : ℝ) / n = timeLeft n a b := by
    rw [timeLeft, Nat.cast_sub hab]
    push_cast
    ring
  have hT0 : 0 ≤ timeLeft n a b := by rw [← hT]; positivity
  refine ⟨?_, by rw [min_costRate_eq hd.le]; ring⟩
  have h := revealAux_le hd.le hlam n (n + 1 - (a + b)) a b u
  rw [hT] at h
  rw [revealRec, mul_min_of_nonneg _ _ hT0]
  exact le_min h.1 h.2

end Incognita.P001
