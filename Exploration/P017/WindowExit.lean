/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowLaw
public import Incognita.P017.Flat
public import Incognita.P017.Informative

/-! # The state on a short window

Let `𝒦` be a compact set of states. This file has the bounds of the states close to `𝒦`, and Step 1
of the proof of [INC-P017, Lemma `lem:window`], the exits:

* `isClosed_closeStates`, `le_clock_of_mem_closeStates`, `exists_forall_mul_stateLikelihood_le`: the
  set `𝒦'` of the states at distance at most `η` from `𝒦` is closed, its clocks are bounded below,
  and `(1 + |g|²)² Λ_g(s)` is bounded for `s ∈ 𝒦'` and `g ∈ S`;
* `exists_stateDist_le`: on the window `[u, t]`, `|st(v) - st(u)| ≤ √(t - u) W`, where
  `E_R[1_F W⁴] ≤ C R(F)` for `F ∈ 𝒥_u`.

The fourth moment of `X̄(u)` is bounded by its exponential moments.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

section States

variable {α : Type*} [Fintype α] {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η m : ℝ}

lemma abs_sub_le_stateDist (s s' : (α → ℝ) × (α → ℝ)) (k : α) :
    |s.1 k - s'.1 k| ≤ stateDist s s' ∧ |s.2 k - s'.2 k| ≤ stateDist s s' := by
  have h1 := Finset.single_le_sum (f := fun k ↦ (s.1 k - s'.1 k) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ k)
  have h2 := Finset.single_le_sum (f := fun k ↦ (s.2 k - s'.2 k) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ k)
  have h3 : 0 ≤ ∑ k, (s.1 k - s'.1 k) ^ 2 := by positivity
  have h4 : 0 ≤ ∑ k, (s.2 k - s'.2 k) ^ 2 := by positivity
  exact ⟨Real.abs_le_sqrt (by linarith), Real.abs_le_sqrt (by linarith)⟩

lemma stateDist_le_sum (s s' : (α → ℝ) × (α → ℝ)) :
    stateDist s s' ≤ ∑ k, |s.1 k - s'.1 k| + ∑ k, |s.2 k - s'.2 k| := by
  have h : ∀ x : α → ℝ, ∑ k, x k ^ 2 ≤ (∑ k, |x k|) ^ 2 := fun x ↦ by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun k ↦ |x k|) fun _ _ ↦ abs_nonneg _
  have h1 : 0 ≤ ∑ k, |s.1 k - s'.1 k| := by positivity
  have h2 : 0 ≤ ∑ k, |s.2 k - s'.2 k| := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [h fun k ↦ s.1 k - s'.1 k, h fun k ↦ s.2 k - s'.2 k, mul_nonneg h1 h2]

/-- The clocks of the states close to `𝒦` are bounded below. -/
lemma le_clock_of_mem_closeStates (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ closeStates 𝒦 η) (k : α) : m ≤ s.2 k := by
  obtain ⟨-, s', hs', hd⟩ := hs
  have h1 := (abs_le.1 ((abs_sub_le_stateDist s s' k).2.trans hd)).1
  linarith [hm s' hs' k]

/-- The set `𝒦'` of the states close to a compact set `𝒦` is closed, when the clocks of `𝒦` are
large enough. -/
lemma isClosed_closeStates (h𝒦 : IsCompact 𝒦) (hη : 0 ≤ η) (hm0 : 0 < m)
    (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) : IsClosed (closeStates 𝒦 η) := by
  have h1 := closeStates_eq_cthickening h𝒦 hη
  dsimp only at h1
  have h2 : closeStates 𝒦 η = {s | ∑ k, s.1 k = 0 ∧ (∀ k, m ≤ s.2 k) ∧ ∑ k, s.2 k ≤ 1} ∩
      (fun s : (α → ℝ) × (α → ℝ) ↦ (WithLp.toLp 2 (WithLp.toLp 2 s.1, WithLp.toLp 2 s.2) :
        WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α))) ⁻¹' Metric.cthickening η
          ((fun s : (α → ℝ) × (α → ℝ) ↦ WithLp.toLp 2 (WithLp.toLp 2 s.1, WithLp.toLp 2 s.2)) ''
            𝒦) := by
    ext s
    refine ⟨fun h ↦ ⟨⟨h.1.1, le_clock_of_mem_closeStates hm h, h.1.2.2⟩, ?_⟩, fun h ↦ ?_⟩
    · rw [h1] at h; exact h.2
    · rw [h1]; exact ⟨⟨h.1.1, fun k ↦ hm0.trans_le (h.1.2.1 k), h.1.2.2⟩, h.2⟩
  rw [h2]
  refine IsClosed.inter ?_ (Metric.isClosed_cthickening.preimage (by fun_prop))
  have h3 : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ ∑ k, s.1 k := by fun_prop
  have h4 : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ ∑ k, s.2 k := by fun_prop
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq h3 continuous_const).inter ((isClosed_iInter fun k ↦
    isClosed_le continuous_const (by fun_prop)).inter (isClosed_le h4 continuous_const))

/-- By `(eq:gauss)`, `(1 + |g|²)² Λ_g(s)` is bounded on the states `s` close to `𝒦` and on
`g ∈ S`. -/
lemma exists_forall_mul_stateLikelihood_le [Nonempty α] (h𝒦 : IsCompact 𝒦) (hm0 : 0 < m)
    (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closeStates 𝒦 η, ∀ g : α → ℝ,
      ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * stateLikelihood g s ≤ C := by
  obtain ⟨B, hB⟩ := h𝒦.isBounded.exists_norm_le
  set Y : ℝ := √(∑ _k : α, (|B| + |η|) ^ 2)
  refine ⟨(2).factorial * (4 / m) ^ 2 * Real.exp (Y ^ 2 / m + m / 4), by positivity,
    fun s hs g hg ↦ ?_⟩
  have hc := le_clock_of_mem_closeStates hm hs
  have hy : √(∑ k, s.1 k ^ 2) ≤ Y := by
    obtain ⟨-, s', hs', hd⟩ := hs
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ sq_le_sq' ?_ ?_) <;>
    · have h1 := abs_le.1 ((abs_sub_le_stateDist s s' k).1.trans (hd.trans (le_abs_self η)))
      have h2 := abs_le.1 ((norm_le_pi_norm s'.1 k).trans
        ((norm_fst_le s').trans ((hB s' hs').trans (le_abs_self B))))
      linarith [h1.1, h1.2, h2.1, h2.2]
  have h := one_add_sq_pow_mul_exp_le 2 Y hm0 √(∑ k, g k ^ 2)
  have hg0 : 0 ≤ ∑ k, g k ^ 2 := by positivity
  rw [Real.sq_sqrt hg0] at h
  refine le_trans ?_ h
  gcongr
  refine (stateLikelihood_le (fun k ↦ hm0.trans_le (hc k)) hg).trans ?_
  gcongr
  exact le_ciInf hc

end States

section Moves

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

omit [Nontrivial α] [DecidableEq α] in
/-- **The moves of the state on a window**: `|st(v) - st(u)| ≤ √(t - u) W` for `v ∈ [u, t]`, with
`W = K (K + 1) ‖χ‖ + 2 K |X̄(u)| + 1`, where `χ` is the path of the rewards on the window. -/
lemma stateDist_pathState_le {u t v : I} (hu : 0 < u) (hut : u < t) (hv : v ∈ Set.Icc u t)
    {ω : Omega α} (hω : ω.2 ∈ allocations α) :
    stateDist (pathState v ω) (pathState u ω) ≤ √((t : ℝ) - u) *
      (Fintype.card α * (Fintype.card α + 1) * ‖(windowMap u ((t : ℝ) - u) ω).1‖ +
        2 * Fintype.card α * |empiricalMean u ω| + 1) := by
  set ζ : ℝ := (t : ℝ) - u with hζdef
  set N := ‖(windowMap u ζ ω).1‖
  set A := empiricalMean u ω
  set K : ℝ := (Fintype.card α : ℝ)
  have hu' : (0 : ℝ) < u := hu
  have hζ : 0 < ζ := sub_pos.2 hut
  have huv : (u : ℝ) ≤ v := hv.1
  have hvt : (v : ℝ) ≤ t := hv.2
  have hζ1 : ζ ≤ 1 := by linarith [t.property.2]
  have hζs : ζ ≤ √ζ := by
    rw [← Real.sqrt_sq hζ.le]
    exact Real.sqrt_le_sqrt (by rw [Real.sqrt_sq hζ.le]; nlinarith)
  -- the increments of the rewards
  have hX : ∀ k, |ω.1 v k - ω.1 u k| ≤ √ζ * N := fun k ↦ by
    let r : I := ⟨((v : ℝ) - u) / ζ, div_nonneg (by linarith) hζ.le,
      (div_le_one hζ).2 (by linarith)⟩
    have hr : windowTime u ζ r = v := Subtype.ext (by
      rw [coe_windowTime hζ.le (by linarith [t.property.2])]
      simp only [r]
      field_simp
      ring)
    have h1 : (windowMap u ζ ω).1 r k = (√ζ)⁻¹ * (ω.1 v k - ω.1 u k) := by
      simp [windowMap, rescaleMap, hr]
    have h2 := (norm_le_pi_norm ((windowMap u ζ ω).1 r) k).trans
      ((windowMap u ζ ω).1.norm_coe_le_norm r)
    rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_mul_le_iff₀ (Real.sqrt_pos.2 hζ)] at h2
    exact h2
  have hτ : ∀ k, 0 ≤ ω.2 v k - ω.2 u k ∧ 0 ≤ ω.2 u k := fun k ↦
    ⟨sub_nonneg.2 (hω.1 k hv.1), by simpa [hω.2.1] using hω.1 k (unitInterval.nonneg' (t := u))⟩
  have hτs : ∑ k, (ω.2 v k - ω.2 u k) = v - u := by
    rw [Finset.sum_sub_distrib, hω.2.2, hω.2.2]
  have hτk : ∀ k, ω.2 v k - ω.2 u k ≤ v - u := fun k ↦ by
    rw [← hτs]
    exact Finset.single_le_sum (f := fun k ↦ ω.2 v k - ω.2 u k) (fun k _ ↦ (hτ k).1)
      (Finset.mem_univ k)
  -- the increment of the empirical mean
  have hB : (v : ℝ) * (empiricalMean v ω - A) =
      ∑ k, (ω.1 v k - ω.1 u k) - ((v : ℝ) - u) * A := by
    have hv0 : (v : ℝ) ≠ 0 := (hu'.trans_le huv).ne'
    simp only [A, empiricalMean, Finset.sum_sub_distrib]
    field_simp
    ring
  have hs : |∑ k, (ω.1 v k - ω.1 u k)| ≤ K * (√ζ * N) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hX k).trans_eq ?_)
    simp [K]
  have hvB : ∀ k, |ω.2 v k * (empiricalMean v ω - A)| ≤ K * (√ζ * N) + ζ * |A| := fun k ↦ by
    have h1 : ω.2 v k ≤ v := by
      rw [← hω.2.2 v]
      exact Finset.single_le_sum (f := fun k ↦ ω.2 v k)
        (fun k _ ↦ by linarith [(hτ k).1, (hτ k).2]) (Finset.mem_univ k)
    rw [abs_mul, abs_of_nonneg (by linarith [(hτ k).1, (hτ k).2] : 0 ≤ ω.2 v k)]
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (hu'.trans_le huv), ← abs_mul, hB]
    refine (abs_sub _ _).trans (add_le_add hs ?_)
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hy : ∀ k, |(pathState v ω).1 k - (pathState u ω).1 k| ≤
      (K + 1) * (√ζ * N) + 2 * (√ζ * |A|) := fun k ↦ by
    have h1 : (pathState v ω).1 k - (pathState u ω).1 k = ω.1 v k - ω.1 u k -
        (ω.2 v k - ω.2 u k) * A - ω.2 v k * (empiricalMean v ω - A) := by
      simp only [pathState, A]
      ring
    have h2 : |(ω.2 v k - ω.2 u k) * A| ≤ ζ * |A| := by
      rw [abs_mul, abs_of_nonneg (hτ k).1]
      exact mul_le_mul_of_nonneg_right ((hτk k).trans (by linarith)) (abs_nonneg _)
    have h3 : ζ * |A| ≤ √ζ * |A| := mul_le_mul_of_nonneg_right hζs (abs_nonneg _)
    rw [h1]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (hvB k)).trans ?_)
    linarith [hX k]
  refine (stateDist_le_sum _ _).trans ((add_le_add (Finset.sum_le_sum fun k _ ↦ hy k)
    (le_of_eq (Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hτ k).1))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change K * _ + ∑ k, (ω.2 v k - ω.2 u k) ≤ _
  rw [hτs]
  nlinarith

/-- **Moments of the moves on a window** (Step 1 of the proof of [INC-P017, Lemma `lem:window`]):
when `u ≥ m > 0`, `|st(v) - st(u)| ≤ √(t - u) W` for all `v ∈ [u, t]`, for a random variable `W`
with `E_R[1_F W⁴] ≤ C R(F)` for every `F ∈ 𝒥_u`. -/
lemma exists_stateDist_le {m : ℝ} (hm : 0 < m) : ∃ C : ℝ≥0, ∀ u t : I, m ≤ u → u < t →
    ∃ W : Omega α → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ ω : Omega α, ω.2 ∈ allocations α → ∀ v ∈ Set.Icc u t,
        stateDist (pathState v ω) (pathState u ω) ≤ √((t : ℝ) - u) * W ω) ∧
      ∀ R : Measure (Omega α), IsInvariantPolicy α R → ∀ F,
        MeasurableSet[invariantFiltration α u] F →
          ∫⁻ ω in F, ENNReal.ofReal (W ω ^ 4) ∂R ≤ C * R F := by
  obtain ⟨C, hC⟩ := exists_setLIntegral_norm_windowMap_le α
  set K : ℝ := (Fintype.card α : ℝ)
  set c₁ : ℝ := 8 * (K * (K + 1)) ^ 4 with hc₁
  set c₂ : ℝ := 64 * (2 * K) ^ 4 * 24 with hc₂
  have h1 : 0 ≤ c₁ := by positivity
  have h2 : 0 ≤ c₂ := by positivity
  refine ⟨c₁.toNNReal * C + c₂.toNNReal * (2 * (Real.exp (m⁻¹ / 2)).toNNReal) + 64,
    fun u t hmu hut ↦ ?_⟩
  have hu' : (0 : ℝ) < u := hm.trans_le hmu
  have hu : 0 < u := hu'
  have hNm : Measurable fun ω : Omega α ↦ ‖(windowMap u ((t : ℝ) - u) ω).1‖ :=
    (measurable_windowMap u _).fst.norm
  have hAm := measurable_empiricalMean (α := α) u
  refine ⟨fun ω ↦ K * (K + 1) * ‖(windowMap u ((t : ℝ) - u) ω).1‖ + 2 * K * |empiricalMean u ω| + 1,
    ((hNm.const_mul _).add ((hAm.norm).const_mul _)).add_const _, fun ω ↦ by positivity,
    fun ω hω v hv ↦ stateDist_pathState_le hu hut hv hω, fun R hR F hF ↦ ?_⟩
  have hW : ∀ ω : Omega α, ENNReal.ofReal ((K * (K + 1) * ‖(windowMap u ((t : ℝ) - u) ω).1‖ +
      2 * K * |empiricalMean u ω| + 1) ^ 4) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (‖(windowMap u ((t : ℝ) - u) ω).1‖ ^ 4) +
        ENNReal.ofReal c₂ * (ENNReal.ofReal (Real.exp (1 * empiricalMean u ω)) +
          ENNReal.ofReal (Real.exp (-1 * empiricalMean u ω))) + 64 := fun ω ↦ by
    set N := ‖(windowMap u ((t : ℝ) - u) ω).1‖
    set A := empiricalMean u ω
    have hN : 0 ≤ N := norm_nonneg _
    have hA : |A| ^ 4 ≤ 24 * (Real.exp (1 * A) + Real.exp (-1 * A)) := by
      have h3 := Real.pow_div_factorial_le_exp |A| (abs_nonneg A) 4
      have h4 : Real.exp |A| ≤ Real.exp (1 * A) + Real.exp (-1 * A) := by
        rcases abs_cases A with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp [Real.exp_nonneg]
      rw [div_le_iff₀ (by positivity)] at h3
      norm_num [Nat.factorial] at h3
      linarith
    have h5 := add_pow_le (show 0 ≤ K * (K + 1) * N by positivity)
      (show 0 ≤ 2 * K * |A| + 1 by positivity) 4
    have h6 := add_pow_le (show 0 ≤ 2 * K * |A| by positivity) zero_le_one 4
    norm_num at h5 h6
    have h7 : (2 * K * |A|) ^ 4 ≤ (2 * K) ^ 4 * (24 * (Real.exp (1 * A) + Real.exp (-1 * A))) := by
      rw [mul_pow]; gcongr
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num,
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_assoc]
    have h8 : (K * (K + 1) * N) ^ 4 = (K * (K + 1)) ^ 4 * N ^ 4 := mul_pow _ _ _
    rw [h8] at h5
    rw [hc₁, hc₂]
    linarith
  have hexp : ∀ x : ℝ, x ^ 2 = 1 → ∫⁻ ω in F, ENNReal.ofReal (Real.exp (x * empiricalMean u ω)) ∂R ≤
      (Real.exp (m⁻¹ / 2)).toNNReal * R F := fun x hx ↦ by
    rw [setLIntegral_exp_empiricalMean hR hu hF, hx, mul_one, mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by gcongr)) _
  have hm1 : Measurable fun ω : Omega α ↦ ENNReal.ofReal (Real.exp (1 * empiricalMean u ω)) := by
    fun_prop
  have hm2 : Measurable fun ω : Omega α ↦ ENNReal.ofReal (Real.exp (-1 * empiricalMean u ω)) := by
    fun_prop
  have hm3 : Measurable fun ω : Omega α ↦
      ENNReal.ofReal (‖(windowMap u ((t : ℝ) - u) ω).1‖ ^ 4) := (hNm.pow_const 4).ennreal_ofReal
  calc _ ≤ _ := lintegral_mono hW
    _ = ENNReal.ofReal c₁ * ∫⁻ ω in F, ENNReal.ofReal (‖(windowMap u ((t : ℝ) - u) ω).1‖ ^ 4) ∂R +
        ENNReal.ofReal c₂ * (∫⁻ ω in F, ENNReal.ofReal (Real.exp (1 * empiricalMean u ω)) ∂R +
          ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-1 * empiricalMean u ω)) ∂R) + 64 * R F := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (hm3.const_mul _),
          lintegral_const_mul _ hm3,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal c₁ * (C * R F) + ENNReal.ofReal c₂ *
          ((Real.exp (m⁻¹ / 2)).toNNReal * R F + (Real.exp (m⁻¹ / 2)).toNNReal * R F) +
          64 * R F := by
        gcongr
        · exact hC R hR.isLimitPolicy u _ (sub_pos.2 hut) (by linarith [t.property.2]) F hF.1
        · exact hexp 1 (by norm_num)
        · exact hexp (-1) (by norm_num)
    _ = _ := by
        push_cast
        rw [ENNReal.ofReal, ENNReal.ofReal]
        ring

end Moves

end Incognita.Exploration.P017
