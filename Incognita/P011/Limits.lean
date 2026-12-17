/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Postpone

/-! # P011, `lem:limits`: limits for a postponed learner

[INC-P011, Lemma `lem:limits`]. The bounds of Proposition `prop:postpone`, divided by `log t`,
become limits. The excess term of (b) is the count at the next end divided by `L_k²`, hence
negligible (`tendsto_excess`); at the round `t*_k` of (c), the count is still about the count at
`t̃_k`, while `log t*_k / log t̃_k → ρ` (`limits_windows`).

## Main statements

* `Incognita.P011.limits_windows`: for windows `t̃_k < T_k` with `log T_k / log t̃_k → ρ > 1`, the
  hypotheses of Proposition `prop:postpone`(c) hold for every large `k`, and
  `log t*_k / log t̃_k → ρ`; this depends only on the grid and the windows.
* `Incognita.P011.limits_of_bounds`: the conclusions of Lemma `lem:limits` for any sequences
  `e, e'` that satisfy the bounds (a)–(c) of Proposition `prop:postpone`.
* `Incognita.P011.limits`, `Incognita.P011.limits_full`: the frozen statements
  `Incognita.Statements.P011.limits` and `Incognita.Statements.P011.limits_full`.

## Implementation notes

The paper's lower bound on `log t*_k` (Step 3) is used through the squeeze
`log T_k - log 4 - (2K + 4) log L_k ≤ log t*_k ≤ log T_k`, which gives `log t*_k / log t̃_k → ρ`;
Step 4 then divides the bound (c) by `log t*_k`.
-/

@[expose] public section

open Filter Topology MeasureTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits

section Limits

variable {K : ℕ}

/-- `log L_k / log t_k → 0`, where `L_k = 1 + log t_k`: a logarithm is negligible against its
argument. -/
lemma tendsto_log_one_add_log_div_log (κ : Grid K) :
    Tendsto (fun k ↦ Real.log (1 + Real.log (κ.t k)) / Real.log (κ.t k)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_left _ 1 κ.tendsto_logEnd_atTop)
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply, pow_one, one_mul, Grid.logEnd]
  congr 1
  ring

/-- [INC-P011, proof of Lemma `lem:limits`, Step 1] The excess term: on a grid with `x_k → x`, if
`e(t_k) / log t_k` converges, then `e(t_(k+1)) / (L_k² log t_k) → 0`, `L_k = 1 + log t_k`. -/
lemma tendsto_excess (κ : Grid K) {x a : ℝ} (hg : Tendsto κ.ratio atTop (𝓝 x)) {e : ℕ → ℝ}
    (hE : Tendsto (fun k ↦ e (κ.t k) / Real.log (κ.t k)) atTop (𝓝 a)) :
    Tendsto (fun k ↦ e (κ.t (k + 1)) / ((1 + Real.log (κ.t k)) ^ 2 * Real.log (κ.t k))) atTop
      (𝓝 0) := by
  have hL : Tendsto (fun k ↦ ((1 + Real.log (κ.t k)) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_left _ 1 κ.tendsto_logEnd_atTop))
  have h := ((hE.comp (tendsto_add_atTop_nat 1)).mul (hg.comp (tendsto_add_atTop_nat 1))).mul hL
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h1 := κ.logEnd_succ_eq hk
  have hp := κ.logEnd_pos hk
  have hr : 0 < κ.ratio (k + 1) := one_pos.trans_le (κ.one_le_ratio _)
  have hL0 : 0 < 1 + Real.log (κ.t k) := by
    have : 0 ≤ Real.log (κ.t k) := κ.logEnd_nonneg k
    linarith
  unfold Grid.logEnd at h1 hp
  simp only [Function.comp_apply]
  rw [h1]
  field_simp

/-- A round `t` after the end `t_(k₀)` lies in a batch `t_k < t ≤ t_(k+1)` with `k ≥ k₀`. -/
lemma exists_t_lt_le (κ : Grid K) {k₀ t : ℕ} (ht : κ.t k₀ < t) :
    ∃ k, k₀ ≤ k ∧ κ.t k < t ∧ t ≤ κ.t (k + 1) := by
  classical
  have hex : ∃ m, t ≤ κ.t (k₀ + m + 1) := ⟨t, (by omega : t ≤ k₀ + t + 1).trans (κ.le_t _)⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m, t ≤ κ.t (k₀ + m + 1) ∧ ∀ m' < m, ¬ t ≤ κ.t (k₀ + m' + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h ↦ Nat.find_min hex h⟩
  refine ⟨k₀ + m, by omega, ?_, hm1⟩
  rcases m with _ | m
  · simpa using ht
  · simpa [add_assoc] using not_le.mp (hm2 m (by omega))

/-- [INC-P011, proof of Lemma `lem:limits`, Step 3] Let `t̃_k < T_k` be windows with
`log T_k / log t̃_k → ρ > 1`, `L_k = 1 + log t̃_k`, `n = 2C + 4`, `Δ_k = T_k - t̃_k` and
`t*_k = t̃_k + ⌊Δ_k / L_k^n⌋`. For every large `k`, `L_k⁴ ≥ C + 1` and `Δ_k ≥ L_k^n` (the
hypotheses of Proposition `prop:postpone`(c), with `C = K`); and `log t*_k / log t̃_k → ρ`. -/
lemma limits_windows (κ : Grid K) {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ k → κ.t k < T k) {ρ : ℝ}
    (hρ : 1 < ρ) (hTρ : Tendsto (fun k ↦ Real.log (T k) / Real.log (κ.t k)) atTop (𝓝 ρ))
    (C : ℕ) :
    (∀ᶠ k in atTop, (C : ℝ) + 1 ≤ (1 + Real.log (κ.t k)) ^ 4 ∧
      (1 + Real.log (κ.t k)) ^ (2 * C + 4) ≤ ((T k - κ.t k : ℕ) : ℝ)) ∧
    Tendsto (fun k ↦ Real.log ((κ.t k + ⌊((T k - κ.t k : ℕ) : ℝ) /
      (1 + Real.log (κ.t k)) ^ (2 * C + 4)⌋₊ : ℕ) : ℝ) / Real.log (κ.t k)) atTop (𝓝 ρ) := by
  set n := 2 * C + 4
  have hℓ : Tendsto (fun k ↦ Real.log (κ.t k)) atTop atTop := κ.tendsto_logEnd_atTop
  have hlogL := tendsto_log_one_add_log_div_log κ
  have hLat : Tendsto (fun k ↦ 1 + Real.log (κ.t k)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 hℓ
  -- `L_k⁴ ≥ C + 1`
  have F1 : ∀ᶠ k in atTop, (C : ℝ) + 1 ≤ (1 + Real.log (κ.t k)) ^ 4 :=
    ((tendsto_pow_atTop four_ne_zero).comp hLat).eventually_ge_atTop _
  -- `T_k > 2 t̃_k`
  set δ := (ρ - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have F2 : ∀ᶠ k in atTop, 2 * (κ.t k : ℝ) < T k := by
    filter_upwards [(tendsto_order.1 hTρ).1 (1 + δ) (by simp only [δ]; linarith),
      hℓ.eventually_ge_atTop (Real.log 2 / δ), eventually_ge_atTop 1] with k h1 h2 hk
    have hp := κ.logEnd_pos hk
    have ht := κ.t_pos hk
    unfold Grid.logEnd at hp
    have hT0 : (0 : ℝ) < T k := ht.trans (by exact_mod_cast hT k hk)
    rw [lt_div_iff₀ hp] at h1
    rw [div_le_iff₀ hδ] at h2
    rw [← Real.log_lt_log_iff (by positivity) hT0, Real.log_mul two_ne_zero ht.ne']
    nlinarith
  -- `t̃_k > 2 L_k ^ n`
  have hsmall : Tendsto (fun k ↦ (Real.log 4 + n * Real.log (1 + Real.log (κ.t k))) /
      Real.log (κ.t k)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.log 4)).div_atTop hℓ |>.add (hlogL.const_mul (n : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp := κ.logEnd_pos hk
    unfold Grid.logEnd at hp
    field_simp
  have F3 : ∀ᶠ k in atTop, 4 * (1 + Real.log (κ.t k)) ^ n < κ.t k := by
    filter_upwards [(tendsto_order.1 hsmall).2 1 one_pos, eventually_ge_atTop 1] with k h1 hk
    have hp := κ.logEnd_pos hk
    have ht := κ.t_pos hk
    unfold Grid.logEnd at hp
    have hL0 : 0 < 1 + Real.log (κ.t k) := by linarith
    rw [div_lt_one hp] at h1
    rw [← Real.log_lt_log_iff (by positivity) ht, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    exact h1
  -- the window is long: `Δ_k ≥ T_k / 2 ≥ t̃_k ≥ 4 L_k ^ n`
  have F4 : ∀ᶠ k in atTop, 1 ≤ k ∧ 1 ≤ 1 + Real.log (κ.t k) ∧
      (T k : ℝ) ≤ 2 * ((T k - κ.t k : ℕ) : ℝ) ∧
      4 * (1 + Real.log (κ.t k)) ^ n ≤ ((T k - κ.t k : ℕ) : ℝ) := by
    filter_upwards [F2, F3, eventually_ge_atTop 1] with k h2 h3 hk
    have hle : κ.t k ≤ T k := (hT k hk).le
    have hL1 : 1 ≤ 1 + Real.log (κ.t k) := by
      have : 0 ≤ Real.log (κ.t k) := κ.logEnd_nonneg k
      linarith
    rw [Nat.cast_sub hle]
    exact ⟨hk, hL1, by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [F1, F4] with k h1 hk4
    obtain ⟨-, hL1, -, h4⟩ := hk4
    exact ⟨h1, by nlinarith [pow_pos (zero_lt_one.trans_le hL1) n]⟩
  -- the squeeze
  have hup : Tendsto (fun k ↦ Real.log (T k) / Real.log (κ.t k)) atTop (𝓝 ρ) := hTρ
  have hlow : Tendsto (fun k ↦ Real.log (T k) / Real.log (κ.t k) -
      (Real.log 4 + n * Real.log (1 + Real.log (κ.t k))) / Real.log (κ.t k)) atTop (𝓝 ρ) := by
    simpa using hTρ.sub hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [F4] with k hk4
    obtain ⟨hk, hL1, h3, h4⟩ := hk4
    have hp := κ.logEnd_pos hk
    unfold Grid.logEnd at hp
    set L := 1 + Real.log (κ.t k)
    set Δ : ℝ := ((T k - κ.t k : ℕ) : ℝ)
    have hLn : 0 < L ^ n := by positivity
    have hz : 4 ≤ Δ / L ^ n := by rw [le_div_iff₀ hLn]; exact h4
    have hfl : Δ / L ^ n / 2 ≤ (⌊Δ / L ^ n⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (Δ / L ^ n)
      have h1 : (1 : ℝ) ≤ ⌊Δ / L ^ n⌋₊ := by
        exact_mod_cast Nat.le_floor (by norm_num; linarith)
      linarith
    have hT0 : (0 : ℝ) < T k := (κ.t_pos hk).trans (by exact_mod_cast hT k hk)
    have hstar : (T k : ℝ) / (4 * L ^ n) ≤ ((κ.t k + ⌊Δ / L ^ n⌋₊ : ℕ) : ℝ) := by
      push_cast
      have : (T k : ℝ) / (4 * L ^ n) ≤ Δ / L ^ n / 2 := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith
      linarith [(κ.t_pos hk).le]
    rw [← sub_div, div_le_div_iff_of_pos_right hp]
    calc Real.log (T k) - (Real.log 4 + n * Real.log L) = Real.log ((T k : ℝ) / (4 * L ^ n)) := by
          rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) hstar
  · filter_upwards [F4] with k hk4
    obtain ⟨hk, hL1, -, -⟩ := hk4
    have hp := κ.logEnd_pos hk
    unfold Grid.logEnd at hp
    rw [div_le_div_iff_of_pos_right hp]
    have hle : κ.t k ≤ T k := (hT k hk).le
    have hfl : ⌊((T k - κ.t k : ℕ) : ℝ) / (1 + Real.log (κ.t k)) ^ n⌋₊ ≤ T k - κ.t k := by
      refine Nat.floor_le_of_le ?_
      exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hL1)
    have h2 := κ.two_le_t hk
    refine Real.log_le_log (by norm_cast; omega) ?_
    exact_mod_cast (show κ.t k + _ ≤ T k by omega)

/-- [INC-P011, proof of Lemma `lem:limits`, Steps 2 and 4] Let `κ` be a grid with `x_k → x`,
`L_k = 1 + log t_k`, and `e, e'` sequences with `e ≥ 0`, `e(t_k) / log t_k → a` and
`limsup_t e(t) / log t ≤ a`, that satisfy the bounds (a)–(c) of Proposition `prop:postpone`:
`e'(t_k) = e(t_k)`, `e'(t) ≤ e(t) + C e(t_(k+1)) / L_k²` for `t_k < t ≤ t_(k+1)`, and, for every
large `k`, `e'(t*_k) ≤ e(t_k) + e(t_(k+1)) / L_k²` at rounds `t*_k ≥ t_k` with
`log t*_k / log t_k → ρ > 0`. Then `e'(t_k) / log t_k → a`, `limsup_t e'(t) / log t = a`,
`limsup_k e'(t*_k) / log t*_k ≤ a / ρ` and `liminf_t e'(t) / log t ≤ a / ρ`. -/
lemma limits_of_bounds (κ : Grid K) {x a ρ C : ℝ} (hg : Tendsto κ.ratio atTop (𝓝 x))
    (hρ : 0 < ρ) (hC : 0 ≤ C) {e e' : ℕ → ℝ} {tstar : ℕ → ℕ} (he : ∀ t, 0 ≤ e t)
    (hE : Tendsto (fun k ↦ e (κ.t k) / Real.log (κ.t k)) atTop (𝓝 a))
    (hsup : ∀ c' > a, ∀ᶠ t : ℕ in atTop, e t / Real.log t < c')
    (ha : ∀ k, 1 ≤ k → e' (κ.t k) = e (κ.t k))
    (hb : ∀ k, 1 ≤ k → ∀ t, κ.t k < t → t ≤ κ.t (k + 1) →
      e' t ≤ e t + C * e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2)
    (hc : ∀ᶠ k in atTop,
      e' (tstar k) ≤ e (κ.t k) + e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2)
    (hts : ∀ k, κ.t k ≤ tstar k)
    (htρ : Tendsto (fun k ↦ Real.log (tstar k) / Real.log (κ.t k)) atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ e' (κ.t k) / Real.log (κ.t k)) atTop (𝓝 a) ∧
    (∀ c' > a, ∀ᶠ t : ℕ in atTop, e' t / Real.log t < c') ∧
    (∀ c' < a, ∃ᶠ t : ℕ in atTop, c' < e' t / Real.log t) ∧
    (∀ c' > a / ρ, ∀ᶠ k : ℕ in atTop, e' (tstar k) / Real.log (tstar k) < c') ∧
    (∀ c' > a / ρ, ∃ᶠ t : ℕ in atTop, e' t / Real.log t < c') := by
  have hex := tendsto_excess κ hg hE
  -- (i), the ends
  have h1 : Tendsto (fun k ↦ e' (κ.t k) / Real.log (κ.t k)) atTop (𝓝 a) := by
    refine hE.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [ha k hk]
  -- (ii), the round `t*_k`
  have h4 : ∀ c' > a / ρ, ∀ᶠ k : ℕ in atTop, e' (tstar k) / Real.log (tstar k) < c' := by
    intro c' hc'
    have hlim := (hE.add hex).div htρ hρ.ne'
    rw [add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 c' hc', hc, eventually_ge_atTop 1] with k h1 h2 hk
    have hp := κ.logEnd_pos hk
    unfold Grid.logEnd at hp
    have h2k := κ.two_le_t hk
    have hts' : 0 < Real.log (tstar k) :=
      Real.log_pos (by have := hts k; exact_mod_cast (show 1 < tstar k by omega))
    have hL0 : 0 < 1 + Real.log (κ.t k) := by linarith
    have he1 := he (κ.t (k + 1))
    calc e' (tstar k) / Real.log (tstar k)
        ≤ (e (κ.t k) + e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2) / Real.log (tstar k) :=
          div_le_div_of_nonneg_right h2 hts'.le
      _ = (e (κ.t k) / Real.log (κ.t k) + e (κ.t (k + 1)) /
            ((1 + Real.log (κ.t k)) ^ 2 * Real.log (κ.t k))) /
            (Real.log (tstar k) / Real.log (κ.t k)) := by
          field_simp
      _ < c' := h1
  refine ⟨h1, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_, h4, fun c' hc' ↦ ?_⟩
  · -- (i), every round
    set ε := (c' - a) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    have hX := (tendsto_order.1 (hex.const_mul C)).2 ε (by rw [mul_zero]; exact hε)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hX
    filter_upwards [hsup (a + ε) (by linarith), eventually_gt_atTop (κ.t (max k₀ 1))]
      with t ht1 ht2
    obtain ⟨k, hk, hkt1, hkt2⟩ := exists_t_lt_le κ ht2
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hp := κ.logEnd_pos hk1
    unfold Grid.logEnd at hp
    have hlt : Real.log (κ.t k) ≤ Real.log t :=
      Real.log_le_log (κ.t_pos hk1) (by exact_mod_cast hkt1.le)
    have hlogt : 0 < Real.log t := hp.trans_le hlt
    have hnum : 0 ≤ C * e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2 := by
      have := he (κ.t (k + 1))
      positivity
    have hX' := hk₀ k (le_of_max_le_left hk)
    calc e' t / Real.log t
        ≤ (e t + C * e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2) / Real.log t :=
          div_le_div_of_nonneg_right (hb k hk1 t hkt1 hkt2) hlogt.le
      _ = e t / Real.log t + C * e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2 / Real.log t :=
          add_div _ _ _
      _ ≤ e t / Real.log t + C * e (κ.t (k + 1)) / (1 + Real.log (κ.t k)) ^ 2 /
            Real.log (κ.t k) := by
          gcongr
      _ = e t / Real.log t + C * (e (κ.t (k + 1)) /
            ((1 + Real.log (κ.t k)) ^ 2 * Real.log (κ.t k))) := by
          rw [div_div, mul_div_assoc]
      _ < (a + ε) + ε := add_lt_add ht1 hX'
      _ = c' := by simp only [ε]; ring
  · -- (i), the `limsup` is at least `a`, along the ends
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 h1).1 c' hc')
    refine frequently_atTop.2 fun N ↦ ⟨κ.t (max k₀ N), (le_max_right k₀ N).trans (κ.le_t _),
      hk₀ _ (le_max_left _ _)⟩
  · -- (ii), the `liminf`, along the rounds `t*_k`
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h4 c' hc')
    refine frequently_atTop.2 fun N ↦ ⟨tstar (max k₀ N),
      ((le_max_right k₀ N).trans (κ.le_t _)).trans (hts _), hk₀ _ (le_max_left _ _)⟩

end Limits

/-- [INC-P011, Lemma `lem:limits`, the postponement `Π^y`] Limits for the postponement: the frozen
statement `Incognita.Statements.P011.limits`. The windows `t̃_k < ⌈t̃_k ^ y⌉₊ ≤ t̃_(k+1)`
(Lemma `lem:thinned`(i)) give `k₁` (`limits_windows`); Proposition `prop:postpone`
(`postpone_core`) gives the bounds of `limits_of_bounds`. The hypotheses `K ≥ 2` and `x > 1` are
not used. -/
@[nolint unusedArguments]
theorem limits {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x ρ : ℝ} (_hx : 1 < x) (hρ : 1 < ρ)
    (hg : Filter.Tendsto (g.thin hy).ratio Filter.atTop (nhds x))
    (hT : Filter.Tendsto (fun k : ℕ ↦ Real.log (⌈((g.thin hy).t k : ℝ) ^ y⌉₊ : ℕ) /
      Real.log ((g.thin hy).t k)) Filter.atTop (nhds ρ)) :
    let s : ℕ → ℕ := (g.thin hy).t
    let T : ℕ → ℕ := fun k ↦ ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
    let L : ℕ → ℝ := fun k ↦ 1 + Real.log ((g.thin hy).t k)
    let tstar : ℕ → ℕ := fun k ↦
      s k + ⌊((T k - s k : ℕ) : ℝ) / L k ^ (2 * Fintype.card α + 4)⌋₊
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧
      (∀ k : ℕ, k₁ ≤ k → (Fintype.card α : ℝ) + 1 ≤ L k ^ 4 ∧
        L k ^ (2 * Fintype.card α + 4) ≤ ((T k - s k : ℕ) : ℝ)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α),
        let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν))
        let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
            (Learning.Environment.bandit ν))
        ∀ γ : ℝ, 0 < γ →
          Filter.Tendsto (fun k ↦ e (s k) / Real.log (s k)) Filter.atTop (nhds (x ^ 2 * γ)) →
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e t / Real.log t < c') →
          Filter.Tendsto (fun k ↦ e' (s k) / Real.log (s k)) Filter.atTop (nhds (x ^ 2 * γ)) ∧
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') ∧
          (∀ c' < x ^ 2 * γ, ∃ᶠ t : ℕ in Filter.atTop, c' < e' t / Real.log t) ∧
          (∀ c' > x ^ 2 * γ / ρ, ∀ᶠ k : ℕ in Filter.atTop,
            e' (tstar k) / Real.log (tstar k) < c') ∧
          (∀ c' > x ^ 2 * γ / ρ, ∃ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') := by
  intro s T L tstar
  have hTk : ∀ k, 1 ≤ k → (g.thin hy).t k < T k ∧ T k ≤ (g.thin hy).t (k + 1) :=
    fun k hk ↦ (thinned_grid hy g).2 k hk
  obtain ⟨hev, hlog⟩ := limits_windows (g.thin hy) (T := T) (fun k hk ↦ (hTk k hk).1) hρ hT
    (Fintype.card α)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 k₀, le_max_left _ _, fun k hk ↦ hk₀ k (le_of_max_le_right hk), ?_⟩
  intro ν _ c e e' γ _ hE hsup
  have hP := fun k (hk : 1 ≤ k) ↦ postpone_core (π (g.thin hy)) (hdet _) (g.thin hy) ν
    (hπ.isBatched _) hTk c hk
  refine limits_of_bounds (g.thin hy) hg (by linarith) (Nat.cast_nonneg _)
    (fun t ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _) hE hsup (fun k hk ↦ (hP k hk).1)
    (fun k hk ↦ (hP k hk).2.1) ?_ (fun k ↦ Nat.le_add_right _ _) hlog
  filter_upwards [eventually_ge_atTop (max 1 k₀)] with k hk
  exact ((hP k (le_of_max_le_left hk)).2.2 (hk₀ k (le_of_max_le_right hk)).1
    (hk₀ k (le_of_max_le_right hk)).2).2.2

/-- [INC-P011, Lemma `lem:limits`, the full postponement `Π^(∞)`] Limits for the full
postponement: the frozen statement `Incognita.Statements.P011.limits_full`, as `limits` with the
windows `T_k = t_(k+1)`. The hypotheses `K ≥ 2` and `x > 1` are not used. -/
@[nolint unusedArguments]
theorem limits_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x ρ : ℝ} (_hx : 1 < x) (hρ : 1 < ρ)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (hT : Filter.Tendsto (fun k : ℕ ↦ Real.log (g.t (k + 1)) / Real.log (g.t k))
      Filter.atTop (nhds ρ)) :
    let L : ℕ → ℝ := fun k ↦ 1 + Real.log (g.t k)
    let tstar : ℕ → ℕ := fun k ↦
      g.t k + ⌊((g.t (k + 1) - g.t k : ℕ) : ℝ) / L k ^ (2 * Fintype.card α + 4)⌋₊
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧
      (∀ k : ℕ, k₁ ≤ k → (Fintype.card α : ℝ) + 1 ≤ L k ^ 4 ∧
        L k ^ (2 * Fintype.card α + 4) ≤ ((g.t (k + 1) - g.t k : ℕ) : ℝ)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α),
        let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))
        let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
            (Learning.Environment.bandit ν))
        ∀ γ : ℝ, 0 < γ →
          Filter.Tendsto (fun k ↦ e (g.t k) / Real.log (g.t k)) Filter.atTop
            (nhds (x ^ 2 * γ)) →
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e t / Real.log t < c') →
          Filter.Tendsto (fun k ↦ e' (g.t k) / Real.log (g.t k)) Filter.atTop
            (nhds (x ^ 2 * γ)) ∧
          (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') ∧
          (∀ c' < x ^ 2 * γ, ∃ᶠ t : ℕ in Filter.atTop, c' < e' t / Real.log t) ∧
          (∀ c' > x ^ 2 * γ / ρ, ∀ᶠ k : ℕ in Filter.atTop,
            e' (tstar k) / Real.log (tstar k) < c') ∧
          (∀ c' > x ^ 2 * γ / ρ, ∃ᶠ t : ℕ in Filter.atTop, e' t / Real.log t < c') := by
  intro L tstar
  have hTk : ∀ k, 1 ≤ k → g.t k < g.t (k + 1) ∧ g.t (k + 1) ≤ g.t (k + 1) :=
    fun k _ ↦ ⟨g.strictMono (Nat.lt_succ_self k), le_rfl⟩
  obtain ⟨hev, hlog⟩ := limits_windows g (T := fun k ↦ g.t (k + 1)) (fun k hk ↦ (hTk k hk).1) hρ
    hT (Fintype.card α)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 k₀, le_max_left _ _, fun k hk ↦ hk₀ k (le_of_max_le_right hk), ?_⟩
  intro ν _ c e e' γ _ hE hsup
  have hP := fun k (hk : 1 ≤ k) ↦ postpone_core (T := fun k ↦ g.t (k + 1)) (π g) (hdet g) g ν
    (hπ.isBatched g) hTk c hk
  refine limits_of_bounds g hg (by linarith) (Nat.cast_nonneg _)
    (fun t ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _) hE hsup (fun k hk ↦ (hP k hk).1)
    (fun k hk ↦ (hP k hk).2.1) ?_ (fun k ↦ Nat.le_add_right _ _) hlog
  filter_upwards [eventually_ge_atTop (max 1 k₀)] with k hk
  exact ((hP k (le_of_max_le_left hk)).2.2 (hk₀ k (le_of_max_le_right hk)).1
    (hk₀ k (le_of_max_le_right hk)).2).2.2

end Incognita.P011
