/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P009, `lem:monotone`: monotonicity of the raised boundary

[INC-P009, Lemma `lem:monotone`]. For `ℓ > 0` and `m > 0` the raised boundary is
`B(ℓ, m) = √(2ℓ + 2ϑ log₊(ℓ / m))`, here `√(2 (ℓ + ϑ log₊(ℓ / m)))`, and

  `g_{n,s}(ℓ) = B(ℓ, s) √(n / s) - B(ℓ, n)`.

On `[ϑ, ∞)`, `g_{n,s}` is non-increasing if `n ≤ s` (`antitoneOn_raisedBoundary_sub`) and
non-decreasing if `n > s` (`monotoneOn_raisedBoundary_sub`).

The paper signs the derivative of `g_{n,s}` on the pieces where it exists. The proof here has no
derivative: for `ϑ ≤ ℓ ≤ ℓ'` and `0 < m ≤ m'`, writing `B = B(ℓ, ·)` and `B' = B(ℓ', ·)`,

  `√m (B'(m') - B(m')) ≤ √m' (B'(m) - B(m))`        (`sqrt_mul_raisedBoundary_sub_le`)

from `√x' - √x = (x' - x) / (√x' + √x)` and the paper's two facts: the increment in `ℓ` of
`ℓ + ϑ log₊(ℓ / m)` is non-increasing in `m` (the paper's `d_{m'} ≤ d_m`,
`posLog_div_sub_posLog_div_le`), and `m ↦ m (ℓ + ϑ log₊(ℓ / m))` is non-decreasing for `ℓ ≥ ϑ`
(Step 2 of the paper, `mul_add_posLog_div_le`). Here `n`, `s` are positive reals (the paper's
counts `n, s ≥ 1`) and `ϑ > 0` (the paper's `ϑ ∈ (0, 1]`; `ϑ ≤ 1` is not used).

## The hypotheses of `lem:decomp-raised`

The boundary of `UCB-R` is `G(t, n) = √(2 λ(t, n))`, `λ = raisedLevel β κ ℓ_min ϑ`
(`eq:raise`), and `D_t(n, s) = G(t, s) √(n / s) - G(t, n)`. For `0 < ϑ ≤ ℓ_min`:

* `monotone_anytimeLevel`: the level `ℓ(t)` of (`eq:level`) is non-decreasing for `β ≤ 1` (the
  paper's `β = 1/2`; the derivative of `log t - β log log t` is `(1 - β / log t) / t > 0` for
  `t ≥ 3`, here without derivative, by `log x ≤ x - 1` and `log 3 > 1`);
* `raisedBoundary_sub_le_of_le`, `raisedBoundary_sub_le_of_lt`: condition (`eq:3-D`) of
  [INC-P009, Lemma `lem:decomposition`], `D_t(n, s) ≤ D_s(n, s)` for `1 ≤ n ≤ s ≤ t` and
  `D_t(n, s) ≤ D_T(n, s)` for `1 ≤ s < n`, `t ≤ T` (the paper's `n ≤ t ≤ T - 1` is not used);
* `sqrt_two_mul_raisedLevel_le`: `G(s, s) ≤ G(T, s)` for `s ≤ T`.

The conclusion of `lem:decomp-raised` is that of `lem:decomposition`, which is not yet proved.
-/

@[expose] public section

open Real Set

namespace Incognita.P009

/-- The increment in `ℓ` of `log₊(ℓ / m)` is non-increasing in `m > 0`: for `0 < ℓ ≤ ℓ'` and
`0 < m ≤ m'`, `log₊(ℓ'/m') - log₊(ℓ/m') ≤ log₊(ℓ'/m) - log₊(ℓ/m)` (Step 3 of the paper's proof of
[INC-P009, Lemma `lem:monotone`], `d_{m'} ≤ d_m`). -/
lemma posLog_div_sub_posLog_div_le {ℓ ℓ' m m' : ℝ} (hℓ : 0 < ℓ) (hℓℓ' : ℓ ≤ ℓ') (hm : 0 < m)
    (hmm' : m ≤ m') :
    log⁺ (ℓ' / m') - log⁺ (ℓ / m') ≤ log⁺ (ℓ' / m) - log⁺ (ℓ / m) := by
  have hℓ' : 0 < ℓ' := hℓ.trans_le hℓℓ'
  have hm' : 0 < m' := hm.trans_le hmm'
  have hx : log ℓ ≤ log ℓ' := log_le_log hℓ hℓℓ'
  have hc : log m ≤ log m' := log_le_log hm hmm'
  simp only [posLog_apply, log_div hℓ.ne' hm.ne', log_div hℓ'.ne' hm.ne', log_div hℓ.ne' hm'.ne',
    log_div hℓ'.ne' hm'.ne', max_def]
  split_ifs <;> linarith

/-- Step 2 of the paper's proof of [INC-P009, Lemma `lem:monotone`]: for `0 < ϑ ≤ ℓ`, the map
`m ↦ m (ℓ + ϑ log₊(ℓ / m))` is non-decreasing on `m > 0`. -/
lemma mul_add_posLog_div_le {ϑ ℓ m m' : ℝ} (hϑ : 0 < ϑ) (hϑℓ : ϑ ≤ ℓ) (hm : 0 < m)
    (hmm' : m ≤ m') :
    m * (ℓ + ϑ * log⁺ (ℓ / m)) ≤ m' * (ℓ + ϑ * log⁺ (ℓ / m')) := by
  have hℓ : 0 < ℓ := hϑ.trans_le hϑℓ
  have hm' : 0 < m' := hm.trans_le hmm'
  -- `m log(ℓ / m) ≤ ℓ - m`
  have hlog : m * log (ℓ / m) ≤ ℓ - m := by
    have := log_le_sub_one_of_pos (div_pos hℓ hm)
    calc m * log (ℓ / m) ≤ m * (ℓ / m - 1) := mul_le_mul_of_nonneg_left this hm.le
      _ = ℓ - m := by field_simp
  rcases le_or_gt ℓ m' with hℓm' | hm'ℓ
  · -- `log₊(ℓ / m') = 0`
    have h0 : log⁺ (ℓ / m') = 0 := by
      rw [posLog_eq_zero_iff, abs_of_pos (div_pos hℓ hm')]
      exact (div_le_one hm').2 hℓm'
    rw [h0, mul_zero, add_zero]
    rcases le_or_gt ℓ m with hℓm | hmℓ
    · have h0' : log⁺ (ℓ / m) = 0 := by
        rw [posLog_eq_zero_iff, abs_of_pos (div_pos hℓ hm)]
        exact (div_le_one hm).2 hℓm
      rw [h0', mul_zero, add_zero, mul_comm, mul_comm m']
      exact mul_le_mul_of_nonneg_left hmm' hℓ.le
    · have hpos : log⁺ (ℓ / m) = log (ℓ / m) :=
        posLog_eq_log (by rw [abs_of_pos (div_pos hℓ hm)]; exact (one_le_div hm).2 hmℓ.le)
      rw [hpos]
      nlinarith
  · have hmℓ : m < ℓ := hmm'.trans_lt hm'ℓ
    have hpos : log⁺ (ℓ / m) = log (ℓ / m) :=
      posLog_eq_log (by rw [abs_of_pos (div_pos hℓ hm)]; exact (one_le_div hm).2 hmℓ.le)
    have hpos' : log⁺ (ℓ / m') = log (ℓ / m') :=
      posLog_eq_log (by rw [abs_of_pos (div_pos hℓ hm')]; exact (one_le_div hm').2 hm'ℓ.le)
    rw [hpos, hpos']
    -- `m log(ℓ / m) = m log(ℓ / m') + m log(m' / m) ≤ m log(ℓ / m') + (m' - m)`
    have hsplit : log (ℓ / m) = log (ℓ / m') + log (m' / m) := by
      rw [← log_mul (div_pos hℓ hm').ne' (div_pos hm' hm).ne']
      congr 1
      field_simp
    have hlog' : m * log (m' / m) ≤ m' - m := by
      have := log_le_sub_one_of_pos (div_pos hm' hm)
      calc m * log (m' / m) ≤ m * (m' / m - 1) := mul_le_mul_of_nonneg_left this hm.le
        _ = m' - m := by field_simp
    have hnn : 0 ≤ log (ℓ / m') := log_nonneg ((one_le_div hm').2 hm'ℓ.le)
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_right hmm' hnn]

/-- `a (√X' - √X) ≤ b (√Y' - √Y)` when `X' - X ≤ Y' - Y`, `Y ≤ Y'` and
`a (√Y' + √Y) ≤ b (√X' + √X)`, from `√x' - √x = (x' - x) / (√x' + √x)`. -/
lemma mul_sqrt_sub_le_of_add_le {a b X X' Y Y' : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (hX' : 0 ≤ X')
    (hY : 0 ≤ Y) (hYY' : Y ≤ Y') (hd : X' - X ≤ Y' - Y)
    (hc : a * (√Y' + √Y) ≤ b * (√X' + √X)) :
    a * (√X' - √X) ≤ b * (√Y' - √Y) := by
  have hp : 0 < √X' + √X := add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sqrt_pos.2 hX)
  have hY'0 : 0 ≤ Y' := hY.trans hYY'
  have hq : 0 ≤ √Y' - √Y := sub_nonneg.2 (sqrt_le_sqrt hYY')
  refine le_of_mul_le_mul_right ?_ hp
  calc a * (√X' - √X) * (√X' + √X) = a * (√X' ^ 2 - √X ^ 2) := by ring
    _ = a * (X' - X) := by rw [sq_sqrt hX', sq_sqrt hX.le]
    _ ≤ a * (Y' - Y) := mul_le_mul_of_nonneg_left hd ha
    _ = a * (√Y' ^ 2 - √Y ^ 2) := by rw [sq_sqrt hY'0, sq_sqrt hY]
    _ = a * (√Y' + √Y) * (√Y' - √Y) := by ring
    _ ≤ b * (√X' + √X) * (√Y' - √Y) := mul_le_mul_of_nonneg_right hc hq
    _ = b * (√Y' - √Y) * (√X' + √X) := by ring

/-- The core comparison of [INC-P009, Lemma `lem:monotone`]: for `0 < ϑ ≤ ℓ ≤ ℓ'` and
`0 < m ≤ m'`, with `B(ℓ, m) = √(2 (ℓ + ϑ log₊(ℓ / m)))`,
`√m (B(ℓ', m') - B(ℓ, m')) ≤ √m' (B(ℓ', m) - B(ℓ, m))`. -/
lemma sqrt_mul_raisedBoundary_sub_le {ϑ ℓ ℓ' m m' : ℝ} (hϑ : 0 < ϑ) (hϑℓ : ϑ ≤ ℓ)
    (hℓℓ' : ℓ ≤ ℓ') (hm : 0 < m) (hmm' : m ≤ m') :
    √m * (√(2 * (ℓ' + ϑ * log⁺ (ℓ' / m'))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / m')))) ≤
      √m' * (√(2 * (ℓ' + ϑ * log⁺ (ℓ' / m))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / m)))) := by
  have hℓ : 0 < ℓ := hϑ.trans_le hϑℓ
  have hm' : 0 < m' := hm.trans_le hmm'
  have hf : ∀ x y : ℝ, 0 < x → 0 < 2 * (x + ϑ * log⁺ (x / y)) := fun x y hx ↦ by
    have := posLog_nonneg (x := x / y); positivity
  -- the increment in `ℓ` is non-increasing in `m`
  have hinc := posLog_div_sub_posLog_div_le hℓ hℓℓ' hm hmm'
  have hmono : ℓ + ϑ * log⁺ (ℓ / m) ≤ ℓ' + ϑ * log⁺ (ℓ' / m) := by
    have := posLog_le_posLog (x := ℓ / m) (y := ℓ' / m) (by linarith [div_pos hℓ hm])
      (div_le_div_of_nonneg_right hℓℓ' hm.le)
    nlinarith
  -- Step 2 at `ℓ` and at `ℓ'`, under the square root
  have hstep : ∀ x, ϑ ≤ x →
      √m * √(2 * (x + ϑ * log⁺ (x / m))) ≤ √m' * √(2 * (x + ϑ * log⁺ (x / m'))) := by
    intro x hx
    rw [← sqrt_mul hm.le, ← sqrt_mul hm'.le]
    apply sqrt_le_sqrt
    nlinarith [mul_add_posLog_div_le hϑ hx hm hmm']
  refine mul_sqrt_sub_le_of_add_le (sqrt_nonneg _) (hf ℓ m' hℓ) (hf ℓ' m' (hℓ.trans_le hℓℓ')).le
    (hf ℓ m hℓ).le (by linarith) (by nlinarith) ?_
  linarith [hstep ℓ' (hϑℓ.trans hℓℓ'), hstep ℓ hϑℓ]

/-- [INC-P009, Lemma `lem:monotone`], `n ≤ s`: with `B(ℓ, m) = √(2 (ℓ + ϑ log₊(ℓ / m)))`, the map
`g_{n,s}(ℓ) = B(ℓ, s) √(n / s) - B(ℓ, n)` is non-increasing on `[ϑ, ∞)`. -/
theorem antitoneOn_raisedBoundary_sub {ϑ n s : ℝ} (hϑ : 0 < ϑ) (hn : 0 < n) (hns : n ≤ s) :
    AntitoneOn (fun ℓ ↦ √(2 * (ℓ + ϑ * log⁺ (ℓ / s))) * √(n / s) -
      √(2 * (ℓ + ϑ * log⁺ (ℓ / n)))) (Ici ϑ) := by
  intro ℓ hℓ ℓ' _ hℓℓ'
  have hs : 0 < s := hn.trans_le hns
  have h := sqrt_mul_raisedBoundary_sub_le hϑ hℓ hℓℓ' hn hns
  have hsq : 0 < √s := sqrt_pos.2 hs
  rw [sqrt_div hn.le]
  have key : √n / √s * (√(2 * (ℓ' + ϑ * log⁺ (ℓ' / s))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / s)))) ≤
      √(2 * (ℓ' + ϑ * log⁺ (ℓ' / n))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / n))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsq, mul_comm _ √s]
    exact h
  simp only
  linarith

/-- [INC-P009, Lemma `lem:monotone`], `n > s`: with `B(ℓ, m) = √(2 (ℓ + ϑ log₊(ℓ / m)))`, the map
`g_{n,s}(ℓ) = B(ℓ, s) √(n / s) - B(ℓ, n)` is non-decreasing on `[ϑ, ∞)`. -/
theorem monotoneOn_raisedBoundary_sub {ϑ n s : ℝ} (hϑ : 0 < ϑ) (hs : 0 < s) (hsn : s < n) :
    MonotoneOn (fun ℓ ↦ √(2 * (ℓ + ϑ * log⁺ (ℓ / s))) * √(n / s) -
      √(2 * (ℓ + ϑ * log⁺ (ℓ / n)))) (Ici ϑ) := by
  intro ℓ hℓ ℓ' _ hℓℓ'
  have hn : 0 < n := hs.trans hsn
  have h := sqrt_mul_raisedBoundary_sub_le hϑ hℓ hℓℓ' hs hsn.le
  have hsq : 0 < √s := sqrt_pos.2 hs
  rw [sqrt_div hn.le]
  have key : √(2 * (ℓ' + ϑ * log⁺ (ℓ' / n))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / n))) ≤
      √n / √s * (√(2 * (ℓ' + ϑ * log⁺ (ℓ' / s))) - √(2 * (ℓ + ϑ * log⁺ (ℓ / s)))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsq, mul_comm _ √s]
    exact h
  simp only
  linarith

/-- [INC-P009, Lemma `lem:monotone`] Let `ϑ ∈ (0, 1]` and, for `ℓ > 0` and `n ≥ 1`,
`B(ℓ, n) = √(2ℓ + 2ϑ log₊(ℓ / n))`. For `n, s ≥ 1` the map `g_{n,s}(ℓ) = B(ℓ, s) √(n / s) - B(ℓ, n)`
is non-increasing on `[ϑ, ∞)` if `n ≤ s` and non-decreasing there if `n > s`.

`antitoneOn_raisedBoundary_sub` and `monotoneOn_raisedBoundary_sub` at the counts cast to `ℝ`
(`ϑ ≤ 1` is not used). -/
theorem raised_boundary_monotone {ϑ : ℝ} (hϑ : 0 < ϑ) (_hϑ₁ : ϑ ≤ 1)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n ≤ s → AntitoneOn (fun ℓ : ℝ ↦ √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))) * √((n : ℝ) / s) -
      √(2 * (ℓ + ϑ * Real.posLog (ℓ / n)))) (Set.Ici ϑ)) ∧
    (s < n → MonotoneOn (fun ℓ : ℝ ↦ √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))) * √((n : ℝ) / s) -
      √(2 * (ℓ + ϑ * Real.posLog (ℓ / n)))) (Set.Ici ϑ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  exact ⟨fun hns ↦ antitoneOn_raisedBoundary_sub hϑ hn0 (by exact_mod_cast hns),
    fun hsn ↦ monotoneOn_raisedBoundary_sub hϑ hs0 (by exact_mod_cast hsn)⟩

/-- `t ↦ log t - β log log t` is non-decreasing on `[3, ∞)` for `β ≤ 1`. -/
lemma log_sub_mul_log_log_le {β t t' : ℝ} (hβ : β ≤ 1) (ht : 3 ≤ t) (htt' : t ≤ t') :
    log t - β * log (log t) ≤ log t' - β * log (log t') := by
  have ht0 : 0 < t := by linarith
  have hlog : log t ≤ log t' := log_le_log ht0 htt'
  have h1 : 1 ≤ log t := by
    rw [le_log_iff_exp_le ht0]
    exact exp_one_lt_three.le.trans ht
  have hl0 : 0 < log t := by linarith
  -- `log log t' - log log t ≤ (log t' - log t) / log t ≤ log t' - log t`
  have hll : 0 ≤ log (log t') - log (log t) := sub_nonneg.2 (log_le_log hl0 hlog)
  have hll' : log (log t') - log (log t) ≤ log t' - log t := by
    rw [← log_div (hl0.trans_le hlog).ne' hl0.ne']
    have := log_le_sub_one_of_pos (div_pos (hl0.trans_le hlog) hl0)
    have hdiv : log t' / log t - 1 ≤ log t' - log t := by
      rw [div_sub_one hl0.ne', div_le_iff₀ hl0]
      nlinarith
    linarith
  rcases le_or_gt β 0 with hβ0 | hβ0
  · nlinarith
  · nlinarith

/-- The anytime level `ℓ(t)` of [INC-P009, (`eq:level`)] is non-decreasing for `β ≤ 1` (the
second item of the paper's proof of [INC-P009, Lemma `lem:decomp-raised`], at `β = 1/2`). -/
theorem monotone_anytimeLevel {β κ ℓmin : ℝ} (hβ : β ≤ 1) :
    Monotone (StochasticBandits.anytimeLevel β κ ℓmin) := by
  intro t t' htt'
  unfold StochasticBandits.anytimeLevel
  refine max_le_max le_rfl ?_
  have h3 : (3 : ℝ) ≤ ((max t 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right t 3
  have hle : ((max t 3 : ℕ) : ℝ) ≤ ((max t' 3 : ℕ) : ℝ) := by
    exact_mod_cast max_le_max htt' le_rfl
  linarith [log_sub_mul_log_log_le hβ h3 hle]

/-- `ℓ ↦ ℓ + ϑ log₊(ℓ / m)` is non-decreasing on `ℓ ≥ 0`, for `ϑ ≥ 0` and `m ≥ 0`. -/
lemma add_mul_posLog_div_le {ϑ ℓ ℓ' m : ℝ} (hϑ : 0 ≤ ϑ) (hℓ : 0 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ')
    (hm : 0 ≤ m) : ℓ + ϑ * log⁺ (ℓ / m) ≤ ℓ' + ϑ * log⁺ (ℓ' / m) := by
  have := posLog_le_posLog (x := ℓ / m) (y := ℓ' / m) (by linarith [div_nonneg hℓ hm])
    (div_le_div_of_nonneg_right hℓℓ' hm)
  nlinarith

/-- The boundary of `UCB-R` satisfies `G(s, s) ≤ G(T, s)` for `s ≤ T`, `β ≤ 1` and
`0 ≤ ϑ ≤ ℓ_min` (the last item of the paper's proof of [INC-P009, Lemma `lem:decomp-raised`]). -/
theorem sqrt_two_mul_raisedLevel_le {β κ ℓmin ϑ : ℝ} (hβ : β ≤ 1) (hϑ : 0 ≤ ϑ) (hϑℓ : ϑ ≤ ℓmin)
    {s T : ℕ} (hsT : s ≤ T) :
    √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ s s) ≤
      √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ T s) := by
  unfold StochasticBandits.raisedLevel
  refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact add_mul_posLog_div_le hϑ (hϑ.trans (hϑℓ.trans (le_max_left _ _)))
    (monotone_anytimeLevel hβ hsT) (Nat.cast_nonneg _)

/-- Condition (`eq:3-D`) of [INC-P009, Lemma `lem:decomposition`] for `UCB-R`, first half: with
`G(t, n) = √(2 λ(t, n))` and `D_t(n, s) = G(t, s) √(n / s) - G(t, n)`, `D_t(n, s) ≤ D_s(n, s)` for
`1 ≤ n ≤ s ≤ t`, when `β ≤ 1` and `0 < ϑ ≤ ℓ_min` ([INC-P009, Lemma `lem:decomp-raised`], from
Lemma `lem:monotone`). -/
theorem raisedBoundary_sub_le_of_le {β κ ℓmin ϑ : ℝ} (hβ : β ≤ 1) (hϑ : 0 < ϑ)
    (hϑℓ : ϑ ≤ ℓmin) {n s t : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) (hst : s ≤ t) :
    √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ t s) * √(n / s) -
        √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ t n) ≤
      √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ s s) * √(n / s) -
        √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ s n) := by
  unfold StochasticBandits.raisedLevel
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact antitoneOn_raisedBoundary_sub hϑ hn0 (by exact_mod_cast hns)
    (mem_Ici.2 (hϑℓ.trans (le_max_left _ _))) (mem_Ici.2 (hϑℓ.trans (le_max_left _ _)))
    (monotone_anytimeLevel hβ hst)

/-- Condition (`eq:3-D`) of [INC-P009, Lemma `lem:decomposition`] for `UCB-R`, second half:
`D_t(n, s) ≤ D_T(n, s)` for `1 ≤ s < n` and `t ≤ T`, when `β ≤ 1` and `0 < ϑ ≤ ℓ_min`
([INC-P009, Lemma `lem:decomp-raised`], from Lemma `lem:monotone`). -/
theorem raisedBoundary_sub_le_of_lt {β κ ℓmin ϑ : ℝ} (hβ : β ≤ 1) (hϑ : 0 < ϑ)
    (hϑℓ : ϑ ≤ ℓmin) {n s t T : ℕ} (hs : 1 ≤ s) (hsn : s < n) (htT : t ≤ T) :
    √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ t s) * √(n / s) -
        √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ t n) ≤
      √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ T s) * √(n / s) -
        √(2 * StochasticBandits.raisedLevel β κ ℓmin ϑ T n) := by
  unfold StochasticBandits.raisedLevel
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  exact monotoneOn_raisedBoundary_sub hϑ hs0 (by exact_mod_cast hsn)
    (mem_Ici.2 (hϑℓ.trans (le_max_left _ _))) (mem_Ici.2 (hϑℓ.trans (le_max_left _ _)))
    (monotone_anytimeLevel hβ htT)

end Incognita.P009
