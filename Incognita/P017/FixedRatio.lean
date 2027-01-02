/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LowerWindow
public import Incognita.P017.Strict

/-!
# P017, after `thm:lower`: the price is visible on a window of fixed ratio

Proof of the claim of [INC-P017, paragraph "A fixed ratio of times is enough" after Theorem
`thm:lower`]. The constant `c ∈ (V_K, W_K)` (`strict`) and the window `[x, 1]` with `W_K^x > c`
(`value_window`) are chosen before the class, so `η = x / 2` depends on `K` only. For a class, the
local family is chosen with a constant close enough to `σ̄`, and the argument of `thm:lower`
(`mul_windowValue_add_le`) applies.

* `Incognita.P017.fixed_ratio` [INC-P017, paragraph after Theorem `thm:lower`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- [INC-P017, Theorem `thm:lower`, the paragraph "A fixed ratio of times is enough" after it] For
every `K ≥ 2` there are `η ∈ (0, 1)` and `c > V_K` such that, for every class `𝒞` that is rich at
variance `σ̄² > 0`, there is `T₀` for which, for every `T ≥ T₀` and every policy `π`, which may
depend on `T`, some integer `n ∈ [η T, T]` has `sup_{ν ∈ 𝒞^K} R_n(π, ν) ≥ c σ̄ √n`. -/
theorem fixed_ratio
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ENNReal,
      Incognita.StochasticBandits.LimitGame.value α < c ∧
      ∀ (C : Set (MeasureTheory.Measure ℝ)) (σbar : ℝ), 0 < σbar →
        Incognita.StochasticBandits.RegularR2 C σbar →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
          ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
            c * ENNReal.ofReal σbar * ENNReal.ofReal (Real.sqrt n) ≤
              Incognita.StochasticBandits.worstCaseRegret alg
                (Incognita.StochasticBandits.productClass fun _ : α ↦ C) n := by
  -- the constant and the window, which depend on the number of arms only
  obtain ⟨c, hVc, hcW⟩ := exists_between (strict (α := α))
  obtain ⟨x, hcx, hx0, hx1⟩ : ∃ x : ℝ, c < windowValue α x ∧ 0 < x ∧ x < 1 :=
    (((value_window (α := α)).2.2.eventually (lt_mem_nhds hcW)).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨x / 2, ⟨by positivity, by linarith⟩, c, hVc, fun C σbar hσ hC ↦ ?_⟩
  -- a local family of the class whose constant is close to `σ̄`
  obtain ⟨e, he, he0⟩ : ∃ e : ℝ,
      c * ENNReal.ofReal σbar < ENNReal.ofReal (σbar - e) * windowValue α x ∧ 0 < e := by
    have h1 : Tendsto (fun e : ℝ ↦ ENNReal.ofReal (σbar - e)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal σbar)) := by
      have h : Continuous fun e : ℝ ↦ ENNReal.ofReal (σbar - e) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.mul_const (b := windowValue α x) h1
      (Or.inl (ENNReal.ofReal_pos.2 hσ).ne')
    have h3 : c * ENNReal.ofReal σbar < ENNReal.ofReal σbar * windowValue α x := by
      rw [mul_comm]
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hσ).ne' ENNReal.ofReal_ne_top hcx
    exact ((h2.eventually (lt_mem_nhds h3)).and self_mem_nhdsWithin).exists
  obtain ⟨ν₀, D, s, c', p, hloc, hc'⟩ := local_family hσ hC he0
  -- policies that are too good on the whole window, for arbitrarily large horizons
  by_contra! hneg
  choose T hT alg hbad using hneg
  have hle := mul_windowValue_add_le hloc hx0 hx1 (tendsto_atTop_mono hT tendsto_id) alg
    ENNReal.zero_ne_top (B := c * ENNReal.ofReal σbar) fun j n h1 h2 ↦ by
      rw [add_zero]
      exact ENNReal.div_le_of_le_mul (hbad j n h1 h2).le
  rw [add_zero] at hle
  refine hle.not_gt (he.trans_le ?_)
  gcongr

end Incognita.P017
