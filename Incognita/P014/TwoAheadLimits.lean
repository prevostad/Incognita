/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.Checks
public import Incognita.P014.TwoAheadExplicit

/-! # P014: from the explicit bound to limits, and the levels of the informed learners

* `TwoAhead.eventually_integral_pullCount_div_lt`: [INC-P014, Lemma `lem:asym`].
* `TwoAhead.exists_levelFits_informedNet`: a level that is constant on each batch, with the nets of
  the informed learners, fits the grid: the common part of [INC-P014, Lemma `lem:informed`].
* `TwoAhead.exists_levelFits_levelThree`: [INC-P014, Lemma `lem:informed`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter LMLExplore.Bandits
open Incognita.BatchedBandits Incognita.BatchedBandits.TwoAhead

open scoped Topology

namespace Incognita.P014.TwoAhead

/-- [INC-P014, proof of Lemma `lem:asym`] By (C2), a level that fits a grid tends to infinity. -/
lemma tendsto_level_atTop {K : ℕ} {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ} {Δ X : ℝ} {i₀ : ℕ}
    (hin : IsInput g lev U) (hfit : LevelFits g lev U Δ X i₀) (hΔ : Δ ≤ 1) :
    Tendsto lev atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  have h1 : Tendsto (fun ℓ ↦ (1 - Δ / 8) * Real.log (g.t (ℓ + 2))) atTop atTop :=
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop (by linarith)
  obtain ⟨ℓ, h2, h3, h4⟩ := ((h1.eventually_ge_atTop b).and
    ((eventually_ge_atTop i₀).and (eventually_ge_atTop 1))).exists
  filter_upwards [eventually_ge_atTop (g.t ℓ)] with t ht
  exact (h2.trans (hfit.le_level ℓ h3)).trans
    (hin.level_mono _ _ (g.strictMono.monotone h4) ht)

/-- **Asymptotic form** [INC-P014, Lemma `lem:asym`]: if the levels and the nets fit the grid, then
`limsup_t 𝒦_a E_ν[N_a(t)] / lev_t ≤ 1` for every sub-optimal arm `a`. -/
lemma eventually_integral_pullCount_div_lt {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : IsInput g lev U) {X : ℝ}
    (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀) (hfit : LevelFits g lev U (minGap ν) X i₀) :
    ∀ c > 1 / (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal, ∀ᶠ t in atTop,
      (∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν))) / lev t < c := by
  have hlev := tendsto_level_atTop hin hfit (minGap_pos_le_one hν ⟨a, ha⟩).2
  intro c hc
  set k := (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  set D := (g.t (i₀ + 3) : ℝ) + instanceRemainder ν a X
  have hlim : Tendsto (fun t ↦ 1 / k + 2 * X ^ (1 / 3 : ℝ) / k * lev t ^ (-(1 / 3 : ℝ)) +
      D / lev t) atTop (𝓝 (1 / k)) := by
    have h1 := ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp hlev).const_mul
      (2 * X ^ (1 / 3 : ℝ) / k)
    simpa using (h1.const_add (1 / k)).add (hlev.const_div_atTop D)
  filter_upwards [hlim.eventually_lt_const hc, eventually_ge_atTop (g.t 1),
    hlev.eventually_gt_atTop 0] with t h1 h2 h3
  refine lt_of_le_of_lt ?_ h1
  rw [div_le_iff₀ h3]
  refine (integral_pullCount_le hν ha e hin hX hi₀ hfit h2).trans_eq ?_
  have h4 : lev t ^ (2 / 3 : ℝ) = lev t ^ (-(1 / 3 : ℝ)) * lev t := by
    nth_rewrite 3 [← Real.rpow_one (lev t)]
    rw [← Real.rpow_add h3]
    norm_num
  rw [h4, add_mul, add_mul, div_mul_cancel₀ _ h3.ne']
  ring

/-- [INC-P014, proof of Lemma `lem:informed`] On a grid with `B_ℓ / log t_ℓ → ∞`, let a level be
constant on each batch, with (C1), (C2) and `h_ℓ ≤ C log t_ℓ` for large `ℓ`. With the nets
`Grid.informedNet` it fits the grid from some rank. -/
lemma exists_levelFits_informedNet {K : ℕ} (hK : 0 < K) (g : Grid K) {lev : ℕ → ℝ} {Δ X C : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop)
    (h0 : ∀ t, g.t 1 ≤ t → 1 ≤ lev t)
    (hconst : ∀ ℓ v, g.t ℓ < v → v ≤ g.t (ℓ + 1) → lev v = lev (g.t (ℓ + 1)))
    (h1 : ∀ᶠ ℓ in atTop, lev (g.t (ℓ + 1)) ≤ X * lev (g.t ℓ))
    (h2 : ∀ᶠ ℓ in atTop, (1 - Δ / 8) * Real.log (g.t (ℓ + 2)) ≤ lev (g.t ℓ))
    (h3 : ∀ᶠ ℓ in atTop, lev (g.t ℓ) ≤ C * Real.log (g.t ℓ)) :
    ∃ i₀, 1 ≤ i₀ ∧ LevelFits g lev (g.informedNet lev) Δ X i₀ := by
  have htop : Tendsto (fun ℓ ↦ lev (g.t ℓ)) atTop atTop :=
    tendsto_atTop_mono' _ h2 ((g.tendsto_logEnd_atTop.comp
      (tendsto_add_atTop_nat 2)).const_mul_atTop (by linarith))
  have hs := tendsto_add_atTop_nat 1
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (h1.and (h2.and ((hs.eventually h3).and
    ((htop.eventually_ge_atTop (7 * X / Δ ^ 2)).and ((hs.eventually
      (hlen.eventually_ge_atTop (2 * K * (7 * C / Δ ^ 2 + 1)))).and
        (eventually_ge_atTop 1))))))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  -- batch `ℓ + 1` is long
  have hB (ℓ : ℕ) (hℓ : max i₀ 1 ≤ ℓ) : 1 ≤ lev (g.t (ℓ + 1)) ∧
      2 * K * (7 * lev (g.t (ℓ + 1)) / Δ ^ 2 + 1) ≤ (g.t (ℓ + 1) - g.t ℓ : ℕ) := by
    obtain ⟨-, -, a3, -, a5, a6⟩ := hi₀ ℓ ((le_max_left _ _).trans hℓ)
    have hlog := one_le_log_t g (ℓ := ℓ + 1) (by omega)
    refine ⟨h0 _ (g.strictMono.monotone (by omega)), ?_⟩
    rw [Nat.add_sub_cancel, le_div_iff₀ (by linarith)] at a5
    rw [Nat.cast_sub (g.strictMono.monotone ℓ.le_succ)]
    refine le_trans ?_ a5
    calc 2 * K * (7 * lev (g.t (ℓ + 1)) / Δ ^ 2 + 1)
        ≤ 2 * K * (7 * (C * Real.log (g.t (ℓ + 1))) / Δ ^ 2 + Real.log (g.t (ℓ + 1))) := by gcongr
      _ = _ := by ring
  refine ⟨max i₀ 1, le_max_right _ _, fun ℓ hℓ ↦ (hi₀ ℓ ((le_max_left _ _).trans hℓ)).1,
    fun ℓ hℓ ↦ (hi₀ ℓ ((le_max_left _ _).trans hℓ)).2.1, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_,
    fun ℓ hℓ v hv1 hv2 _ ↦ ?_⟩
  all_goals obtain ⟨hl, hBℓ⟩ := hB ℓ hℓ
  · -- (C3), first part
    obtain ⟨a1, -, -, a4, -, a6⟩ := hi₀ ℓ ((le_max_left _ _).trans hℓ)
    rw [Grid.informedNet, ite_eq_right (by omega), Nat.add_sub_cancel, Nat.cast_max, Nat.cast_min]
    refine le_max_of_le_right (le_min ?_ ?_)
    · refine le_trans ?_ (Nat.le_ceil _)
      have hlℓ := h0 (g.t ℓ) (g.strictMono.monotone a6)
      calc 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 ≤ 7 * (X * lev (g.t ℓ)) / Δ ^ 2 := by gcongr
        _ = 7 * X / Δ ^ 2 * lev (g.t ℓ) := by ring
        _ ≤ lev (g.t ℓ) * lev (g.t ℓ) := by gcongr
        _ = _ := by ring
    · have h4 := Nat.lt_div_mul_add (a := g.t (ℓ + 1) - g.t ℓ) (show 0 < 2 * K by omega)
      have h5 : ((g.t (ℓ + 1) - g.t ℓ : ℕ) : ℝ) ≤
          (((g.t (ℓ + 1) - g.t ℓ) / (2 * K) : ℕ) : ℝ) * (2 * K) + 2 * K := by exact_mod_cast h4.le
      refine le_of_mul_le_mul_left (a := 2 * (K : ℝ)) ?_ (by positivity)
      linarith
  · -- (C3), second part
    have h4 : 2 * K ≤ g.t (ℓ + 1) - g.t ℓ := by
      have h5 : 0 ≤ 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 := by positivity
      have h6 : 2 * (K : ℝ) * 1 ≤ (g.t (ℓ + 1) - g.t ℓ : ℕ) := le_trans (by gcongr; linarith) hBℓ
      rw [mul_one] at h6
      exact_mod_cast h6
    have h1ℓ := (le_max_right i₀ 1).trans hℓ
    rw [Grid.informedNet, ite_eq_right (by omega), Nat.add_sub_cancel, ← Nat.mul_max_mul_left]
    exact max_le (by omega) ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _))
  · -- (C4)
    rw [hconst ℓ v hv1 hv2]
    exact le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_right (by positivity))

/-- On a grid with eventually `x_ℓ ≤ X`, `log t_{ℓ+1} ≤ X log t_ℓ` for large `ℓ`. -/
lemma eventually_logEnd_succ_le_mul {K : ℕ} {g : Grid K} {X : ℝ}
    (h : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) : ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 1) ≤ X * g.logEnd ℓ := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 1] with ℓ h1 h2
  rw [g.logEnd_succ_eq h2]
  exact mul_le_mul_of_nonneg_right h1 (g.logEnd_nonneg ℓ)

/-- The level of `TA₃` is constant on each batch. -/
lemma levelThree_eq_of_mem_batch {K : ℕ} (g : Grid K) {ℓ v : ℕ} (h1 : g.t ℓ < v)
    (h2 : v ≤ g.t (ℓ + 1)) : g.levelThree v = g.levelThree (g.t (ℓ + 1)) := by
  rw [Grid.levelThree, Grid.levelThree, g.batchOf_t_sub_one (by omega),
    g.batchOf_eq_iff.mpr (⟨by omega, by omega⟩ : g.t ℓ ≤ v - 1 ∧ v - 1 < g.t (ℓ + 1))]

/-- [INC-P014, Lemma `lem:informed`(i)] If the ratios of `g` are bounded and `B_ℓ / log t_ℓ → ∞`,
the levels and the nets of `TA₃` fit the grid, for some `X ≥ 1` and some `i₀ ≥ 1`. -/
lemma exists_levelFits_levelThree {K : ℕ} (hK : 0 < K) {g : Grid K} {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    ∃ X, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
      LevelFits g g.levelThree (g.informedNet g.levelThree) Δ X i₀ := by
  obtain ⟨X, hX⟩ := hratio
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  have h1 := eventually_logEnd_succ_le_mul hX
  have h2 := (tendsto_add_atTop_nat 1).eventually h1
  refine ⟨X, hX1, exists_levelFits_informedNet hK g (C := X * X) hΔ hΔ1 hlen
    (isInput_levelThree g).one_le_level (fun ℓ v ↦ levelThree_eq_of_mem_batch g) ?_ ?_ ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually h1, eventually_ge_atTop 1] with ℓ a1 a2
    rw [g.levelThree_t a2, g.levelThree_t (by omega)]
    exact a1
  · filter_upwards [eventually_ge_atTop 1] with ℓ a1
    rw [g.levelThree_t a1]
    exact mul_le_of_le_one_left (g.logEnd_nonneg _) (by linarith)
  · filter_upwards [h1, h2, eventually_ge_atTop 1] with ℓ a1 a2 a3
    rw [g.levelThree_t a3, mul_assoc]
    exact a2.trans (mul_le_mul_of_nonneg_left a1 (by linarith))

end Incognita.P014.TwoAhead
